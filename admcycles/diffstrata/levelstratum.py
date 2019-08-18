from __future__ import absolute_import
from __future__ import print_function

import itertools

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.matrix.constructor import matrix # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error
from sage.misc.cachefunc import cached_method # pylint: disable=import-error

from copy import deepcopy

import admcycles.diffstrata.levelgraph
from admcycles.diffstrata.stratatautring import LGPsiClass
from admcycles.diffstrata.bic import bic_alt as bic_generator

def smooth_LG(sig):
    """
    The smooth (i.e. one vertex) LevelGraph in the stratum (sig).
    
    Args:
        sig (Signature): signature of the stratum.
    
    Returns:
        LevelGraph: The smooth graph in the stratum.
    """
    return admcycles.diffstrata.levelgraph.LevelGraph.fromPOlist([sig.g],[list(range(1,sig.n+1))],[],sig.sig,[0])

def unite_embedded_graphs(gen_LGs):
    """
    Create a (disconnected) EmbeddedLevelGraph from a tuple of EmbeddedLevelGraphs.

    This should be used on (products) of BICs in generalised strata.
    
    Args:
        gen_LGs (tuple): tuple of EmbeddedLevelGraphs
    
    Returns:
        EmbeddedLevelGraph: The (disconnected) LevelGraph obtained from the input with
            the legs renumbered (continuously, starting with 1), and the levels numbered
            according to the embedding. 
    """
    newgenera = []
    newlevels = []
    newlegs = []
    newpoleorders = {}
    newedges = []
    newdmp = {}
    newdlevels = {}
    max_leg_number = 0
    for emb_g in gen_LGs:
        # the genera are just appended
        newgenera += emb_g.LG.genera
        # same for the levels, but while we're at it, we might just as well
        # replace them by their embedding (then newdlevels will be trivial)
        # and these should be consistens for all graphs in the tuple.
        # Thus, newdlevels will be the identity.
        newlevels += [emb_g.dlevels[l] for l in emb_g.LG.levels]
        # the legs will have to be renumbered
        leg_dict = {}  # old number -> new number
        legs = 0
        for i, l in enumerate(flatten(emb_g.LG.legs)):
            newlegnumber = max_leg_number + i + 1
            leg_dict[l] = newlegnumber
            # while we're at it, we add the pole orders:
            newpoleorders[newlegnumber] = emb_g.LG.poleorders[l]
            # For the dictionary of marked points (for the embedding), we
            # must distinguish if this is a marked point or a half-edge.
            # Marked points are simply the ones for which we have a key
            # in dmp :-)
            try:
                newdmp[newlegnumber] = emb_g.dmp[l]
            except KeyError:
                pass
            legs += 1
        max_leg_number += legs
        # append (nested) list of legs:
        newlegs += [[leg_dict[l] for l in comp] for comp in emb_g.LG.legs]
        # finally, the edges are renumbered accordingly:
        newedges += [(leg_dict[e[0]], leg_dict[e[1]]) for e in emb_g.LG.edges]
    # the levels are already numbered according to the embedding dict
    newdlevels = {l:l for l in newlevels}
    newLG = admcycles.diffstrata.levelgraph.LevelGraph(
        newgenera, newlegs, newedges, newpoleorders, newlevels
    )
    return EmbeddedLevelGraph(newLG, newdmp, newdlevels)

#################################################################
#################################################################
#################################################################
#################################################################

class GeneralisedStratum(SageObject):
    """
    A union of strata with residue conditions (and possibly a top power of xi).

    A GeneralisedStratum should be uniquely identified by the following information:

    * sig_list : list of signatures [sig_1,...,sig_n], where sig_i is the Signature of the component i,

    * res_cond : list of residue conditions, i.e. [R_1,...,R_n] where each R_l is a list of tuples (i,j), corresponding to the j-th component of sig_i, that share a residue condition (i.e. the residues at these poles add up to 0).
    Note that the residue theorem for each component will be added automatically.

    * xi_top : the top power of xi

    * TODO: Stackiness
    """
    def __init__(self,sig_list,res_cond=None,xi_top=None):
        self._h0 = len(sig_list)
        self._sig_list = sig_list
        self._n = sum([sig.n for sig in sig_list]) # total number of points
        self._g = [sig.g for sig in sig_list]
        # remember poles as (i,j) where i is the component and j is the index in sig_i
        self._polelist = [(i,j) for i,sig in enumerate(sig_list) for j in sig.pole_ind]
        self._p = len(self._polelist)
        if res_cond is None:
            res_cond = []
        self._res_cond_orig = res_cond
        self._res_cond = res_cond
        # add the conditions for the residue theorem (in the worst case, this becomes redundant....)
        for i,sig in enumerate(sig_list):
            self._res_cond += [[(i,j) for j in sig.pole_ind]]
        self._xi_top = xi_top
        self._bics = None
    
    @property
    def bics(self):
        """
        Initialise BIC list on first call.
        
        Note that _bics is a list of tuples of EmbeddedLevelGraphs
        (each tuple consists of one EmbeddedLevelGraph for every
        connected component).
        """
        if self._bics is None:
            return self.gen_bic()
        return self._bics

    def __repr__(self):
        return "GeneralisedStratum(sig_list=%r,res_cond=%r,xi_top=%r)" % (self._sig_list,self._res_cond_orig,self._xi_top)
    def __str__(self):
        rep = ''
        if self._h0 > 1:
            rep += 'Product of Strata:\n'
        else:
            rep += 'Stratum: '
        for sig in self._sig_list:
            rep += repr(sig.sig) + '\n'
        rep += 'with residue conditions: '
        for res in self._res_cond:
            rep += repr(res) + '\n'
        rep += 'xi_top = ' + repr(self._xi_top)
        return rep

    # @cached_method
    def uid(self):
        """
        Determine a unique identifier by:
        * sorting the orders in each signature ascendingly
        * lexicographically sort signatures
        * lexicographically sort residue conditions

        Returns (sorted signatures,sorted residue conditions)

        TODO: Recheck!
        """
        sorted_sigs = deepcopy(self._sig_list)
        sig_idx = []
        # sort each signature
        for i,sig in enumerate(sorted_sigs):
            # sort signatures and keep track of original list indices
            ssig = sorted(enumerate(sig.sig), key=lambda k: k[1])
            sorted_sigs[i] = tuple([a for j,a in ssig])
            # lookup list for renaming residue conditions
            sig_idx += [[j for j,a in ssig]]
        # sort signature list
        sorted_sigs_data = sorted(enumerate(sorted_sigs), key=lambda k: k[1])
        sorted_sigs[:] = [s for i,s in sorted_sigs_data]
        # lookup list for renaming residue conditions
        sigs_idx = [i for i,s in sorted_sigs_data]
        sorted_res = []
        for res in self._res_cond:
            sorted_res += [sorted([(sigs_idx[i],sig_idx[i][j]) for i,j in res])]
        sorted_res = sorted(sorted_res)
        return (sorted_sigs,sorted_res)

    # @cached_method
    def residue_matrix(self):
        """
        Calculate the matrix associated to the residue space, i.e. a matrix with a line for every residue condition and a column for every pole of self.

        The residue conditions consist of the ones coming from the GRC (in _res_cond) and the residue theorem on each component.
        """
        res_vec = []
        for res_c in self._res_cond:
            # note: int(True)=1, int(False)=0
            res_vec += [[int(p in res_c) for p in self._polelist]]
        return matrix(res_vec)

    # @cached_method
    def dim(self):
        """
        Return the dimension of the stratum, that is the sum of 2g_i + n_i - 1 - residue conditions -1 for projective.

        The residue conditions are given by the rank of the residue matrix.
        """
        return (sum([2*sig.g + sig.n - 1 for sig in self._sig_list])
                    - self.residue_matrix().rank() - 1)

    def gen_bic(self):
        """
        Generates all BICs (using bic) as EmbeddedLevelGraphs.
        
        Returns:
            list: self._bics i.e. a list of (possibly disconnected) 
                EmbeddedLevelGraphs.
                (More precisely, each one is a tuple consisting of one 
                EmbeddedLevelGraph for every connected component that has
                been fed to unite_embedded_graphs).
        """
        self._bics = []
        ## The BICs are the products of BICs for each connected component
        ## (satisfying the residue condition).
        ## Moreover, if there are several connected components, we also need
        ## to include the smooth stratum on each level.
        emb_bic_list = []

        ## First, we establish the dictionaries for the EmbeddedLevelGraphs:
        ## * the marked points of the stratum are numbered (i,j) where (i,j)
        ##      is the j-th point on the i-th connected component.
        ##      Note that j is the index in sig, i.e. starts at 0.
        ## * on each BIC, the i-th point of the signature is the point i+1
        ## mp_dict maps the points on the BIC to the points of the stratum
        for i, sig in enumerate(self._sig_list):
            mp_dict = {j : (i,j-1) for j in range(1,sig.n+1)}
            # TODO: Residue conditions!!
            # Current idea: take all BICs at this point and check for legality
            # later (i.e. when glueing/clutching)
            # Ideally, we should impose the conditions at this point, but this 
            # implies figuring out what extra residue conditions we have on BICs...
            emb_bic_list_cur = []
            for g in bic_generator(sig.sig): # TODO: Adjust for Signature!!
                level_dict = {g.internal_level_number(0): 0,
                              g.internal_level_number(-1): -1}
                emb_bic_list_cur.append(EmbeddedLevelGraph(g,mp_dict,level_dict))
            if self._h0 > 1:
                # we need the smooth component on each level
                for l in [0,-1]:
                    emb_bic_list_cur.append(
                        EmbeddedLevelGraph(
                            smooth_LG(sig),
                            mp_dict,
                            {0 : l}  # one for each level
                        )
                    )
            emb_bic_list.append(emb_bic_list_cur)
        # The elements of _bics are now products of the (embedded) bics of the components
        # Careful: The only ones that are not allowed are those, where all
        #       components are on one level!!
        prod_bics = itertools.product(*emb_bic_list)
        for prod_graph in prod_bics:
            if (any(0 in g.dlevels_inv for g in prod_graph) and
                any(-1 in g.dlevels_inv for g in prod_graph)
            ):
                self._bics.append(unite_embedded_graphs(prod_graph))
        return self._bics

#################################################################
#################################################################
#################################################################
#################################################################

class LevelStratum(GeneralisedStratum):
    """
    A stratum that appears as a level of a levelgraph.

    This is a GeneralisedStratum together with a dictionary mapping the
    leg numbers of the (big) graph to the legs of the Generalisedstratum.

    * leg_dict : a (bijective!) dictionary mapping the leg numbers of a graph to the corresponing tuple (i,j), i.e. the point j on the component i.

    """
    def __init__(self,sig_list,res_cond=None,leg_dict=None,xi_top=None):
        super(LevelStratum,self).__init__(sig_list,res_cond,xi_top)
        if leg_dict is None:
            # assume the points were numbered 1...n
            self._leg_dict = {}
            for i in range(len(sig_list)):
                for j in range(sig_list[i].n):
                    self._leg_dict[i+j+1] = (i,j)
        else:
            self._leg_dict = leg_dict
        # build inverse dictonary
        self._inv_leg_dict = dict([(v,k) for k,v in self._leg_dict.items()])

    def __repr__(self):
        return "LevelStratum(sig_list=%r,res_cond=%r,leg_dict=%r,xi_top=%r)" % (self._sig_list,self._res_cond_orig,self._leg_dict,self._xi_top)
    def __str__(self):
        rep = ''
        if self._h0 > 1:
            rep += 'Product of Strata:\n'
        else:
            rep += 'Stratum: '
        for sig in self._sig_list:
            rep += repr(sig) + '\n'
        rep += 'with residue conditions: '
        for res in self._res_cond:
            rep += repr(res) + '\n'
        rep += 'leg dictionary: ' + repr(self._leg_dict) + '\n'
        rep += 'xi_top = ' + repr(self._xi_top)
        return rep

    def __eq__(self,other):
        if not isinstance(other,LevelStratum):
            return False
        return self.uid() == other.uid()

    def smooth_LG(self):
        """
        The smooth EmbeddedLevelGraph inside a LevelStratum.

        Note that the graph might be disconnected!
        
        Returns:
            EmbeddedLevelGraph: The output of unite_embedded_graphs applied to
                the (embedded) smooth_LGs of each component of self.
        """
        graph_list = []
        for i,sig in enumerate(self._sig_list):
            g = smooth_LG(sig)
            dmp = {j:(i,j-1) for j in range(1,sig.n+1)}
            graph_list.append(EmbeddedLevelGraph(g,dmp,{0:0}))
        return unite_embedded_graphs(tuple(graph_list))

    ## Psi classes are numbered according to the points of the stratum, but we want to use them for the points of the graph. The leg_dicts translate between these, we make this a little more user friendly.
    def stratum_number(self,n):
        """
        Returns a tuple (i,j) for the point j on the component i that corresponds to the leg n of the graph.
        """
        return self._leg_dict[n]
    def leg_number(self,n):
        """
        Returns the leg number (of the graph G) that corresponds to the psi class number n.
        """
        return self._inv_leg_dict[n]
    def psi(self,n):
        """
        Return psi class for *leg number* n.

        Note that this implies that the psi classes have been initialised!
        """
        return self._psi_classes[self.psi_number(n)]

    def init_psi_classes(self,G):
        """
        Build LGPsiClasses for all marked points.

        For this, G should be DegLG of the graph that this is a level of.

        Return number of classes created.
        """
        self._psi_classes = {}
        tot = 0
        for k in list(self._inv_leg_dict):
            self._psi_classes[k] = LGPsiClass(self,G,self.leg_number(k))
            tot += 1
        return tot

#################################################################
#################################################################
#################################################################
#################################################################

class EmbeddedLevelGraph(object):
    """
    LevelGraph inside a generalised stratum.

    Note that the points of the enveloping GeneralisedStratum are of the form
    (i,j) where i is the component and j the index of sig of that component,
    while the points of the level graph are numbers 1,...,n.

    Thus, dmp is a dictionary mapping integers to tuples of integers.

    Attributes:
        LG (LevelGraph): underlying LevelGraph
        dmp (dict): (bijective!) dictionary marked points of LG -> points of stratum
        dmp_inv (dict): inverse of dmp
        dlevels (dict): (bijective!) dictionary levels of LG -> new level numbering
        dlevels_inv (dict): inverse of dlevels
        top (GeneralisedStratum): (if self is a BIC) top component
        bot (GeneralisedStratum): (if self is a BIC) bottom component
        clutch_dict (dict): (if self is a BIC) dictionary mapping points of top
            stratum to points of bottom stratum where there is an edge in self.
        emb_top (dict): (if self is a BIC) dictionary mapping points of stratum top
            to the corresponding points of the enveloping stratum.
        emb_bot (dict): (if self is a BIC) dictionary mapping points of stratum bot
            to the corresponding points of the enveloping stratum.
    
    Note that attempting to access any of the attributes top, bot, clutch_dict,
    emb_top or emb_bot will raise a ValueError if self is not a BIC.
    """
    def __init__(self,LG,dmp,dlevels):
        """
        Initialises EmbeddedLevelGraph.
        
        Args:
            LG (LevelGraph): underlying LevelGraph
            dmp (dictionary): (bijective!) dictionary marked points of LG -> points of stratum
            dlevels (dictionary): (bijective!) dictionary levels of LG -> new level numbering
        """
        self.LG = LG
        self.dmp = dmp
        self.dmp_inv = {value: key for key, value in dmp.items()}
        self.dlevels = dlevels
        self.dlevels_inv = {value: key for key, value in dlevels.items()}
        self._top = None
        self._bot = None
        self._clutch_dict = None
        self._emb_top = None
        self._emb_bot = None

    def __repr__(self):
        return "EmbeddedLevelGraph(LG=%r,dmp=%r,dlevels=%r)" % (self.LG, self.dmp, self.dlevels)
    def __str__(self):
        return ("Embedded Level Graph consisting of %s with point dictionary %s and level dictionary %s"
                    % (self.LG, self.dmp, self.dlevels))
    
    def __eq__(self,other):
        if not isinstance(other, EmbeddedLevelGraph):
            return False
        return self.LG == other.LG and self.dmp == other.dmp and self.dlevels == other.dlevels
    
    def is_bic(self):
        return self.LG.is_bic()

    def is_isomorphic(self,other):
        # TODO: Rethink isomorphisms of embedded graphs!!!
        pass

    @property
    def top(self):
        if self._top is None:
            self.split()
        return self._top

    @property
    def bot(self):
        if self._bot is None:
            self.split()
        return self._bot

    @property
    def clutch_dict(self):
        if self._clutch_dict is None:
            self.split()
        return self._clutch_dict

    @property
    def emb_bot(self):
        if self._emb_bot is None:
            self.split()
        return self._emb_bot

    @property
    def emb_top(self):
        if self._emb_top is None:
            self.split()
        return self._emb_top

    def split(self):
        """
        Splits embedded BIC self into top and bottom component.
        
        Raises:
            ValueError: Raised if self is not a BIC.
        
        Returns:
            tuple: tuple consising of
                    * LevelStratum: top component
                    * LevelStratum: bottom component
                    * clutch_dict: clutching dictionary mapping ex-half-edges on 
                        top to their partners on bottom (both as points in the 
                        respective strata!)
                    * emb_top: a dictionary embedding top into the stratum of self
                    * emb_bot: a dictionary embedding bot into the stratum of self
        
        Note that clutch_dict, emb_top and emb_bot are dictionaries between 
        points of strata, i.e. after applying dmp to the points!
        """
        if not self.is_bic:
            raise ValueError(
                    "Error: %s is not a BIC! Cannot be split into Top and Bottom component!"
                    % self)
        self._top = self.LG.stratum_from_level(0)
        self._bot = self.LG.stratum_from_level(-1)
        # To construct emb_top and emb_bot, we have to combine self.dmp with the
        # the leg_dicts of top and bot.
        # More precisely: emb_top is the composition of the inverse of the leg_dict
        # of top, i.e. top.stratum_number, and self.dmp
        # (giving a map from the points of top to the points of the enveloping
        # stratum of self) and the same for bot.
        # We implement this by iterating over the marked points of self on top level,
        # which are exactly the keys of self.dmp that are on top level.
        # Note that we make extra sure that we didn't mess up the level numbering by
        # using the relative level numbering (where the top level is guaranteed to be 0
        # and the bottom level is 1 (positive!)).
        self._emb_top = {self._top.stratum_number(l) : self.dmp[l]
                            for l in iter(self.dmp)
                                if self.LG.level_number(self.LG.levelofleg(l)) == 0}
        self._emb_bot = {self._bot.stratum_number(l) : self.dmp[l]
                            for l in iter(self.dmp)
                                if self.LG.level_number(self.LG.levelofleg(l)) == 1}
        # Because this is a BIC, all edges of self are cut in this process
        # and this is exactly the dictionary we must remember
        # WARNING: Here we assume that e[0] is on top level and e[1] is on bottom
        #   This is assured by tidy_up, e.g. after initialisation!
        # Note that all these dictionaries map points of GeneralisedStrata to each
        # other so we must take the corresponding stratum_number!
        self._clutch_dict = {self._top.stratum_number(e[0]) : self._bot.stratum_number(e[1])
                                    for e in self.LG.edges}
        return (self._top,self._bot,self._clutch_dict,self._emb_top,self._emb_bot)