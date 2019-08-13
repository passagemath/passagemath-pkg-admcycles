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

def generate_clutchings(sig_top,sig_bot):
    """
    Generate all legal dictionaries of clutchings of the (gen.) strata sig_top and sig_bot.

    TODO: Check for residue conditions
    
    Args:
        sig_top (tuple of int): signature of the top stratum
        sig_bot (tuple of int): signature of the bottom stratum
    
    Returns:
        list (dictionary): dict sig_top indices->sig_bot indices
    """
    pass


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
        self._bics = []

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
            list: self._bics i.e. a list of tuples of EmbeddedLevelGraphs
                (each tuple consists of one EmbeddedLevelGraph for every
                connected component).
        """
        ## The BICs are the products of BICs for each connected component
        ## (satisfying the residue condition).
        ## Moreover, if there are several connected components, we also need
        ## to include the smooth stratum on each level.
        emb_bic_list = []

        ## First, we establish the dictionaries for the EmbeddedLevelGraphs:
        ## * the marked points of the stratum are numbered 1,...,n
        ## * we number the marked points of the first connected component
        ##      1,...,n_1, the points of the second n_1+1,....,n_1+n_2, etc.
        sub_total = 0  # sums of the n_i
        for sig in self._sig_list:
            # TODO: Not sure if it is good to hard-code this!!
            # currently this relies on bic_generator to number the points correctly!
            mp_dict = {i : i + sub_total for i in range(1,len(sig)+1)}
            sub_total += sig.n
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
                self._bics.append(prod_graph)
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
        if leg_dict == None:
            # assume the points were numbered 1...n
            self._leg_dict = {}
            for i in range(len(sig_list)):
                for j in range(len(sig_list[i])):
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

    ## Psi classes are numbered according to the points of the stratum, but we want to use them for the points of the graph. The leg_dicts translate between these, we make this a little more user friendly.
    def psi_number(self,n):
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
    
    Attributes:
        LG (LevelGraph): underlying LevelGraph
        dmp (dictionary): (bijective!) dictionary marked points of LG -> new numbering
        dmp_inv (dictionary): inverse of dmp
        dlevels (dictionary): (bijective!) dictionary levels of LG -> new level numbering
        dlevels_inv (dictionary): inverse of dlevels
    """
    def __init__(self,LG,dmp,dlevels):
        """
        Initialises EmbeddedLevelGraph.
        
        Args:
            LG (LevelGraph): underlying LevelGraph
            dmp (dictionary): (bijective!) dictionary marked points of LG -> new numbering
            dlevels (dictionary): (bijective!) dictionary levels of LG -> new level numbering
        """
        self.LG = LG
        self.dmp = dmp
        self.dmp_inv = {value: key for key, value in dmp.items()}
        self.dlevels = dlevels
        self.dlevels_inv = {value: key for key, value in dlevels.items()}

    def __repr__(self):
        return "EmbeddedLevelGraph(LG=%r,dmp=%r,dlevels=%r)" % (self.LG, self.dmp, self.dlevels)
    def __str__(self):
        return ("Embedded Level Graph consisting of %s with point dictionary %s and level dictionary %s"
                    % (self.LG, self.dmp, self.dlevels))
