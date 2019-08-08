from __future__ import absolute_import
from __future__ import print_function

import admcycles.diffstrata.levelgraph
from admcycles.diffstrata.stratatautring import LGPsiClass
from admcycles.diffstrata.bic import bic_alt as bic

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.matrix.constructor import matrix # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error

from sage.misc.cachefunc import cached_function # pylint: disable=import-error

from copy import deepcopy


# class ClutchableStratum(stratum.Stratum):
#     """
#     PROBABLY WE DON'T WANT/NEED THIS!!!
#     USE LevelStratum FOR NOW!!!
#
#
#     A (possibly disconnected) stratum that can occur as a subgraph of a levelgraph and can therefore be clutched together to give another level graph.
#
#     INPUT :
#
#     * str_list : list of strata signature for each connected component, i.e. of the form [(sig_1),(sig_2),...,(sig_n)] where sig_i is a signature tuple to be passed to Stratum.
#
#     * attached_points : nested list of indices. For each stratum in str_list, the subset of the signature tuple that is not free (i.e. can be clutched to another stratum).
#
#     * levels : list of a level for each connected component. By default the list is empty and all components will be placed on the same level.
#
#     * res_cond : list of residue conditions, i.e. a subdivision of attached_points that are attached to the same connected component (is this enough??). Default is [], i.e. no extra conditions.
#
#     * stackiness : fraction that remembers the stackiness of a larger graph (default 1).
#     """
#     def __init__(self,str_list,attached_points=[],levels=[],res_cond=[],stackiness=1):
#         self._h0 = len(str_list)
#         self._str_list = []
#         for sig in str_list:
#             # we take bare strata for now, otherwise this could take a long time....
#             self._str_list += [Stratum(sig,True)]
#         # all other properties are assigned to the connected components
#         if attached_points == []:
#             for X in self._str_list:
#                 X._attached_points = []
#         else:
#             if len(attached_points) != self._h0:
#                 raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(attached_points), "attached points provided!")
#             for i,X in enumerate(self._str_list):
#                 X._attached_points = attached_points[i]
#         self._levels = levels
#         if levels == []:
#             for X in self._str_list:
#                 X._level = 0
#                 self._levels += [0]
#         else:
#             if len(levels) != self._h0:
#                 raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(levels), "levels provided!")
#             for i,X in enumerate(self._str_list):
#                 X._level = levels[i]
#         if res_cond == []:
#             for X in self._str_list:
#                 X._res_cond = []
#         else:
#             if len(res_cond) != self._h0:
#                 raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(res_cond), "residue conditions provided!")
#             for i,X in enumerate(self._str_list):
#                 X._res_cond = res_cond[i]
#         self._initpoly()
#
#     def _initpoly(self):
#         """
#         Initialise polynomial rings to model chow ring??
#         """
#         pass
#
#     def dim(self):
#         """
#         The dimension is the sum of the the dimensions of the connected components minus their residue conditions (and something with the number of connected components - levels?)
#         """
#         d = 0
#         for X in self._str_list:
#             d += X.dim() + 1 # projective should be undone
#             if len(X._res_cond) >= 1:
#                 d -= (len(X._res_cond)-1)
#             d += 1 # connected components for level contribution
#         d -= len(set(self._levels))
#         d -= 1 # projective
#         return d

def one_zero(b):
    """
    Return 1 if b==True, else 0.
    """
    if b:
        return 1
    else:
        return 0

def smooth_LG(sig):
    """
    The smooth (i.e. one vertex) LevelGraph in the stratum (sig).
    
    Args:
        sig (tuple): signature of the stratum.
    
    Returns:
        LevelGraph: The smooth graph in the stratum.
    """
    g = sum(sig)/2 + 1
    n = len(sig)
    return admcycles.diffstrata.levelgraph.LevelGraph.fromPOlist([g],[list(range(1,n+1))],[],sig,[0])

#################################################################
#################################################################
#################################################################
#################################################################

class GeneralisedStratum(SageObject):
    """
    A union of strata with residue conditions (and possibly a top power of xi).

    A GeneralisedStratum should be uniquely identified by the following information:

    * sig_list : list of signatures [sig_1,...,sig_n], where sig_i is a tuple of poleorders of the component i,

    * res_cond : list of residue conditions, i.e. [R_1,...,R_n] where each R_l is a list of tuples (i,j), corresponding to the j-th component of sig_i, that share a residue condition (i.e. the residues at these poles add up to 0).
    Note that the residue theorem for each component will be added automatically.

    * xi_top : the top power of xi

    * TODO: Stackiness
    """
    def __init__(self,sig_list,res_cond=None,xi_top=None):
        self._h0 = len(sig_list)
        self._sig_list = sig_list
        self._n = len(flatten(sig_list)) # total number of points
        self._g = [(sum(sig)+2)/2 for sig in sig_list]
        # remember poles as (i,j) where i is the component and j is the index in sig_i
        self._polelist = [(i,j) for i,sig in enumerate(self._sig_list) for j,a in enumerate(sig) if a < 0]
        self._p = len(self._polelist)
        if res_cond is None:
            res_cond = []
        self._res_cond_orig = res_cond
        self._res_cond = res_cond
        # add the conditions for the residue theorem (in the worst case, this becomes redundant....)
        for i,sig in enumerate(sig_list):
            self._res_cond += [[(i,j) for j,p in enumerate(sig) if p < 0]]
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
            rep += repr(sig) + '\n'
        rep += 'with residue conditions: '
        for res in self._res_cond:
            rep += repr(res) + '\n'
        rep += 'xi_top = ' + repr(self._xi_top)
        return rep

    @cached_function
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
            ssig = sorted(enumerate(sig), key=lambda k: k[1])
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

    @cached_function
    def residue_matrix(self):
        """
        Calculate the matrix associated to the residue space, i.e. a matrix with a line for every residue condition and a column for every pole of self.

        The residue conditions consist of the ones coming from the GRC (in _res_cond) and the residue theorem on each component.
        """
        res_vec = []
        for res_c in self._res_cond:
            res_vec += [[one_zero(p in res_c) for p in self._polelist]]
        return matrix(res_vec)

    @cached_function
    def dim(self):
        """
        Return the dimension of the stratum, that is the sum of 2g_i + n_i - 1 - residue conditions for each component -1 for projective.

        The residue conditions are given by the rank of the residue matrix.
        """
        return (sum([2*self._g[i] + len(self._sig_list[i]) - 1 for i in range(self._h0)]) 
                    - self.residue_matrix().rank() - 1)
    
    def gen_bic(self):
        """
        Generates all BICs (using bic) as EmbeddedLevelGraphs.
        """
        
        if self._h0 > 1:
            # we need the smooth component on each level
            pass
    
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
        self.dleves_inv = {value: key for key, value in dlevels.items()}