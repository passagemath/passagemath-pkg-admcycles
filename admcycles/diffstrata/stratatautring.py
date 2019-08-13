from __future__ import absolute_import
from __future__ import print_function

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.structure.formal_sum import FormalSum, FormalSums # pylint: disable=import-error
from sage.rings.rational_field import QQ # pylint: disable=import-error
from sage.misc.cachefunc import cached_function # pylint: disable=import-error

import admcycles.diffstrata.stratum

from copy import deepcopy

# TODO : Rename this to DegenerationGraph?
class DegenerationGraph (SageObject):
    """
    The degeneration graph of the Stratum X.

    This class will contain objects DegLG for every graph in X together with the graph morphisms that give the (un)degenerations.

    INPUT:

    * X : Stratum

    Note that we implicitly assume that X knows all its non-horizontal divisors, i.e. that X.nh_graphs() has been generated!

    The main reason to have this as a separate class is that we don't care how nh_graphs() was calculated and can extract once and for all the stuff we need to calculate with the DegLGes.

    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=Stratum((1,1),bare=True); X.find_all(quiet=True)
        Projective stratum of signature (1, 1)
        All preimages calculated!
        Stratum (1, 1)
        Total graphs found: 37
        More precisely, we now have
        1 graphs of codimension 0 ; of these 0 have a horizontal edge.
        5 graphs of codimension 1 ; of these 1 have a horizontal edge.
        11 graphs of codimension 2 ; of these 7 have a horizontal edge.
        14 graphs of codimension 3 ; of these 13 have a horizontal edge.
        6 graphs of codimension 4 ; of these 6 have a horizontal edge.
        Total graphs: 37
        All graphs found are stored in .graph_list()
        Adopting graphs....
        sage: R=DegenerationGraph(X)
        Setting up Degeneration graph for Projective stratum of signature (1, 1)
        We have 4 (non-horizontal) divisors.
        Writing each level graph as a product of divisors...
        Done.
        Recomputing undegenerations...
        Done.
        Initialsing all psi classes
        60 psi classes created.
    """
    def __init__(self,X):
        self._X = X
        print("Setting up", self)
        # data of X that we need in DegLGes
        self._BIC_list = [[g,g.invariant()] for g in X.nh_graphs()[1]] # maybe do this through caching like in admcycles?
        # We number the Divisors sorted by their invariants:
        self._BIC_list = sorted(self._BIC_list,key=lambda k: k[1])
        self._BIC = [g for g,inv in self._BIC_list]
        self._BIC_inv = [inv for g,inv in self._BIC_list]
        self._n = X.dim()
        self._N = len(self._BIC)
        print("We have", self._N, "(non-horizontal) divisors.")
        print("Writing each level graph as a product of divisors...")
        self._graphs = [] # only nh graphs considered!
        self._graph_prods = [] # record [indices of BIC,uniqueness]
        self._setup_graph_lists()
        print("Done.")
        print("Recomputing undegenerations...")
        for gl in self._graphs:
            for g in gl:
                g._find_undegenerations()
        print("Done.")
        print("Initialsing all psi classes")
        print(self._init_psis(), "psi classes created.")

    def __repr__(self):
        return "DegenerationGraph(X=%r)" % self._X
    def __str__(self):
        return "Degeneration graph for %s" % self._X

    def _find_in_BICs(self,G):
        """
        Find index of G in BIC.

        Returns a tuple (i,iso), where i is the index in _BIC and iso is the isomorphism G -> _BIC[i], or False (+ printed warning) if graph not found.

        This is a reimplementation of admcycles deggrfind; as we don't have caching yet, this lives inside this class where the invariants of BIC were computed once in the constructor.

        TODO : sort out isomorphisms!
        """
        Ginv = G.invariant()
        for i,inv in enumerate(self._BIC_inv):
            if Ginv == inv:
                (isobool,isos) = G.is_isomorphic(self._BIC[i],adddata=True)
                if isobool:
                    return (i,isos[0])
        # none found:
        print("Oops,", G, "does not seem to be in BIC!")
        return False

    def _setup_graph_lists(self):
        """
        To each element of X.nh_graphs(), we create and save an DegLG object as well as a list of their product representations. We flag these, if they are not unique (i.e. if the product of divisors has several irreducible components).
        """
        ## generate and save DegLGes for all graphs
        ## we use the coordinates in the list as a hash
        # first element is smooth stratum:
        self._graphs = [[DegLG.hashable(self._X.graph_list()[0][0],self,(0,0))]]
        # for divisors we use ordering of BIC, not of _X.graph_list() !!!
        self._graphs += [[DegLG.hashable(g,self,(1,i))
                                for i,g in enumerate(self._BIC)]]
        for l in range(2,len(self._X.nh_graphs())):
            self._graphs += [[DegLG.hashable(g,self,(l,i))
                                for i,g in enumerate(self._X.nh_graphs()[l])]]
        ## generate nested list of prod_lists
        # note that here the prod_lists are sorted, as we only want them for lookup purposes.
        self._graph_prods = [[[sorted(g._prod_list),True] for g in gl] for gl in self._graphs]
        ## mark those as False that appear multiple times
        for pl in self._graph_prods:
            n = len(pl)
            for i in range(n):
                if pl[i][1] == False:
                    continue
                for j in range(i+1,n):
                    if pl[j][1] == True and pl[j][0] == pl[i][0]:
                        pl[i][1] = False
                        pl[j][1] = False

    def _init_psis(self):
        """
        Create psi classes for all levels of all graphs in _graphs.

        Return the total number of classes created.
        """
        tot = 0
        for gl in self._graphs:
            for g in gl:
                tot += g.init_psi_list()
        return tot

    def find_graph_as_prod(self,prod):
        """
        Given a list/set of indices of BIC, return a (possibly empty) list of the indices where to find the product of these in _graphs
        """
        prod = sorted(list(prod))
        codim = len(prod)
        # search for graphs with _prod_set==union
        iter = ([i,[pr,unique]] for i,[pr,unique] in enumerate(self._graph_prods[codim]) if pr == prod)
        try:
            [i,[pr,unique]] = next(iter)
        except StopIteration:
            # none found
            return []
        if unique:
            return [(codim,i)]
        else:
            # pick up rest:
            components = [[i,[pr,unique]]] + list(iter)
            return [(codim,i) for i,[pr,unique] in components]

#################################################################
#################################################################
#################################################################
#################################################################

class DegLG (SageObject):
    """
    This is essentially just a wrapper for a LevelGraph but knows about the
    degeneration graph of the Stratum (in R)

    INPUT:

      * G : LevelGraph
      * DG : DegenerationGraph ring of some stratum (preferably the _paren_stratum of G)

    Alternatively, we can call DegLG.hashable to add a hash (default are the coordinates inside the degeneration graph).
    """
    def __init__(self, G, DG):
        self._G = G
        self._DG = DG
        self._l = G.numberoflevels()
        self._levels = [] # initialised later
        self._prod_list = []
        self._prod_isoms = []
        self._compute_prod()
        self._prod_set = set(self._prod_list)
        self._undegenerations = [] # initialised later
        self._leg_maps = [] # initialised later
        self._hash = (0,0)
    @classmethod
    def hashable(cls,G,DG,hash):
        g = cls(G,DG)
        g._hash = hash
        return g

    def __hash__(self):
        return hash(self._hash)

    def __repr__(self):
        return "DegLG(G=%r,DG=%r)" % (self._G,self._DG)
    def __str__(self):
        return ''.join([str(self._G), " as class in the Tautological Ring ", str(self._DG)])

    ## comparisons are based on _prod_set, i.e. writing G as a product of divisors
    ## Note that these are "inverted", as Gamma_1 < Gamma_2 if Gamma_2 is over Gamma_1, i.e. is the product of a subset of divisors
    def __le__(self,other):
        # overload <=
        if isinstance(other,DegLG):
            return self._prod_set >= other._prod_set
        else:
            return NotImplemented
    def __lt__(self,other):
        # overload <
        if isinstance(other,DegLG):
            return self._prod_set > other._prod_set
        else:
            return NotImplemented
    def __ge__(self,other):
        # overload >=
        if isinstance(other,DegLG):
            return self._prod_set <= other._prod_set
        else:
            return NotImplemented
    def __gt__(self,other):
        # overload >
        if isinstance(other,DegLG):
            return self._prod_set < other._prod_set
        else:
            return NotImplemented
    def __eq__(self,other):
        # overload ==
        if isinstance(other,DegLG):
            return self._prod_set == other._prod_set
        else:
            return NotImplemented

    ## Multiplication
    def __mul__(self,other):
        if isinstance(other,DegLG) and self._DG == other._DG:
            # this should be a coercion to DecLGTautClass
            # the actual work of finding the product is in self.find_common_degenerations()
            pass

        else:
            prod = deepcopy(self)
            prod._coefficient *= other
            return prod
    def __rmul__(self,other):
        return self.__mul__(other)

    def _compute_prod(self):
        """
        Find the indices of delta(i) in BIC and the appropriate isomorphisms.
        """
        for i in range(1,self._l):
            D = self._G.delta(i,quiet=True)
            try:
                (index,isom) = self._DG._find_in_BICs(D)
            except TypeError:
                raise RuntimeError("delta(%i) of"%i, self._G, "is not in BIC!")
            self._prod_list += [index]
            self._prod_isoms += [isom]

    def _find_undegenerations(self):
        """
        Initialise the list _undegenerations consisting of the l-1 codimension l-1 graphs obtained by squish_vertical and _und_isoms consisting of the isomorphisms

        More precisely:
        _undegenerations = [x_0,...,x_l-1]
        where x_i is the tuple (c,j) such that the graph of R._graphs[c][j] is isomorphic to self._G.squish_vertical(internal_level_number(i))
        _leg_maps = [f_0,...,f_l-1]
        where f_i is the leg map of the (first) isomorphism squish_vertical(i) -> R._graphs[x_i] with all squished legs of self._G assigned None
        """
        self._undegenerations = []
        self._leg_maps = []
        for l in range(self._l-1):
            # squish
            (G,_success,legs_lost) = self._G.squish_vertical(self._G.internal_level_number(l),quiet=True,adddata=True)
            # record squished edges
            leg_map = dict(zip(legs_lost,len(legs_lost)*[None]))
            # find candidates:
            # the prod_list of squish_horizontal(l) is the prod_list of self with the l-th item removed (this is the only divisor that's obtained by NOT squishing the l-th level)
            prod_list = deepcopy(self._prod_list)
            prod_list.pop(l)
            candidates = self._DG.find_graph_as_prod(prod_list)
            found = False
            for cand in candidates:
                candidate = self._DG._graphs[cand[0]][cand[1]]._G
                if candidate == G:
                    # leg_map is the identity
                    leg_map.update([(n,n) for n in G.leglist])
                    found = True
                    break
                # calculate isomorphisms
                (iso,isos) = G.is_isomorphic(candidate,adddata=True)
                if iso:
                    # isomorphisms consist of a dictionary of vertices, legs and levels
                    # pick first
                    (_dV,dL,_dLev) = isos[0]
                    leg_map.update(dL)
                    found = True
                    break
            if not found:
                raise RuntimeError("Oops, squishing level", l, "of", self, "does not seem to yield a known level graph, but", G)
            self._undegenerations += [cand]
            self._leg_maps += [leg_map]

    def as_product(self):
        """
        Write G as a product of divisors.

        Returns a list of indices of self._BIC.
        Note that these are not sorted, but correspond to the delta(i) that was applied (so essentially [delta(i) for i in levels])
        """
        return self._prod_list

    def _init_level_list(self):
        """
        Initialise the level list with the LevelStrata for all levels.
        """
        self._levels = [self._G.stratum_from_level(l) for l in range(self._l)]

    def init_psi_list(self):
        """
        Create psi classes for all LevelStrata in _levels.

        Return number of classes created.
        """
        self._init_level_list()
        tot = 0
        for ls in self._levels:
            tot += ls.init_psi_classes(self)
        return tot

    def find_common_degenerations(self,other):
        """
        Find the common degenerations of self and other.

        INPUT :

            other : DegLG

        Returns a list of DegLGs and graph morphisms?
        """
        # Multiplication of two graphs works by combining their prod_sets and adding normal bundles for divisors that appear in both graphs
        # Note that we have to be more careful in case the product of divisors consists of several graphs (i.e. the prod_list is not unique)
        union = self._prod_set.union(other._prod_set)
        isec = self._prod_set.intersection(other._prod_set)
        # sort these
        union = sorted(list(union))
        isec = sorted(list(isec))
        # the underlying graph is (almost) determined by union:
        graph_coords = self._DG.find_graph_as_prod(union)
        if graph_coords == []:
            raise RuntimeError("No graph corresponding to divisor product %s found!" % union)
        intersection_graphs = [self._DG._graphs[c[0]][c[1]]
                                    for c in graph_coords]
        # TODO : Graph morphisms...
        return intersection_graphs

    def get_undegeneration_maps(self,other):
        """
        Returns a list of undegeneration maps (leg_maps) from other to self (where self is a degeneration of other)

        THE LEGMAP SHOULD GO FROM other TO self!!!

        TODO : Implement

        Q : What should happen if self is not a degeneration of other?
        """
        return []


#################################################################
#################################################################
#################################################################
#################################################################

class LGPsiClass (SageObject):
    """
    A Psi class on a LevelStratum of a LevelGraph G for the marked point n.

    INPUT :

      * X : LevelStratum Psi lives on
      * G : DegLG associated to some LevelGraph
      * n : Marked point of the LevelStratum
    """
    def __init__(self,X,G,n):
        self._X = X
        self._LG = G
        self._G = G._G # LevelGraph
        self._n = n # note that this will usually be a tuple (!)
        self._DG = G._DG # DegenerationGraph
        self._l = self._G.levelofleg(n)

    def __repr__(self):
        return "LGPsiClass(X=%r,G=%r,n=%r)" % (self._X,self._G, self._n)
    def __str__(self):
        return "Psi class of point %s on %s of Graph %s" % (self._n,self._X,self._G)

    def get_prod(self):
        """
        Return associated level graph as a product of BICs.
        """
        return self._LG.as_product()

#################################################################
#################################################################
#################################################################
#################################################################

@cached_function
def gen_DG_from_file(filename):
    X=admcycles.diffstrata.stratum.Stratum.from_file(filename)
    return DegenerationGraph(X)

#################################################################
#################################################################
#################################################################
#################################################################

class TautRing (FormalSums):
    """
    The Tautological Ring for the stratum with degeneration graph DG.

    Elements are formal sums of DecLGTautClasses.
    """
    def __init__(self,filename):
        FormalSums.__init__(self,QQ)
        self._DG = gen_DG_from_file(filename)

    def __repr__(self):
        return "TautRing(DG=%r)" % self._DG

    def dec_class(self,cG,Psis=[],coefficient=1):
        return DecLGTautClass(self,cG,Psis,coefficient)

#################################################################
#################################################################
#################################################################
#################################################################

class DecLGTautClass (FormalSum):
    """
    A (formal) product of Psi classes on an DegLG.

    INPUT :

      * cG : the DegLG that we live on
      * Psis : List of LGPsiClass objects in R
      * coefficient (default = 1)
    """
    def __init__(self,parent,cG,Psis=[],coefficient=1):
        # parent is TautRing of DegenerationGraph of cG
        # "summand" is hash of cG
        FormalSum.__init__(self,[(coefficient,cG._hash)],parent=parent)
        self._hash = cG._hash
        self._cG = cG
        self._Psis = Psis
        self._coefficient = coefficient

    def __repr__(self):
        return "DecLGTautClass(cG=%r,Psis=%r,coefficient=%r)" % (self._cG,self._Psis,self._coefficient)
    def __str__(self):
        str = "Product of Psi classes on %s: %s" % (self._cG,self._coefficient)
        for psi in self._Psis:
            str += "*" + str(psi)
        return str

    def _add_(left,right):
        return DecLGTautClass(left.parent(), left + right)

    def pull_back(self,other):
        """
        Pull back the decoration to the DegLG other (which should be a degeneration of self!)
        """
        leg_maps = other.get_undegeneration_maps(self)
        psi_pullbacks = []
        for leg_map in leg_maps:
            psi_pullback = {leg_map[i]:self._Psis[i]
                                        for i in self._Psis.keys()}
            psi_pullbacks.append(psi_pullback)
        # Todo: return sum?
        return sum([self.parent().dec_class(other,psi) for psi in psi_pullbacks])
