from copy import deepcopy
from collections import defaultdict
import itertools

# pylint does not know sage
from sage.combinat.set_partition import SetPartitions  # pylint: disable=import-error
from sage.functions.generalized import sign  # pylint: disable=import-error
from sage.graphs.graph import Graph  # pylint: disable=import-error
from sage.misc.flatten import flatten  # pylint: disable=import-error
from sage.misc.mrange import cartesian_product_iterator  # pylint: disable=import-error
from sage.plot.text import text  # pylint: disable=import-error
from sage.rings.integer_ring import ZZ  # pylint: disable=import-error
from sage.structure.sage_object import SageObject  # pylint: disable=import-error
from sage.arith.misc import gcd  # pylint: disable=import-error

from admcycles.admcycles import GraphIsom
from admcycles.stable_graph import StableGraph as stgraph
from admcycles.diffstrata.sig import KSignature

###
### We should move a lot of methods back to LevelGraph!!!
###

def smooth_KLG(sig):
    """
    The smooth (i.e. one vertex) KLevelGraph in the stratum (sig).

    INPUT:

    sig (KSignature): signature of the stratum.

    OUTPUT:

    KLevelGraph: The smooth graph in the stratum.
    """
    return KLevelGraph.fromPOlist(
        [sig.g], [list(range(1, sig.n + 1))], [], sig.sig, [0], sig.k)


class KLevelGraph(SageObject):
    r"""
    Create a (stable) level graph for a k-differential.

    .. NOTE::

        This is a low-level class and should NEVER be invoked directly!
        Preferably, ``EmbeddedLevelGraphs`` should be used and these should be
        generated automatically by ``Stratum`` (or ``GeneralisedStratum``).

    .. NOTE::

        We do not inherit from stgraph/StableGraph anymore, as KLevelGraphs
        should be static objects!

    Extends admcycles stgraph to represent a level graph as a stgraph,
    i.e. a list of genera, a list of legs and a list of edges, plus a list of
    poleorders for each leg and a list of levels for each vertex.

    Note that the class will warn if the data is not admissible, i.e. if the
    graph is not stable or the pole orders at separating nodes across levels do
    not add up to -2 or -1 on the same level (unless this is suppressed with
    quiet=True).

    INPUT:

    genera : list
    List of genera of the vertices of length m.

    legs : list
    List of length m, where ith entry is list of legs attached to vertex i.
    By convention, legs are unique positive integers.

    edges : list
    List of edges of the graph. Each edge is a 2-tuple of legs.

    poleorders : dictionary
    Dictionary of the form leg number : poleorder

    levels : list
    List of length m, where the ith entry corresponds to the level of
    vertex i.
    By convention, top level is 0 and levels go down by 1, in particular
    they are NEGATIVE numbers!

    k : int
    The order of the differential.

    quiet : optional boolean (default = False)
    Suppresses most error messages.

    ALTERNATIVELY, the pole orders can be supplied as a list by calling
    KLevelGraph.fromPOlist:
    poleorders : list
    List of order of the zero (+) or pole (-) at each leg. The ith element
    of the list corresponds to the order at the leg with the marking i+1
    (because lists start at 0 and the legs are positive integers).

    EXAMPLES:

    Creating a level graph with three components on different levels of genus 1,
    3 and 0. The bottom level has a horizontal node.::

        sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
        sage: G = KLevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[2,-2,0,6,-2,0,-1,-1,0],[-2,-1,0],1); G  #  doctest: +SKIP
        KLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],1,True)

    or alternatively::

        sage: KLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],1,quiet=True)
        KLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],1,True)

    Creating a level graph with two components on different levels of genus 1 and 1 and a quadratic differential.::

        sage: KLevelGraph.fromPOlist([1,1],[[1],[2,3]],[(1,2)],[0,-4,4],[0,-1],2)
        KLevelGraph([1, 1],[[1], [2, 3]],[(1, 2)],{1: 0, 2: -4, 3: 4},[0, -1],2,True)

    We get a warning if the graph has non-stable components: (not any more ;-))::

        sage: G = KLevelGraph.fromPOlist([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[2,-2,0,6,-2,0,-1,-1,0,-2],[-3,-2,0,-1],1); G  # doctest: +SKIP
        Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
        Warning: Graph not stable!
        KLevelGraph([1, 3, 0, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]],[(3, 2), (6, 5), (7, 8), (9, 10)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0, 10: -2},[-3, -2, 0, -1],1,True)
    """
    def __init__(self, genera, legs, edges,
                 poleorders, levels, k, quiet=False):
        checks = False
        if len(genera) != len(legs):
            raise ValueError('genera and legs must have the same length')
        self.genera = genera
        self.legs = legs
        self.edges = edges
        self.poleorders = poleorders
        self.levels = levels
        self.k = k
        # the signature consists of the marked points that are not half-edges
        sig_list = tuple(poleorders[l] for l in self.list_markings())
        self.sig = KSignature(sig_list, k)
        # associated stgraph...
        self._stgraph = None
        self._init_more()  # initiate some things and make sure all is in order
        if checks:
            self.checkadmissible(quiet)
        self._has_long_edge = None
        self._is_long = {}
        self._is_bic = None
        self.quiet = quiet

    @classmethod
    def fromPOlist(cls, genera, legs, edges,
                   poleordersaslist, levels, k, quiet=False):
        """
        This gives a KLevelGraph where the poleorders are given as a list, not
        directly as a dictionary.
        """
        # translate poleorder list to dictionary:
        sortedlegs = sorted(flatten(legs))
        if len(sortedlegs) != len(poleordersaslist):
            raise ValueError("Numbers of legs and pole orders do not agree!" +
                             " Legs: " + repr(len(sortedlegs)) +
                             " Pole orders: " + repr(len(poleordersaslist)))
        poleorderdict = {sortedlegs[i]: poleordersaslist[i]
                         for i in range(len(sortedlegs))}
        return cls(genera, legs, edges, poleorderdict, levels, k, quiet)

    def __repr__(self):
        return "KLevelGraph(" + self.input_as_string() + ")"

    def __hash__(self):
        return hash(repr(self))

    def __str__(self):
        return (
            "KLevelGraph " +
            repr(
                self.genera) +
            ' ' +
            repr(
                self.legs) +
            ' ' +
            repr(
                self.edges) +
            ' ' +
            repr(
                self.poleorders) +
            ' ' +
            repr(
                self.levels) +
            ' ' +
            repr(
                self.sig.k))

    def input_as_string(self):
        """
        return a string that can be given as argument to __init__ to give self
        """
        return (repr(self.genera) + ',' + repr(self.legs) + ',' +
                repr(self.edges) + ',' + repr(self.poleorders) + ',' +
                repr(self.levels) + ',' + repr(self.sig.k) + ',True')

    def __eq__(self, other):
        if not isinstance(other, KLevelGraph):
            return False
        return (
            self.genera == other.genera) and (
            self.levels == other.levels) and (
            self.legs == other.legs) and (
                set(
                    self.edges) == set(
                        other.edges)) and (
                            self.poleorders == other.poleorders) and (
                                self.sig.k == other.sig.k)

    # reimplementing the admcycles stuff we use:
    def g(self):
        genus = sum(self.genera) + len(self.edges) - \
            len(self.genera) + ZZ.one()
        assert genus == self.sig.g, "Signature %r does not match %r!" % (
            self.sig, self)
        return genus

    @property
    def stgraph(self):
        if self._stgraph is None:
            self._stgraph = stgraph([int(g) for g in self.genera],
                                    [[int(l) for l in leg_list]
                                     for leg_list in self.legs],
                                    self.edges,
                                    check=False)
        return self._stgraph

    def list_markings(self, v=None):
        r"""
        Return the list of markings (non-edge legs) of self at vertex v.
        """
        if v is None:
            return tuple(j for v in range(len(self.genera))
                          for j in self.list_markings(v))
        s = set(self.legs[v])
        for e in self.edges:
            s -= set(e)
        return tuple(s)

    @property
    def prongs(self):
        """
        Generate the dictionary edge : prong order.
        The prong order is the pole order of the higher-level pole +1
        """
        return {e: self.prong(e) for e in self.edges}

    ##########################################################
    # Interface:
    #   --- provide a series of methods that translate various data
    #   (maybe this can be optimised by smart caching later, so only
    #    these should be used...)
    # up to now, we have:
    #    * vertex : (overloaded from admcycles)
    #            INPUT : leg
    #            returns : vertex of leg (index of genera)
    #    * vertex_list :
    #            returns : list of vertices (index of genera)
    #    * edges_list :
    #            returns : list of edges
    #    * levelofvertex :
    #            INPUT : index of genera
    #            returns : level number (negative)
    #    * levelofleg :
    #            INPUT : leg label (given as positive integer)
    #            returns : level number (negative)
    #    * orderatleg :
    #            INPUT : leg label (given as positive integer)
    #            returns : poleorder (integer)
    #    * ordersonvertex :
    #            INPUT : index of genera
    #            returns : list of poleorders (integers)
    #    * verticesonlevel :
    #            INPUT : level number (negative)
    #            returns : list of indices of genera
    #    * edgesatvertex :
    #            INPUT : index of genera
    #            returns : list of edges
    #    * legsatvertex :
    #            INPUT : index of genera
    #            returns : list of legs
    #    * simplepolesatvertex :
    #            INPUT : index of genera
    #            returns : list of legs with pole order -1
    #    * genus :
    #            INPUT : index of genera
    #            returns : genus
    #    * codim :
    #            returns : codimension
    #    * is_bic :
    #            returns : boolean
    #    * edgesatlevel :
    #            INPUT : level number (negative)
    #            returns : list of edges with at least one node at that level (or horizontal)
    #    * horizontaledgesatlevel :
    #            INPUT : level number (negative)
    #            returns : list of horizontal edges
    #    * nextlowerlevel :
    #            INPUT : level number
    #            returns : level number of next lower level
    #    * lowest_level :
    #            returns : level number of lowest level
    #    * is_horizontal :
    #            INPUT : edge (or none for whole graph)
    #            returns : boolean success
    #    * has_loop :
    #            INPUT : vertex
    #            returns : boolean success
    #    * edgesgoingupfromlevel :
    #            INPUT : level
    #            returns : list of edges with e[1] on level
    #    * verticesabove :
    #            INPUT : level
    #            returns : list of vertices with level > l
    #    * edgesabove :
    #            INPUT : level
    #            returns : list of edges with level of each vertex > l
    #    * crosseslevel :
    #            INPUT : edge, level
    #            returns : boolean
    #    * edgesgoingpastlevel :
    #            INPUT : level
    #            returns : list of edges with start level > l and
    #                      end level < l
    #    * canonical covers :
    #            returns : returns a list of all possible canonical covers of self
    #########################################################
    def vertex(self, leg):
        """
        The vertex (as index of genera) where leg is located.

        Args:
            leg (int): leg

        Returns:
            int: index of genera
        """
        return self.legdict[leg]

    def levelofvertex(self, v):
        return self.levels[v]

    def levelofleg(self, leg):
        return self.levelofvertex(self.vertex(leg))

    def orderatleg(self, leg):
        return self.poleorders[leg]

    def ordersonvertex(self, v):
        return [self.orderatleg(leg) for leg in self.legsatvertex(v)]

    def verticesonlevel(self, level):
        return [v for v in range(len(self.genera))
                if self.levelofvertex(v) == level]

    def edgesatvertex(self, v):
        return [e for e in self.edges if self.vertex(e[0]) == v or
                self.vertex(e[1]) == v]

    def legsatvertex(self, v):
        return self.legs[v]

    def is_halfedge(self, leg):
        """
        Check if leg has an edge attached to it.
        """
        return any(e[0] == leg or e[1] == leg for e in self.edges)

    def simplepolesatvertex(self, v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) == -1]

    def freepolesatvertex(self, v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) <= -1 \
                and not self.is_halfedge(l)]

    def genus(self, v=None):
        """
        Return the genus of vertex v.

        If v is None, return genus of the complete KLevelGraph.
        """
        if v is None:
            return self.g()  # from admcycles
        else:
            return self.genera[v]

    def numberoflevels(self):
        return len(set(self.levels))

    def is_bic(self):
        if self._is_bic is None:
            self._is_bic = self.numberoflevels() == 2 and not self.is_horizontal()
        return self._is_bic

    def codim(self):
        """
        Return the codim = No. of levels of self + horizontal edges.
        """
        return (self.numberoflevels() - 1 +
                sum(1 for e in self.edges if self.is_horizontal(e)))

    def edgesatlevel(self, level):
        """
        Return list of edges with at least one node at level.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) == level or
                self.levelofleg(e[1]) == level]

    def horizontaledgesatlevel(self, level):
        return [e for e in self.edgesatlevel(level) if self.is_horizontal(e)]

    def nextlowerlevel(self, l):
        """
        Return the next lower level number or  False if no legal level
        (e.g. lowest level) is given as input.

        Point of discussion: Is it better to tidy up the level numbers
        to be directly ascending or not?

        Pro tidy: * this becomes obsolete ;)
                  * easier to check isomorphisms?
        Con tidy: * we "see" where we came from
                  * easier to undo/glue back in after cutting
        """
        try:
            llindex = self.sortedlevels.index(l) - 1
        except ValueError:
            return False
        if llindex == -1:
            return False
        else:
            return self.sortedlevels[llindex]

    def internal_level_number(self, i):
        """
        Return the internal i-th level, e.g.

        self.levels = [0,-2,-5,-3]

        then

        internal_level_number(0) is 0
        internal_level_number(1) is -2
        internal_level_number(2) is -3
        internal_level_number(3) is -4

        Returns None if the level does not exist.
        """
        reference_levels = list(reversed(sorted(list(set(self.levels)))))
        i = abs(i)
        if i >= len(reference_levels):
            return None
        else:
            return reference_levels[i]

    def level_number(self, l):
        """
        Return the relative level number (positive!) of l, e.g.

        self.levels = [0,-2,-5,-3]

        then

        level_number(0) is 0
        level_number(-2) is 1
        level_number(-3) is 2
        level_number(-5) is 3

        Returns None if the level does not exist.
        """
        reference_levels = list(reversed(sorted(list(set(self.levels)))))
        try:
            return reference_levels.index(l)
        except ValueError:
            return None

    def is_long(self, e):
        """
        Check if edge e is long, i.e. passes through more than one level.
        """
        try:
            return self._is_long[e]
        except KeyError:
            il = abs(self.level_number(self.levelofleg(
                e[0])) - self.level_number(self.levelofleg(e[1]))) > 1
            self._is_long[e] = il
            return il

    def has_long_edge(self):
        if self._has_long_edge is None:
            for e in self.edges:
                if self.is_long(e):
                    self._has_long_edge = True
                    break
            else:
                self._has_long_edge = False
        return self._has_long_edge

    def lowest_level(self):
        return self.sortedlevels[0]

    def is_horizontal(self, e=None):
        """
        Check if edge e is a horizontal edge or if self has a horizontal edge.
        """
        if e is None:
            return any(self.is_horizontal(e) for e in self.edges)
        if e not in self.edges:
            print("Warning: " + repr(e) + " is not an edge of this graph!")
            return False
        return self.levelofleg(e[0]) == self.levelofleg(e[1])

    def has_loop(self, v):
        """
        Check if vertex v has a loop.
        """
        return any(self.vertex(e[0]) == self.vertex(e[1])
                   for e in self.edgesatvertex(v))

    def edgesgoingupfromlevel(self, l):
        """
        Return the edges going up from level l.

        This uses that e[0] is not on a lower level than e[1]!
        """
        return [e for e in self.edges if self.levelofleg(e[1]) == l and
                not self.is_horizontal(e)]

    def verticesabove(self, l):
        """
        Return list of all vertices above level l.

        If l is None, return all vertices.
        """
        if l is None:
            return list(range(len(self.genera)))
        return [v for v in range(len(self.genera))
                if self.levelofvertex(v) > l]

    def edgesabove(self, l):
        """
        Return a list of all edges above level l, i.e. start and end vertex
        have level > l.
        """
        return [e for e in self.edges
                if self.levelofleg(e[0]) > l and self.levelofleg(e[1]) > l]

    def crosseslevel(self, e, l):
        """
        Check if e crosses level l (i.e. starts > l and ends <= l)
        """
        return self.levelofleg(e[0]) > l and self.levelofleg(e[1]) <= l

    def edgesgoingpastlevel(self, l):
        """
        Return list of edges that go from above level l to below level l.
        """
        return [e for e in self.edges
                if self.levelofleg(e[0]) > l > self.levelofleg(e[1])]

    def canonical_covers(self):
        """
        Compute all possible normalised primitive canonical covers of self.
        
        WARNING: This function is only supposed to work if self is connected,
        but for performance reasons we do not check this!

        Yields:
            (LevelGraph, dict): Yields level graphs of all possible (abelian) covers together with a dictionary legs of cover -> legs of self.

        EXAMPLES ::

            sage: from admcycles.diffstrata.quadraticlevelgraph import *
            sage: G = QuadraticLevelGraph.fromPOlist([1,1], [[1],[2,3,4]], [(1,2)], [0,-4,1,3],[0,-1])
            sage: [c.cover for c in G.canonical_covers_primitive()]
            [LevelGraph([1, 1, 2],[[1], [2], [3, 4, 5, 6]],[(1, 3), (2, 4)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 2, 6: 4},[0, 0, -1],True)]

            sage: G = QuadraticLevelGraph.fromPOlist([1,1,0], [[1], [2,3], [4,5,6,7]], [(1,2), (3,4)], [0,-4,4,-4,4,-3,-1], [0,-1,-2])
            sage: [c.cover for c in G.canonical_covers_primitive()]
            [LevelGraph([1, 1, 1, 0],[[1], [2], [3, 4, 5, 6], [7, 8, 9, 10, 11, 12]],[(1, 3), (2, 4), (5, 7), (6, 8)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 2, 6: 2, 7: -2, 8: -2, 9: 2, 10: 2, 11: -2, 12: 0},[0, 0, -1, -2],True),
            LevelGraph([1, 1, 1, 1, 0],[[1], [2], [3, 5], [4, 6], [7, 8, 9, 10, 11, 12]],[(1, 3), (2, 4), (5, 7), (6, 8)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 2, 6: 2, 7: -2, 8: -2, 9: 2, 10: 2, 11: -2, 12: 0},[0, 0, -1, -1, -2],True),
            LevelGraph([1, 1, 1, 1, 0],[[1], [2], [3, 5], [4, 6], [7, 8, 9, 10, 11, 12]],[(1, 4), (2, 3), (5, 7), (6, 8)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 2, 6: 2, 7: -2, 8: -2, 9: 2, 10: 2, 11: -2, 12: 0},[0, 0, -1, -1, -2],True)]
        """
        import admcycles.diffstrata.levelgraph
        # We first build the list of all legs and edges upstears and
        # the store the deck transformation and the legdict.
        ldict = {} # Dictionarie {legs of cover -> legs of self}
        ldict_inv = {} # Dictionary {legs of self -> [legs of cover]}
        deck = {}
        poleorders = {}

        next_l = 1
        for l in flatten(self.legs):
            num_pre = gcd(self.poleorders[l], self.k)
            poleord_pre = (self.k + self.poleorders[l]) / num_pre - 1
            preimages = list(range(next_l, num_pre + next_l))
            for ll in preimages:
                ldict[ll] = l
                poleorders[ll] = poleord_pre
                deck[ll] = ll + 1 if ll + 1 < num_pre + next_l else next_l
            next_l += num_pre
            ldict_inv[l] = preimages

        # determine ONE possible set of edges
        edges = []
        for e in self.edges:
            one_pre = (ldict_inv[e[0]][0], ldict_inv[e[1]][0])
            edges.append(one_pre)
            next_pre = (deck[one_pre[0]], deck[one_pre[1]])
            while next_pre != one_pre:
                edges.append(next_pre)
                next_pre = (deck[next_pre[0]], deck[next_pre[1]])
        
        # determine the maximal number of preimages of each vertex
        max_num_pres = [ZZ(gcd([self.poleorders[l] for l in ls] + [self.k])) for ls in self.legs]

        covers = []

        # iterate over all possible combinations of numbers of pre-images
        for num_pres in cartesian_product_iterator([mnp.divisors() for mnp in max_num_pres]):
            # for each vertex, distribute the legs according to the number of preimages
            legs = []
            levels = []
            for v, np in enumerate(num_pres):
                levels.extend([self.levels[v] for _ in range(np)])
                legs_v = [[] for _ in range(np)]
                for l in self.legs[v]:
                    next_l = ldict_inv[l][0]
                    for i in range(len(ldict_inv[l])):
                        legs_v[i % np].append(next_l)
                        next_l = deck[next_l]
                legs.extend(legs_v)
            # now compute the genera
            genera = []
            for ls in legs:
                sum_poles = sum(poleorders[l] for l in ls)
                g = (sum_poles + 2) / 2
                assert g.is_integer()
                genera.append(ZZ(g))
            
            LG = admcycles.diffstrata.levelgraph.LevelGraph(genera, legs, edges, poleorders, levels, self.k, deck)
            # now we need to iterate over all criss-cross variants
            for cc in LG.list_all_criss_cross_unique():
                if cc.is_connected():
                    covers.append((cc, ldict))

        return covers

    def is_legal(self,quiet=False):
        """
        Check if self has illegal vertices or edges, assuming that self is a primitive quadratic differential.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.
        
        WARNING: This function is only supposed to work if self is connected,
        but for performance reasons we do not check this!

        Return boolean
        """
        # Note that if there aren't any covers, we must return false.
        return any(cov.is_legal() for cov, _ in self.canonical_covers())

    def prongs_list(self):
        return list(self.prongs.items())

    def prong(self, e):
        """
        The prong order is the pole order of the higher-level pole +k
        """
        if self.levelofleg(e[0]) > self.levelofleg(e[1]):
            return self.orderatleg(e[0]) + self.k 
        else:
            return self.orderatleg(e[1]) + self.k

    def automorphisms(self):
        """
        Return a list of all automorphisms of self.
        Each automorphism is given as tuple (vmap, lmap).

        EXAMPLES::

            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: KLG = KLevelGraph([1, 0], [[1, 2], [3, 4, 5, 6]], [(2, 4), (1, 3)], {1: 0, 2: 0, 3: -4, 4: -4, 5: -1, 6: 5}, [0, -1], 2)
            sage: KLG.automorphisms()
            [({1: 1, 0: 0}, {5: 5, 6: 6, 3: 3, 4: 4, 2: 2, 1: 1}),
             ({1: 1, 0: 0}, {5: 5, 6: 6, 3: 4, 4: 3, 2: 1, 1: 2})]
        """
        return self.isomorphisms(self)

    def isomorphisms(self, other, invariant_under=None):
        """
        Return a list of all isomorphisms of self and other
        Each isomorphism is given as tuple (vmap, lmap).

        invariant_under might by a tuple (deck_self, deck_other) of deck
        transformations on the legs of self and other. If given, only
        return isomorphisms preserving those transformations.
        WARNING: We assume without test that the deck transformations
        preserve the levels and the pole orders.

        EXAMPLES::

            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: KLG = KLevelGraph([1, 0], [[1, 2], [3, 4, 5, 6]], [(2, 4), (1, 3)], {1: 0, 2: 0, 3: -4, 4: -4, 5: -1, 6: 5}, [0, -1], 2)
            sage: KLG.automorphisms()
            [({1: 1, 0: 0}, {5: 5, 6: 6, 3: 3, 4: 4, 2: 2, 1: 1}),
             ({1: 1, 0: 0}, {5: 5, 6: 6, 3: 4, 4: 3, 2: 1, 1: 2})]
        """
        def div(G, v):
            """
            Return the ordered (!) type of the vertex, i.e. the divisor of the
            differential on the corresponding connected component.
            """
            return sorted(G.poleorders[l] for l in G.legs[v])

        def mapping_orders(p):
            """
            Given a list p, yield all possible permutations of p that fix the
            first element.
            """
            for pp in itertools.permutations(p[1:]):
                yield [p[0]] + list(pp)

        def complete_lmap(vs, vmap, part_lmap):
            """
            Given a map of the vertices vs of self, returs all possible
            completions of the partial leg map.
            """
            cur_part_maps = [part_lmap]
            for v in vs:
                # We need to map the unmapped legs of v to the unmapped
                # legs of vmap[v], such that the poleorders agree
                # TODO can be imporved by sorting first
                maps_v = []
                one_map = cur_part_maps[0]
                ls_v1 = [l for l in self.legs[v] if l not in one_map]
                ls_v2 = [l for l in other.legs[vmap[v]] if l not in one_map.values()]
                for perm in itertools.permutations(ls_v2):
                    candidate = {l1: l2 for l1, l2 in zip(ls_v1, perm)}
                    if any(self.poleorders[l1] != other.poleorders[l2]
                           for l1, l2 in candidate.items()):
                        continue
                    maps_v.append(candidate)
                _cur_part_maps = cur_part_maps
                cur_part_maps = []
                for m, m_v in cartesian_product_iterator([_cur_part_maps, maps_v]):
                    mm = m.copy()
                    mm.update(m_v)
                    cur_part_maps.append(mm)
                if invariant_under is not None:
                    # Make sure that the current transformation is invariant
                    # unde the deck transformations and add all legs that are
                    # no forced.
                    new_legs = ls_v1
                    while new_legs:
                        l1 = new_legs.pop()
                        l1_deck = invariant_under[0][l1]
                        if l1_deck not in new_legs and l1_deck not in cur_part_maps[0]:
                            new_legs.append(l1_deck)
                        _cur_part_maps = cur_part_maps
                        cur_part_maps = []
                        for m in _cur_part_maps:
                            bad_map = False
                            l2 = m[l1]
                            l2_deck = invariant_under[1][l2]
                            if l1_deck in m:
                                if m[l1_deck] == l2_deck:
                                    cur_part_maps.append(m)
                            else:
                                if l2_deck not in m.values():
                                    m[l1_deck] = l2_deck
                                    cur_part_maps.append(m)
                        if not cur_part_maps:
                            return []
                            
            return cur_part_maps

        def level_isomorphisms(l_self, l_other, part_lmap):
            """
            An iterator yielding all isomorphisms of the given level that
            respect the partial leg map given my part_lmap.
            """
            vs_self = self.verticesonlevel(l_self)
            vs_other = other.verticesonlevel(l_other)
            """
            # We already checked this
            if len(vs_self) != len(vs_other):
                return
            if sorted(div(self, v) for v in vs_self) != sorted(div(other, v) for v in vs_other):
                return
            """
            vmap = {}
            # Some part of vmap is already fixed by part_lmap
            for l1, l2 in part_lmap.items():
                v1 = self.vertex(l1)
                if v1 in vs_self:
                    if v1 in vmap:
                        if vmap[v1] != other.vertex(l2):
                            return
                    vmap[v1] = other.vertex(l2)
            # Make sure the vertices mapped so far have the same types
            for v1, v2 in vmap.items():
                if div(self, v1) != div(other, v2):
                    return
            # For the remaining vertices, we need to map them to a vertice
            # of the same type.
            vs_unmapped_self = [v for v in vs_self if v not in vmap]
            vs_unmapped_other = [v for v in vs_other if v not in vmap.values()]
            vs_unmapped_by_type_self = defaultdict(list)
            vs_unmapped_by_type_other = defaultdict(list)
            for v in vs_unmapped_self:
                vs_unmapped_by_type_self[tuple(div(self, v))].append(v)
            for v in vs_unmapped_other:
                vs_unmapped_by_type_other[tuple(div(other, v))].append(v)
            # We now iterate over all possible completions of vmap
            part_vmaps = [vmap]
            for mu in vs_unmapped_by_type_self:
                part_vmaps_old = part_vmaps
                part_vmaps = []
                vs_self = vs_unmapped_by_type_self[mu]
                vs_other = vs_unmapped_by_type_other[mu]
                for perm_other in permutations(vs_other):
                    for vmap_old in part_vmaps_old:
                        vmap_cur = vmap_old[:]
                        for v_self, v_other in zip(vs_self, perm_other):
                            vmap_cur[v_self] = v_other
                        part_vmaps.append(vmap_cur)
                
            for vmap_cur in part_vmaps:
                for lmap_cur in complete_lmap(vs_self, vmap_cur, part_lmap):
                    yield (vmap_cur, lmap_cur)

        # we do some quick tests first
        if len(self.genera) != len(other.genera):
            return []
        if len(self.edges) != len(other.edges):
            return []
        if sorted(self.list_markings()) != sorted(other.list_markings()):
            return []

        # The level might have a different numbering
        if not self.numberoflevels() == other.numberoflevels():
            return
        self_levels = sorted(set(self.levels))
        other_levels = sorted(set(other.levels))
        level_dict = {a: b for a, b in zip(other_levels, self_levels)}

        # More quick tests
        for l_other, l_self in level_dict.items():
            mus_self = sorted(div(self, v) for v in self.verticesonlevel(l_self))
            mus_other = sorted(div(other, v) for v in other.verticesonlevel(l_other))
            if mus_self != mus_other:
                return []

        vmap = {}
        lmap = {l: l for l in self.list_markings()}
        # Check that lmap preserves the levels
        for l in lmap:
            if self.levels[self.vertex(l)] != level_dict[other.levels[other.vertex(l)]]:
                return []
        # Check that lmap is invariant under deck
        if invariant_under is not None:
            for l in lmap:
                if invariant_under[0][l] != invariant_under[1][l]:
                    return []
        part_maps = [(vmap, lmap)]
        # we travers all levels from bottom to top
        for l_other, l_self in level_dict.items():
            _part_maps = part_maps
            part_maps = []
            es_self = self.edgesgoingupfromlevel(l_self)
            es_other = other.edgesgoingupfromlevel(l_other)
            if len(es_self) != len(es_other):
                return []
            for vmap, lmap in _part_maps:
                for vmap_level, lmap_level in level_isomorphisms(l_self, l_other, lmap):
                    vv = vmap.copy()
                    vv.update(vmap_level)
                    ll = lmap.copy()
                    ll.update(lmap_level)
                    # we add the legs on the higher levels that are now fixed by
                    # the edges
                    good_map = True
                    for e1 in es_self:
                        # by convention, e[1] is on the current level, while
                        # e[0] is on higher level
                        l1_high, l1_cur = e1
                        l2_cur = ll[l1_cur]
                        for e2 in es_other:
                            if e2[1] == l2_cur:
                                l2_high = e2[0]
                                # We need to check that l2_high is actually
                                # on the same level as l1_high
                                if self.levels[self.vertex(l1_high)] != \
                                        level_dict[other.levels[other.vertex(l2_high)]]:
                                    good_map = False
                                    break
                                ll[l1_high] = l2_high
                                break
                        else:
                            raise RuntimeError("No edge found!")
                        if not good_map:
                            break
                    if good_map:
                        part_maps.append((vv, ll))
        # Check that the maps are bijections
        for vmap, lmap in part_maps:
            #assert len(set(vmap.values())) == len(vmap.values()) # map is injective
            assert sorted(vmap.values()) == list(range(len(other.genera))) # map is surjective
            #assert len(set(lmap.values())) == len(lmap.values()) # map is inkective
            assert sorted(lmap.values()) == sorted(flatten(other.legs)) # map is surjective
        return part_maps

    def is_connected(self):
        return len(self.connected_component_containing_vertex(0)) == len(self.genera)

    def connected_component_containing_vertex(self, v):
        adjacency_dict = {v: [] for v in range(len(self.genera))}
        for e in self.edges:
            v1 = self.vertex(e[0])
            v2 = self.vertex(e[1])
            adjacency_dict[v1].append(v2)
            adjacency_dict[v2].append(v1)

        # We determine the connected component of the v
        conn_verts = [v]
        to_process = [v]
        while to_process:
            cur = to_process.pop()
            for w in adjacency_dict[cur]:
                if w not in conn_verts:
                    conn_verts.append(w)
                    to_process.append(w)

        return conn_verts

    #########################################################
    # end interface
    #########################################################

    #########################################################
    # Checks
    #########################################################
    def checkadmissible(self, quiet=False):
        """
        Run all kinds of checks on the level graph. Currently:
         * Check if orders on each komponent add up to k*(2g-2)
         * Check if graph is stable
         * Check if orders at edges sum to -k*2
         * Check if orders respect level crossing
        """
        admissible = True
        if not self.checkorders(quiet):
            if not quiet:
                print("Warning: Illegal orders!")
            admissible = False
        if not self.is_stable(quiet):
            if not quiet:
                print("Warning: Graph not stable!")
            admissible = False
        if not self.checkedgeorders(quiet):
            if not quiet:
                print("Warning: Illegal orders at a node!")
            admissible = False
        return admissible

    def checkorders(self, quiet=False):
        """
        Check if the orders add up to k*(2g-2) on each component.
        """
        for v, g in enumerate(self.genera):
            if sum(self.ordersonvertex(v)) != self.sig.k * (2 * g - 2):
                if not quiet:
                    print("Warning: Component " +
                          repr(v) +
                          " orders add up to " +
                          repr(sum(self.ordersonvertex(v))) +
                          " but component is of genus " +
                          repr(g))
                return False
        return True

    def is_stable(self, quiet=False):
        """
        Check if graph is stable.
        """
        # total graph:
        e = 2 * self.genus() - 2 + len(self.leglist)
        if e < 0:
            if not quiet:
                print("Warning: Total graph not stable! 2g-2+n = " + repr(e))
            return False

        # components:
        for v in range(len(self.genera)):
            if 3 * self.genus(v) - 3 + len(self.legsatvertex(v)) < 0:
                if not quiet:
                    print("Warning: Component " +
                          repr(v) +
                          " is not stable: g = " +
                          repr(self.genus(v)) +
                          " but only " +
                          repr(len(self.legsatvertex(v))) +
                          " leg(s)!")
                return False
        return True

    def checkedgeorders(self, quiet=False):
        """
        Check that the orders at nodes (i.e. edges) sum to -k*2 and that lower
        level has lower order.
        """
        for e in self.edges:
            orders = self.orderatleg(e[0]) + self.orderatleg(e[1])
            if orders != -self.sig.k * 2:
                if not quiet:
                    print(
                        "Warning: Orders at edge " +
                        repr(e) +
                        " add up to " +
                        repr(orders) +
                        " instead of -k*2!")
                return False
            # iff the pole order at e[0] is > the poleorder at e[1], e[0]
            # should be on a higher level than e[1]
            if (sign(self.orderatleg(e[0]) - self.orderatleg(e[1])) !=
                    sign(self.levelofleg(e[0]) - self.levelofleg(e[1]))):
                if not quiet:
                    print("Warning: Orders at edge " + repr(e) +
                          " do not respect level crossing!")
                    print("Poleorders are",
                          (self.orderatleg(e[0]), self.orderatleg(e[1])),
                          "but levels are",
                          (self.levelofleg(e[0]), self.levelofleg(e[1]))
                          )
                return False
        return True

    #################################################################
    # End checks
    #################################################################

    #################################################################
    # Cleanup functions
    # USE ONLY IN __init__!!! KLevelGraphs should be static!!!
    #################################################################
    def _init_more(self):
        """
        This should be used _only_ for initialisation!

        Make sure everything is in order, in particular:
        * sortedlevels is fine
        * leglist is fine
        * legdict is fine
        * maxleg is fine
        * maxlevel is fine
        """
        # TODO make into cached properties
        self.sortedlevels = sorted(self.levels)
        # legs is a nested list:
        self.leglist = flatten(self.legs)
        self.maxleg = max([max(j + [0]) for j in self.legs])
        # maxlevel is named a bit misleading, as it is the LOWEST level
        # (the max of the absolute values...)
        self.maxlevel = max([abs(l) for l in self.levels])

    @property
    def legdict(self):
        return {l: v for v in range(len(self.genera))
                        for l in self.legs[v]}

    #################################################################
    # Isomorphisms
    # DEPRECATED!!!! USE EmbeddedLevelGraphs instead!
    ####
    # This only remains for the BIC generation comparison tests.
    #################################################################
    def _init_invariant(self):
        """
        DEPRECATED!! DO NOT USE!!

        Compute a bunch of invariants (as a quick check for not isommorphic).
        Up to now we have:
        * sorted list of genera (by level)
        * number of edges
        * number of levels
        * names and pole orders of marked points
        * sorted list of pole orders
        """
        self._invariant = (
            len(self.edges),
            self.codim(),
            [(l, self.orderatleg(l))
             for l in sorted(self.list_markings())],
            sorted([self.orderatleg(l) for l in self.leglist]))

    def invariant(self):
        """
        DEPRECATED!!! DO NOT USE!!!
        """
        self._init_invariant()
        return self._invariant

    def _genisom_preserves_levels(self, other, dV):
        """
        Check if a "vertex isomorphism" preserves the (relative) level structure
        """
        return all(self.sortedlevels.index(self.levelofvertex(sv)) ==
                   other.sortedlevels.index(other.levelofvertex(ov))
                   for sv, ov in dV.items())

    def _legisom_preserves_poleorders(self, other, dL):
        """
        Check if a "leg isomorphism" preserves pole orders.
        """
        return all(self.orderatleg(sl) == other.orderatleg(ol)
                   for sl, ol in dL.items())

    def _leveliso(self, other, dV):
        """
        Give a dictionary translating the levels of self to other in accordance
        with the dictionary of vertices dV.
        """
        return {l: other.levelofvertex(dV[self.verticesonlevel(l)[0]])
                for l in self.levels}

    def is_isomorphic(self, other, adddata=False):
        """
        TODO Use self.isomorphisms
        DEPRECATED!!! Instead, use EmbeddedLevelGraph!!!

        Check if self is isomorphic to other.
        Return boolean + list of isomorphisms if adddata=True.

        Note that our isomorphisms are stgraph isomorphisms plus a dictionary
        translating the level structure of self into that of other.

        At the moment we use admcycles.GraphIsom and check which of these
        preserve the KLevelGraph structure (using the above invariants, though!)
        Probably it would be much faster to reimplement this for KLevelGraphs
        as it seems quite redundant as is...
        """
        isoms = GraphIsom(self.stgraph, other.stgraph)
        # check if the stable graph isomorphisms preserve level structure
        # GraphIsoms consist of a tuple (dV,dL), where dV is a dictionary
        # translating the vertices and dL is one for the legs.
        levelisoms = [[dV, dL, self._leveliso(other, dV)] for [dV, dL] in isoms
                      if self._genisom_preserves_levels(other, dV) and
                      self._legisom_preserves_poleorders(other, dL)]
        if adddata:
            return (bool(levelisoms), levelisoms)
        else:
            return (bool(levelisoms))

    def relabel(self, legdict, tidyup=True):
        # TODO this is basically the same as Levelgraph.relabel
        new_legs = []
        for vlegs in self.legs:
            list1 = [legdict[i] for i in vlegs]
            if tidyup:
                list1.sort()
            new_legs.append(list1)
        new_edges = [(legdict[e[0]], legdict[e[1]]) for e in self.edges]
        new_poleorders = {legdict[i]: j for i, j in self.poleorders.items()}
        if tidyup:
            new_edges.sort()
            new_poleorders = {a: b for a, b in sorted(new_poleorders.items())}
        newLG = KLevelGraph(self.genera, new_legs, new_edges,
                           new_poleorders, self.levels, self.k, self.quiet)
        return newLG
    
    #################################################################
    # Plotting
    #################################################################
    def plot_obj(self):
        """
        Return a sage graphics object generated from a sage graph.

        TODO: Some things that are still ugly:
        * No legs!!
        * currently the vertices have labels (index,genus)
        * loops are vertical not horizontal
        """
        # Create the underlying graph with edge label prong order.
        G = Graph([self.genera,
                   [(self.vertex(e[0]), self.vertex(e[1]), self.prong(e))
                    for e in self.edges]],
                  format='vertices_and_edges', loops=True, multiedges=True)
        # unfortunately, sage insists of displaying the vertex name (index)
        # and not only the label (genus), so we display both...
        G.relabel(list(enumerate(self.genera)))
        h = {l: [(v, self.genus(v)) for v in self.verticesonlevel(l)]
             for l in self.levels}
        # at the moment we just display a list of legs and orders at the bottom
        legtext = "Marked points: "
        for l in sorted(set(self.levels)):
            points_at_level = [leg for leg in self.list_markings()
                               if self.levelofleg(leg) == l]
            if not points_at_level:
                continue
            legtext += "\nAt level %s: " % l
            for leg in points_at_level:
                legtext += "\n" + self._pointtype(leg)
                legtext += " of order " + repr(self.orderatleg(leg))
        print(legtext)
        return G.plot(edge_labels=True, vertex_size=1000,
                      heights=h, layout='ranked') + text(legtext, (0, -0.1),
                                                         vertical_alignment='top', axis_coords=True, axes=False)

    def _unicode_art_(self):
        """
        Return unicode art for ``self``.

        """
        from sage.typeset.unicode_art import UnicodeArt
        N = len(self.genera)
        all_half_edges = flatten(self.edges)
        half_edges = {i: [j for j in legs_i if j in all_half_edges]
                      for i, legs_i in zip(range(N), self.legs)}
        open_edges = {i: [j for j in legs_i if j not in all_half_edges]
                      for i, legs_i in zip(range(N), self.legs)}
        left_box = [u' ', u'╭', u'│', u'╰', u' ']
        right_box = [u'  ', u'╮ ', u'│ ', u'╯ ', u'  ']
        positions = {}
        boxes = UnicodeArt()
        total_width = 0
        for vertex in range(N):
            t = list(left_box)
            for v in half_edges[vertex]:
                w = str(self.poleorders[v])
                positions[v] = total_width + len(t[0])
                t[0] += w
                t[1] += u'┴' + u'─' * (len(w) - 1)
            for v in open_edges[vertex]:
                w = str(self.poleorders[v])
                t[4] += w
                t[3] += u'┬' + u'─' * (len(w) - 1)
            t[2] += str(self.genera[vertex]) + " (" + str(self.levelofvertex(vertex)) + ")"
            length = max(len(line) for line in t)
            for i in [0, 2, 4]:
                t[i] += u' ' * (length - len(t[i]))
            for i in [1, 3]:
                t[i] += u'─' * (length - len(t[i]))
            for i in range(5):
                t[i] += right_box[i]
            total_width += length + 2
            boxes += UnicodeArt(t)
        num_edges = len(self.edges)
        matchings = [[u' '] * (1 + max(positions.values()))
                     for _ in range(num_edges)]
        for i, (a, b) in enumerate(self.edges):
            xa = positions[a]
            xb = positions[b]
            if xa > xb:
                xa, xb = xb, xa
            for j in range(xa + 1, xb):
                matchings[i][j] = u'─'
            matchings[i][xa] = u'╭'
            matchings[i][xb] = u'╮'
            for j in range(i + 1, num_edges):
                matchings[j][xa] = u'│'
                matchings[j][xb] = u'│'
        matchings = [u''.join(line) for line in matchings]
        return UnicodeArt(matchings + list(boxes))
