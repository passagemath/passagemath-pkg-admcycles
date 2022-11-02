from copy import deepcopy
from collections import defaultdict
import itertools

# pylint does not know sage
from sage.combinat.set_partition import SetPartitions  # pylint: disable=import-error
from sage.functions.generalized import sign  # pylint: disable=import-error
from sage.graphs.graph import Graph  # pylint: disable=import-error
from sage.misc.cachefunc import cached_method  # pylint: disable=import-error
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
        # the prong orders are stored in a dictionary edge : prong order
        self.prongs = self._gen_prongs()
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
    @cached_method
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

    @cached_method
    def list_markings(self, v=None):
        r"""
        Return the list of markings (non-edge legs) of self at vertex v.
        """
        if v is None:
            return tuple([j for v in range(len(self.genera))
                          for j in self.list_markings(v)])
        s = set(self.legs[v])
        for e in self.edges:
            s -= set(e)
        return tuple(s)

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
    @cached_method
    def vertex(self, leg):
        """
        The vertex (as index of genera) where leg is located.

        Args:
            leg (int): leg

        Returns:
            int: index of genera
        """
        return self.legdict[leg]

    @cached_method
    def vertex_list(self):
        return list(range(len(self.genera)))

    @cached_method
    def edges_list(self):
        return self.edges

    @cached_method
    def levelofvertex(self, v):
        return self.levels[v]

    @cached_method
    def levelofleg(self, leg):
        return self.levelofvertex(self.vertex(leg))

    @cached_method
    def orderatleg(self, leg):
        return self.poleorders[leg]

    @cached_method
    def ordersonvertex(self, v):
        return [self.orderatleg(leg) for leg in self.legsatvertex(v)]

    @cached_method
    def verticesonlevel(self, level):
        return [v for v in range(len(self.genera))
                if self.levelofvertex(v) == level]

    @cached_method
    def edgesatvertex(self, v):
        return [e for e in self.edges if self.vertex(e[0]) == v or
                self.vertex(e[1]) == v]

    @cached_method
    def legsatvertex(self, v):
        return self.legs[v]

    @cached_method
    def is_halfedge(self, leg):
        """
        Check if leg has an edge attached to it.
        """
        return any(e[0] == leg or e[1] == leg for e in self.edges)

    @cached_method
    def simplepolesatvertex(self, v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) == -1]

    @cached_method
    def freepolesatvertex(self, v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) <= -1 \
                and not self.is_halfedge(l)]

    @cached_method
    def genus(self, v=None):
        """
        Return the genus of vertex v.

        If v is None, return genus of the complete KLevelGraph.
        """
        if v is None:
            return self.g()  # from admcycles
        else:
            return self.genera[v]

    @cached_method
    def numberoflevels(self):
        return len(set(self.levels))

    def is_bic(self):
        if self._is_bic is None:
            self._is_bic = self.numberoflevels() == 2 and not self.is_horizontal()
        return self._is_bic

    @cached_method
    def codim(self):
        """
        Return the codim = No. of levels of self + horizontal edges.
        """
        return (self.numberoflevels() - 1 +
                sum(1 for e in self.edges if self.is_horizontal(e)))

    @cached_method
    def edgesatlevel(self, level):
        """
        Return list of edges with at least one node at level.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) == level or
                self.levelofleg(e[1]) == level]

    @cached_method
    def horizontaledgesatlevel(self, level):
        return [e for e in self.edgesatlevel(level) if self.is_horizontal(e)]

    @cached_method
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

    @cached_method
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

    @cached_method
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

    @cached_method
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

    @cached_method
    def has_long_edge(self):
        if self._has_long_edge is None:
            for e in self.edges:
                if self.is_long(e):
                    self._has_long_edge = True
                    break
            else:
                self._has_long_edge = False
        return self._has_long_edge

    @cached_method
    def lowest_level(self):
        return self.sortedlevels[0]

    @cached_method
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

    @cached_method
    def has_loop(self, v):
        """
        Check if vertex v has a loop.
        """
        return any(self.vertex(e[0]) == self.vertex(e[1])
                   for e in self.edgesatvertex(v))

    @cached_method
    def edgesgoingupfromlevel(self, l):
        """
        Return the edges going up from level l.

        This uses that e[0] is not on a lower level than e[1]!
        """
        return [e for e in self.edges if self.levelofleg(e[1]) == l and
                not self.is_horizontal(e)]

    @cached_method
    def verticesabove(self, l):
        """
        Return list of all vertices above level l.

        If l is None, return all vertices.
        """
        if l is None:
            return list(range(len(self.genera)))
        return [v for v in range(len(self.genera))
                if self.levelofvertex(v) > l]

    @cached_method
    def edgesabove(self, l):
        """
        Return a list of all edges above level l, i.e. start and end vertex
        have level > l.
        """
        return [e for e in self.edges
                if self.levelofleg(e[0]) > l and self.levelofleg(e[1]) > l]

    @cached_method
    def crosseslevel(self, e, l):
        """
        Check if e crosses level l (i.e. starts > l and ends <= l)
        """
        return self.levelofleg(e[0]) > l and self.levelofleg(e[1]) <= l

    @cached_method
    def edgesgoingpastlevel(self, l):
        """
        Return list of edges that go from above level l to below level l.
        """
        return [e for e in self.edges
                if self.levelofleg(e[0]) > l > self.levelofleg(e[1])]

    @cached_method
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
        from admcycles.admcycles import list_Hcovers, HurData
        from admcycles.stable_graph import GraphIsom
        from sage.groups.perm_gps.permgroup_named import CyclicPermutationGroup
        G = CyclicPermutationGroup(self.k)
        a = G.gen()
        # We build a dict {a^n: n}
        powers = {a**n: n for n in range(self.k)}
        # Make sure the legs are 1, ..., n
        legs = sorted(l for l in flatten(self.legs) if not self.is_halfedge(l))
        n = len(legs)
        assert legs == list(range(1, n + 1))

        H = HurData(G, [a**self.poleorders[l] for l in range(1, n+1)])
        covers = []
        for cov in list_Hcovers(self.stgraph, H):
            # We need to check that the orders at the edges are the correct ones.
            lmap_quot = {}
            vmap_quot = {}
            quot = cov.quotient_graph(dicv=vmap_quot, dicl=lmap_quot, relabel=True)
            # A priori quot is only isomorphic to self.
            for vmap, lmap in GraphIsom(quot, self.stgraph):
                lmap_self = {l1: lmap[l2] for l1, l2 in lmap_quot.items()}
                # TODO We do not need to check all the edges, one of each
                # orbit suffices
                good_cover = True
                for l1 in flatten(cov.gamma.edges()):
                    l2 = lmap_self[l1]
                    b = cov.character[l1][0]
                    o = powers[b]
                    if (self.poleorders[l2] - o) % self.k != 0:
                        good_cover = False
                        break
                if not good_cover:
                    continue
                # We need to build a level graph from the stgraph cov.gamma
                deck = {}
                for l in flatten(cov.gamma.legs()):
                    deck[l] = cov.legact[(a, l)]
                vtau = {}
                for v in range(len(cov.gamma.genera())):
                    vtau[v] = cov.vertact[(a, v)]
                vmap_self = {v1: vmap[v2] for v1, v2 in vmap_quot.items()}
                levels = [self.levels[vmap_self[v]] for v in range(len(cov.gamma.genera()))]
                poleorders = {l1: (self.k + self.poleorders[l2]) / gcd(self.k, self.poleorders[l2]) - 1
                              for l1, l2 in lmap_self.items()}
                # We need to sort both entries of each edge such that ??
                edges = []
                l_lev = {}
                for i, ls in enumerate(cov.gamma.legs()):
                    for l in ls:
                        l_lev[l] = levels[i]
                for l1, l2 in cov.gamma.edges():
                    if l_lev[l1] > l_lev[l2]:
                        edges.append((l1, l2))
                    elif l_lev[l1] < l_lev[l2]:
                        edges.append((l2, l1))
                    else:
                        raise RuntimeError("We don't allow horizontal edges")
                from admcycles.diffstrata.levelgraph import LevelGraph
                from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover
                LG = LevelGraph(cov.gamma.genera(), cov.gamma.legs(), edges, poleorders, levels, cover_of_k=self.k, deck=deck, quiet=self.quiet)
                covers.append(KLevelGraphCover(LG, self, lmap_self, vmap_self, deck, vtau))
                break
                # TODO We can break here?
        return covers

    @cached_method
    def canonical_covers_old(self):
        """
        Compute all possible normalised primitive canonical covers of self.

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
        covers = []

        # We only import LevelGraph here locally to avoid import loops
        from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover
        from admcycles.diffstrata.levelgraph import LevelGraph

        if self.sig.k == 1:
            dicl = {l : l for l in self.leglist}
            dicv = {n : n for n in range(len(self.genera))}
            ltau = dicl
            vtau = dicv
            return [KLevelGraphCover(LevelGraph.fromKLevelGraph(self), self, dicl, dicv, ltau, vtau)]
            return
        if self.sig.k != 2:
            raise NotImplementedError()

        vertsplit = [] # list of list of tuples of vertices, indicating if a vertex may have one or two preimages (or both)
        for v in range(len(self.genera)):
            num_odd_markings = sum(1 for l in self.legs[v] if self.poleorders[l] % 2 != 0)
            if num_odd_markings == 0:
                if self.genera[v] == 0 \
                        or (self.genera[v] == 1
                                and all(self.poleorders[l] == 0
                                    for l in self.legs[v])) \
                        or 2*self.genera[v] % 2 != 0:
                    # Vertices of genus 0 must split because otherwise the oders
                    # of the cover would sum up to -4.
                    # For the other two conditions, note that
                    # there aren't fixpoint free involutions on tori and
                    # that for involutions on curves with even genus the number
                    # of fixed points is always congruent 2 (mod 4) by
                    # Riemann Hurwitz, so in this cases we must have
                    # two preimages.
                    # (If the vertex wouldn't split, the genera of the cover and
                    # the vertex would be related by
                    # 4g(vertex)-4 = 2g(cover)-2.)
                    vertsplit.append([(v,v)])
                else:
                    # v may have one or two preimages
                    vertsplit.append([(v,), (v,v)])
            else:
                # v has fixed pointd and thus may have only one preimage
                vertsplit.append([(v,)])

        for split in itertools.product(*vertsplit):
            newverts = [] # newverts[i] will be a 2-tuple of the preimages of the vertex at index i (in self.genera). If a vertex has only one preimage, say j, the 2-tuple will be (j,j).
            newlegs = []
            newlevels = []
            dicv = {}
            vtau = {}
            i = 0 #Index of next new vertex
            for j, v in enumerate(split):
                if len(v) == 1:
                    # v has only one preimage
                    newverts.append((i,i))
                    newlegs.append([])
                    newlevels.append(self.levels[v[0]])
                    dicv[i] = j
                    vtau[i] = i
                    i += 1
                else:
                    # v has two preimages
                    newverts.append((i,i+1))
                    newlegs += [[],[]]
                    newlevels += [self.levels[v[0]], self.levels[v[0]]]
                    dicv[i] = j
                    dicv[i+1] = j
                    vtau[i] = i+1
                    vtau[i+1] = i
                    i += 2

            legs_in_edges = [] # Collect all legs that are part of an edge
            i = 1 # Label of the next new leg
            newedges = [] # This will be a list of tuples of tuples: For every edge, we add a tuple t1. Each entry t2 of t1 consist of one or two edges and corresponds to one possibility to choose the preimages of the edge in question.
            newpoleorders = {}
            dicl = {}
            ltau = {}
            for e in self.edges:
                legs_in_edges += [e[0], e[1]]
                v0 = self.vertex(e[0])
                v1 = self.vertex(e[1])
                if self.poleorders[e[0]] % 2 == 0: # Edge is not a fixpoint
                    if newverts[v0][0] != newverts[v0][1] and newverts[v1][0] != newverts[v1][1]:
                        # Non of the two vertices joint by e is fixed.
                        # In this case there are two possible new edges,
                        # the "straight" ones and the criss-cross ones.
                        newedges.append((
                                ((i, i+2), (i+1, i+3)), # "straight" edges
                                ((i, i+3), (i+1, i+2)))) # criss-cross edges
                    else:
                        newedges.append((((i, i+2), (i+1, i+3)),))
                    newlegs[newverts[v0][0]].append(i)
                    newlegs[newverts[v0][1]].append(i+1)
                    newlegs[newverts[v1][0]].append(i+2)
                    newlegs[newverts[v1][1]].append(i+3)
                    newpoleorders[i] = self.poleorders[e[0]] / 2
                    newpoleorders[i+1] = self.poleorders[e[0]] / 2
                    newpoleorders[i+2] = self.poleorders[e[1]] / 2
                    newpoleorders[i+3] = self.poleorders[e[1]] / 2
                    dicl[i] = e[0]
                    dicl[i+1] = e[0]
                    dicl[i+2] = e[1]
                    dicl[i+3] = e[1]
                    ltau[i] = i+1
                    ltau[i+1] = i
                    ltau[i+2] = i+3
                    ltau[i+3] = i+2
                    i += 4
                else: # Edge is a fixpoint
                    newedges.append((((i, i+1),),))
                    newlegs[newverts[v0][0]].append(i)
                    newlegs[newverts[v1][0]].append(i+1)
                    newpoleorders[i] = self.poleorders[e[0]] + 1
                    newpoleorders[i+1] = self.poleorders[e[1]] + 1
                    dicl[i] = e[0]
                    dicl[i+1] = e[1]
                    ltau[i] = i
                    ltau[i+1] = i+1
                    i += 2
            for l in [l for ls in self.legs for l in ls]:
                if l in legs_in_edges:
                    continue
                v = self.vertex(l)
                if self.poleorders[l] % 2 == 0: # Leg is not a fixpoint
                    newlegs[newverts[v][0]].append(i)
                    newlegs[newverts[v][1]].append(i+1)
                    newpoleorders[i] = self.poleorders[l] / 2
                    newpoleorders[i+1] = self.poleorders[l] / 2
                    dicl[i] = l
                    dicl[i+1] = l
                    ltau[i] = i+1
                    ltau[i+1] = i
                    i += 2
                else: # Leg is a fixpoint
                    newlegs[newverts[v][0]].append(i)
                    newpoleorders[i] = self.poleorders[l] + 1
                    dicl[i] = l
                    ltau[i] = i
                    i += 1

            # For some reason, the poleorders sometimes end up to be rationals,
            # but we want integers.
            newpoleorders = {l: int(p) for l, p in newpoleorders.items()}
            newgenera = []
            for legs in newlegs:
                newgenera.append(int(sum([newpoleorders[l] for l in legs]) / 2 + 1))

            for edges in itertools.product(*newedges):
                _newedges = [edge for e in edges for edge in e]
                LG = LevelGraph(newgenera, newlegs, _newedges, newpoleorders, newlevels, self.sig.k, ltau)
                # We need to check that the graph is still "connected".
                # Note however, that for generalised strata the graph may
                # be disconnected, but the preimage of each connected
                # component must be connected again.
                # TODO: This check is very inefficient at the moment.
                # Maybe we should should assume that self is connected
                # in the beginning? Then we would only need to check for
                # "global" connectednes here.
                connected = True
                for (v1, v2) in newverts:
                    if v1 == v2:
                        continue
                    if not LG.UG_vertex(v1) in LG.underlying_graph.connected_component_containing_vertex(LG.UG_vertex(v2), sort=False):
                        connected = False
                        break
                if connected:
                    covers.append(KLevelGraphCover(LG, self, dicl, dicv, ltau, vtau))

        return covers

    @cached_method
    def is_legal(self,quiet=False,excluded_poles=None):
        """
        Check if self has illegal vertices or edges, assuming that self is a primitive quadratic differential.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.
        
        WARNING: This function is only supposed to work if self is connected,
        but for performance reasons we do not check this!

        Return boolean
        """
        # Note that if there aren't any covers, we must return false.
        assert excluded_poles is None
        return any(cov.cover.is_legal() for cov in self.canonical_covers())

    @cached_method
    def prongs_list(self):
        return list(self.prongs.items())

    @cached_method
    def prong(self, e):
        """
        The prong order is the pole order of the higher-level pole +k
        """
        if self.levelofleg(e[0]) > self.levelofleg(e[1]):
            return self.orderatleg(e[0]) + self.k 
        else:
            return self.orderatleg(e[1]) + self.k

    @cached_method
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

    def isomorphisms(self, other):
        """
        Return a list of all isomorphisms of self and other
        Each isomorphism is given as tuple (vmap, lmap).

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
            # Collect the unmapped legs of each vertex
            unmapped_legs_self = {}
            unmapped_legs_other = {}
            for v in vs:
                unmapped_legs_self[v] = [l for l in self.legs[v] if l not in part_lmap]
                unmapped_legs_other[vmap[v]] = [l for l in other.legs[vmap[v]] if l not in part_lmap.values()]
            cur_part_maps = [part_lmap]
            for v in vs:
                _cur_part_maps = cur_part_maps
                cur_part_maps = []
                for m in _cur_part_maps:
                    # We need to map the unmapped legs of v to the unmapped
                    # legs of vmap[v], such that the poleorders agree
                    # TODO can be imporved by sorting first
                    ls_v1 = unmapped_legs_self[v]
                    ls_v2 = unmapped_legs_other[vmap[v]]
                    for perm in itertools.permutations(ls_v2):
                        if all(self.poleorders[l1] == other.poleorders[l2]
                               for l1, l2 in zip(ls_v1, perm)):
                            mm = m.copy()
                            for l1, l2 in zip(ls_v1, perm):
                                mm[l1] = l2
                            cur_part_maps.append(mm)
            return cur_part_maps

        def level_isomorphisms(level, part_lmap):
            """
            An iterator yielding all isomorphisms of the given level that
            respect the partial leg map given my part_lmap.
            """
            vs_self = self.verticesonlevel(level)
            vs_other = other.verticesonlevel(level)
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
        if sorted(l for l in flatten(self.legs) if not self.is_halfedge(l)) != \
                sorted(l for l in flatten(other.legs) if not other.is_halfedge(l)):
            return []
        for level in sorted(set(self.levels)):
            mus_self = sorted(div(self, v) for v in self.verticesonlevel(level))
            mus_other = sorted(div(other, v) for v in other.verticesonlevel(level))
            if mus_self != mus_other:
                return []

        vmap = {}
        lmap = {l: l for l in flatten(self.legs) if not self.is_halfedge(l)}
        # Check that lmap preserves the levels
        for l in lmap:
            if self.levels[self.vertex(l)] != other.levels[other.vertex(l)]:
                return []
        part_maps = [(vmap, lmap)]
        # we travers all levels from bottom to top
        for level in sorted(set(self.levels)):
            _part_maps = part_maps
            part_maps = []
            es_self = self.edgesgoingupfromlevel(level)
            es_other = other.edgesgoingupfromlevel(level)
            if len(es_self) != len(es_other):
                return []
            for vmap, lmap in _part_maps:
                for vmap_level, lmap_level in level_isomorphisms(level, lmap):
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
                                        other.levels[other.vertex(l2_high)]:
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

    @cached_method
    def is_connected(self):
        adjacency_dict = {v: [] for v in range(len(self.genera))}
        for e in self.edges:
            v1 = self.vertex(e[0])
            v2 = self.vertex(e[1])
            adjacency_dict[v1].append(v2)
            adjacency_dict[v2].append(v1)

        # We determine the connected component of the first vertex
        conn_verts = [0]
        to_process = [0]
        while to_process:
            cur = to_process.pop()
            for v in adjacency_dict[cur]:
                if v not in conn_verts:
                    conn_verts.append(v)
                    to_process.append(v)

        return len(conn_verts) == len(self.genera)

    #########################################################
    # end interface
    #########################################################

    #################################################################
    # Cleanup functions
    # USE ONLY IN __init__!!! KLevelGraphs should be static!!!
    #################################################################
    def _gen_prongs(self):
        """
        Generate the dictionary edge : prong order.
        The prong order is the pole order of the higher-level pole +1
        """
        return {e: self.prong(e) for e in self.edges}

    #########################################################
    # Checks
    #########################################################
    @cached_method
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

    @cached_method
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

    @cached_method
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

    @cached_method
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
        * underlying graph is fine
        """
        self.sortedlevels = sorted(self.levels)
        # legs is a nested list:
        self.leglist = flatten(self.legs)
        # legs as dictionary
        self.legdict = {l: v for v in range(len(self.genera))
                        for l in self.legs[v]}
        self.maxleg = max([max(j + [0]) for j in self.legs])
        # maxlevel is named a bit misleading, as it is the LOWEST level
        # (the max of the absolute values...)
        self.maxlevel = max([abs(l) for l in self.levels])
        # construct the "underlying graph" (as a sage graph)
        # the edges are labeled by their "real" name,
        # the vertices are of the form (i,g_i,'LG')
        # NOTE: In the case of an EmbeddedLevelGraph, vertices "at infinity" might
        # be added to this!
        self.underlying_graph = Graph([[self.UG_vertex(i) for i in range(len(self.genera))],
                                       [(self.UG_vertex(self.vertex(e[0])), self.UG_vertex(self.vertex(e[1])), e)
                                        for e in self.edges]],
                                      format='vertices_and_edges', loops=True, multiedges=True)
        # NOTE: As for the vertices "at infinity", the non-free poles might
        # be added in case of an EmbeddedLevelGraph!
        self.nonfree_poles = []

    def UG_vertex(self, v):
        """
        Vertex of the underlying graph corresponding to v.

        Args:
            v (int): vertex number (index of self.genera)

        Returns:
            tuple: tuple encoding the vertex of the Underlying Graph.
        """
        return (v, self.genera[v], 'LG')

    #################################################################
    # Extract a subgraph
    #################################################################

    def UG_vertices_above_level(self, l):
        """
        The vertices above (internal) level l (including possible vertices at infinity).

        Used for checking residue conditions.

        Args:
            l (int): internal level number

        Returns:
            list: list of vertices of self.underlying_graph
        """
        # note that verticesabove checks for >l
        vertices_above = [self.UG_vertex(i) for i in self.verticesabove(l)]
        vertices_above += [v for v in self.underlying_graph.vertices(sort=True)
                           if v[2] == 'res']
        return vertices_above

    def UG_above_level(self, l):
        """
        Subgraph of Underlying Graph (including vertices at infinity) (strictly) above
        (relative!) level l.

        Args:
            l (int): relative level number

        Returns:
            SAGE Graph: subgraph of self.underlying_graph with all vertices strictly
                above level l.
        """
        internal_l = self.internal_level_number(l)
        vertices = self.UG_vertices_above_level(internal_l)
        abovegraph = self.underlying_graph.subgraph(vertices)
        return abovegraph

    def UG_without_infinity(self):
        """
        Subgraph of Underlying Graph without the vertices at infinity.

        Returns:
            SAGE graph
        """
        vertices = [self.UG_vertex(i) for i, _ in enumerate(self.genera)]
        return self.underlying_graph.subgraph(vertices)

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
