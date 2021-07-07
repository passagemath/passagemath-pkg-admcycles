from __future__ import print_function

from copy import deepcopy
from collections import defaultdict
import itertools

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.modules.free_module import FreeModule # pylint: disable=import-error
from sage.rings.integer_ring import ZZ # pylint: disable=import-error
from sage.arith.functions import lcm # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error
from sage.functions.generalized import sign # pylint: disable=import-error
from sage.misc.cachefunc import cached_method # pylint: disable=import-error
from sage.graphs.graph import Graph # pylint: disable=import-error

from admcycles.diffstrata.sig import Signature
from admcycles.diffstrata.klevelgraph import KLevelGraph

def smooth_QLG(sig):
    """
    The smooth (i.e. one vertex) QuadraticLevelGraph in the stratum (sig).
    
    Args:
        sig (QuadraticSignature): signature of the stratum.
    
    Returns:
        QuadraticLevelGraph: The smooth graph in the stratum.
    """
    if sig.k != 2:
        raise ValueError("The signature is not for a quadratic differential")
    return QuadraticLevelGraph.fromPOlist([sig.g],[list(range(1,sig.n+1))],[],sig.sig,[0])

class QuadraticLevelGraph(KLevelGraph):
    r"""
    Create a (stable) level graph for a quadratic differential.

    NOTE: This is a low-level class and should NEVER be invoced directly!
    Preferably, EmbeddedLevelGraphs should be used and these should be
    generated automatically by Stratum (or GeneralisedStratum).

    NOTE: We don't inherit from stgraph/StableGraph anymore, as QuadraticLevelGraphs
    should be static objects!

    Extends admcycles stgraph to represent a level graph as a stgraph,
    i.e. a list of genera, a list of legs and a list of edges, plus a list of
    poleorders for each leg and a list of levels for each vertex.

    Note that the class will warn if the data is not admissible, i.e. if the
    graph is not stable or the pole orders at separating nodes across levels do
    not add up to -4 or -2 on the same level (unless this is suppressed with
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
    quiet : optional boolean (default = False)
        Suppresses most error messages.

    ALTERNATIVELY, the pole orders can be supplied as a list by calling
    QuadraticLevelGraph.fromPOlist:
    poleorders : list
        List of order of the zero (+) or pole (-) at each leg. The ith element
        of the list corresponds to the order at the leg with the marking i+1
        (because lists start at 0 and the legs are positive integers).

    EXAMPLES ::

        Creating a level graph with three components on different levels of genus 1,
        3 and 0. The bottom level has a horizontal node.

        sage: from admcycles.diffstrata.quadraticlevelgraph import QuadraticLevelGraph
        sage: G = QuadraticLevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[4,-4,0,12,-4,0,-2,-2,0],[-2,-1,0]); G  #  doctest: +SKIP
        QuadraticLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 4, 2: -4, 3: 0, 4: 12, 5: -4, 6: 0, 7: -2, 8: -2, 9: 0},[-2, -1, 0],True)

        or alternatively:

        sage: QuadraticLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 4, 2: -4, 3: 0, 4: 12, 5: -4, 6: 0, 7: -2, 8: -2, 9: 0},[-2, -1, 0],quiet=True)
        QuadraticLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 4, 2: -4, 3: 0, 4: 12, 5: -4, 6: 0, 7: -2, 8: -2, 9: 0},[-2, -1, 0],True)

        We get a warning if the graph has non-stable components: (not any more ;-))

        sage: G = QuadraticLevelGraph.fromPOlist([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[4,-4,0,12,-2,0,-2,-2,0,-4],[-3,-2,0,-1]); G  # doctest: +SKIP
        Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
        Warning: Graph not stable!
        QuadraticLevelGraph([1, 3, 0, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]],[(3, 2), (6, 5), (7, 8), (9, 10)],{1: 4, 4: -4, 3: 0, 4: 12, 5: -4, 6: 0, 7: -2, 8: -2, 9: 0, 10: -4},[-3, -2, 0, -1],True)
    """
    def __init__(self,genera,legs,edges,poleorders,levels,quiet=False):
        super(QuadraticLevelGraph, self).__init__(genera,legs,edges,poleorders,levels,2,quiet)

    @classmethod
    def fromPOlist(cls,genera,legs,edges,poleordersaslist,levels,quiet=False):
        """
        This gives a QuadraticLevelGraph where the poleorders are given as a list, not
        directly as a dictionary.
        """
        # translate poleorder list to dictionary:
        sortedlegs = sorted(flatten(legs))
        if len(sortedlegs) != len(poleordersaslist):
             raise ValueError("Numbers of legs and pole orders do not agree!"+
                            " Legs: " + repr(len(sortedlegs)) +
                            " Pole orders: " + repr(len(poleordersaslist)))
        poleorderdict = { sortedlegs[i] : poleordersaslist[i] for i in range(len(sortedlegs)) }
        return cls(genera,legs,edges,poleorderdict,levels,quiet)

    @classmethod
    def fromKLevelGraph(cls,kLG):
        assert kLG.sig.k == 2
        return cls(kLG.genera,kLG.legs,kLG.edges,kLG.poleorders,kLG.levels,quiet=True)

    def __repr__(self):
        return "QuadraticLevelGraph("+self.input_as_string()+")"
    def __hash__(self):
        return hash(repr(self))
    def __str__(self):
        return ("QuadraticLevelGraph " + repr(self.genera)+ ' ' + repr(self.legs) + ' '
                + repr(self.edges) + ' ' + repr(self.poleorders) + ' '
                + repr(self.levels))
    def input_as_string(self):
        """
        return a string that can be given as argument to __init__ to give self
        """
        return (repr(self.genera)+ ',' + repr(self.legs) + ','
                + repr(self.edges) + ',' + repr(self.poleorders) + ','
                + repr(self.levels) + ',True')

    ##########################################################
    #### Interface:
    ####   --- provide a series of methods that translate various data
    ####   (maybe this can be optimised by smart caching later, so only
    ####    these should be used...)
    #### up to now, we have:
    ####    * is_meromorphic :
    ####            returns : boolean (check for pole among marked points)
    #########################################################
    @cached_method
    def is_meromorphic(self):
        """
        Returns True iff at least one of the MARKED POINTS is a pole of order < -1.
        """
        return any(self.orderatleg(l) < -1 for l in self.list_markings())
    #########################################################
    #### end interface
    #########################################################

    #################################################################
    #### Extract a subgraph
    #################################################################

    def extract(self,vertices,edges):
        """
        Extract the subgraph of self (as a QuadraticLevelGraph) consisting of vertices
        (as list of indices) and edges (as list of edges).

        Returns the levelgraph consisting of vertices, edges and all legs on
        vertices (of self) with their original poleorders and the original
        level structure.
        """
        return self.fromKLevelGraph(super(QuadraticLevelGraph, self).extract(vertices, edges))

    def levelGraph_from_subgraph(self,G):
        """
        Returns the QuadraticLevelGraph associated to a subgraph of underlying_graph
        (with the level structure induced by self)
        """
        return self.fromKLevelGraph(super(QuadraticLevelGraph, self).levelGraph_from_subgraph(G))

    #################################################################
    #### Check Residue condition
    #################################################################

    @cached_method
    def is_legal_primitive(self,quiet=False,excluded_poles=None):
        """
        Check if self has illegal vertices or edges, assuming that self is a primitive quadratic differential.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        Return boolean
        """
        # Note that if there aren't any covers, we must return false.
        return any(cov.is_legal() for cov in self.canonical_covers_primitive())

    @cached_method
    def is_legal_global_square(self,quiet=False,excluded_poles=None):
        """
        Check if self has illegal vertices or edges, assuming that self is a global square of a abelian differential.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        Return boolean
        """
        # Note that if there aren't any covers, we must return false.
        return self.canonical_cover_global_square().is_legal()

    #################################################################
    #### Squishing ---- i.e. contracting horizontal edges / levels
    #################################################################

    def squish_horizontal(self,e):
        """
        Squish the horizontal edge e and return the new graph.

        EXAMPLES ::

            sage: from admcycles.diffstrata.quadraticlevelgraph import *
            sage: G = QuadraticLevelGraph.fromPOlist([1,1], [[1,2],[3,4]], [(2,3)], [2,-2,-2,2],[0,0])
            sage: G.squish_horizontal((2,3))
            QuadraticLevelGraph([2],[[1, 4]],[],{1: 2, 4: 2},[0],True)
        """
        return QuadraticLevelGraph(*self._squish_horizontal(e),quiet=True)

    def squish_vertical_slow(self,l,quiet=False):
        """
        Squish the level l (and the next lower level!) and return the new graph.
        If addata=True is specified, we additionally return a boolean that tells
        us if a level was squished and the legs that no longer exist.

        More precisely, adddata=True returns a tuple (G,boolean,legs) where
        * G is the (possibly non-contracted) graph and
        * boolean tells us if a level was squished
        * legs is the (possibly empty) list of legs that don't exist anymore

        Implementation:
        At the moment, we remember all the edges (ee) that connect level l to
        level l-1. We then create a new QuadraticLevelGraph with the same data as self,
        the only difference being that all vertices of level l-1 have now been
        assigned level l. We then remmove all (now horizontal!) edges in ee.

        In particular, all points and edges retain their numbering (only the level might have changed).

        WARNING: Level l-1 does not exist anymore afterwards!!!

        Downside: At the moment we get a warning for each edge in ee, as these
        don't have legal pole orders for being horizontal (so checkedgeorders
        complains each time the constructor is called :/).
        """
        return self.fromKLevelGraph(super(QuadraticLevelGraph, self).squish_vertical_slow(l,quiet=quiet))

    def squish_vertical(self,l,vdict={},quiet=True):
        """
        Squish the level l (and the next lower level!) and return the new graph.

        WARNING: Level l-1 does not exist anymore afterwards!!!
        
        Args:
            l (int): (internal) level number
            quiet (bool, optional): No output. Defaults to True.
        
        Returns:
            QuadraticLevelGraph: new levelgraph with one level less.

        EXAMPLES ::

            sage: from admcycles.diffstrata.quadraticlevelgraph import *
            sage: G = QuadraticLevelGraph.fromPOlist([1,1], [[1],[2,3,4]], [(1,2)], [0,-4,1,3],[0,-1])
            sage: G.squish_vertical(0)
            QuadraticLevelGraph([2],[[3, 4]],[],{3: 1, 4: 3},[0],True)
        """
        return QuadraticLevelGraph(*self._squish_vertical(l,vdict=vdict,quiet=quiet),quiet=True)

    def delta(self,k,vdict=None,quiet=False):
        """
        Squish all levels except for the k-th.

        Note that delta(1) contracts everything except top-level and that 
        the argument is interpreted via internal_level_number

        WARNING: Currently giving an out of range level (e.g. 
            0 or >= maxlevel) squishes the entire graph!!!

        Return the corresponding divisor.
        """
        return self.fromKLevelGraph(super(QuadraticLevelGraph,self).delta(k,vdict,quiet))

    #################################################################
    #### end Squishing
    #################################################################

    #################################################################
    #### Abelian covering
    #################################################################

    def canonical_covers_primitive(self):
        """
        Compute all possible normalised canonical covers of self, assuming that self is a primitive quadratic differential (i.e. only connected covers are considered).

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
        # We only import LevelGraph here locally to avoid import loops
        from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover
        from admcycles.diffstrata.levelgraph import LevelGraph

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

            newgenera = []
            for legs in newlegs:
                newgenera.append(sum([newpoleorders[l] for l in legs]) / 2 + 1)

            for edges in itertools.product(*newedges):
                _newedges = [edge for e in edges for edge in e]
                LG = LevelGraph(newgenera, newlegs, _newedges, newpoleorders, newlevels)
                if LG.is_legal(quiet=True):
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
                        yield KLevelGraphCover(LG, self, dicl, dicv, ltau, vtau)

    def canonical_cover_global_square(self):
        """
        Compute the (unique) canonical cover assuming that self is a global square of an abelian differential.

        Returns:
            (LevelGraph, dict): Level graphs of the (abelian) covers together with a dictionary legs of cover -> legs of self.

        EXAMPLES ::

            sage: from admcycles.diffstrata.quadraticlevelgraph import *
            sage: G = QuadraticLevelGraph.fromPOlist([1,1], [[1],[2,3,4]], [(1,2)], [0,-4,2,2],[0,-1])
            sage: c = G.canonical_cover_global_square()
            sage: (c.cover, c.lmap)
            (LevelGraph([1, 1, 1, 1],[[1], [2, 3, 4], [5], [6, 7, 8]],[(1, 2), (5, 6)],{1: 0, 2: -2, 3: 1, 4: 1, 5: 0, 6: -2, 7: 1, 8: 1},[0, -1, 0, -1],True), {1: 1, 2: 2, 3: 3, 4: 4, 5: 1, 6: 2, 7: 3, 8: 4})
        """
        # We only import LevelGraph here locally to avoid import loops
        from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover
        from admcycles.diffstrata.levelgraph import LevelGraph

        if any(p % 2 != 0 for p in self.poleorders.values()):
            raise ValueError("Quadratic differentials with odd-order poles can't be global squares of abelian differentials.")

        max_leg = max(l for legs in self.legs for l in legs)
        newgenera = self.genera + self.genera
        newlegs = self.legs + [[l+max_leg for l in legs] for legs in self.legs]
        newedges = self.edges + [(e1+max_leg, e2+max_leg) for (e1,e2) in self.edges]
        newpoleorders = {l: p/2 for (l,p) in self.poleorders.items()}
        for legs in self.legs:
            for l in legs:
                newpoleorders[l+max_leg] = self.poleorders[l] / 2
        newlevels = self.levels + self.levels
        dicl = {l : l for legs in self.legs for l in legs}
        dicl.update({l+max_leg : l for legs in self.legs for l in legs})
        ltau = {l : l+max_leg for legs in self.legs for l in legs}
        ltau.update({l+max_leg : l for legs in self.legs for l in legs})
        dicv = {i: i for i in range(len(self.genera))}
        dicv.update({i+len(self.genera): i for i in range(len(self.genera))})
        vtau = {i: i+len(self.genera) for i in range(len(self.genera))}
        vtau.update({i+len(self.genera): i for i in range(len(self.genera))})
        return KLevelGraphCover(LevelGraph(newgenera, newlegs, newedges,
                newpoleorders, newlevels), self, dicl, dicv, ltau, vtau)
