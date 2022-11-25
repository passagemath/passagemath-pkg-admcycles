from copy import deepcopy
from collections import defaultdict

# pylint does not know sage
from sage.modules.free_module import FreeModule  # pylint: disable=import-error
from sage.rings.integer_ring import ZZ  # pylint: disable=import-error
from sage.arith.functions import lcm  # pylint: disable=import-error
from sage.misc.misc import subsets  # pylint: disable=import-error
from sage.misc.flatten import flatten  # pylint: disable=import-error
from sage.misc.cachefunc import cached_method  # pylint: disable=import-error
from sage.misc.mrange import cartesian_product_iterator  # pylint: disable=import-error

#import admcycles.diffstrata.generalisedstratum
import admcycles.diffstrata
from admcycles.diffstrata.sig import Signature
from admcycles.diffstrata.klevelgraph import KLevelGraph


def smooth_LG(sig, cover_of_k=1, deck=None):
    """
    The smooth (i.e. one vertex) LevelGraph in the stratum (sig).

    INPUT:

    sig (Signature): signature of the stratum.

    OUTPUT:

    LevelGraph: The smooth graph in the stratum.
    """
    if sig.k != 1:
        raise ValueError("The signature is not for an abelian differential")
    return LevelGraph.fromPOlist(
        [sig.g], [list(range(1, sig.n + 1))], [], sig.sig, [0], cover_of_k, deck)


class LevelGraph(KLevelGraph):
    r"""
    Create a (stable) level graph.

    ..NOTE::

        This is a low-level class and should NEVER be invoced directly!
        Preferably, EmbeddedLevelGraphs should be used and these should be
        generated automatically by Stratum (or GeneralisedStratum).

    .. NOTE::

        We don't inherit from stgraph/StableGraph anymore, as LevelGraphs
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

    quiet : optional boolean (default = False)
    Suppresses most error messages.

    ALTERNATIVELY, the pole orders can be supplied as a list by calling
    LevelGraph.fromPOlist:

    poleorders : list
    List of order of the zero (+) or pole (-) at each leg. The ith element
    of the list corresponds to the order at the leg with the marking i+1
    (because lists start at 0 and the legs are positive integers).

    EXAMPLES:

    Creating a level graph with three components on different levels of genus 1,
    3 and 0. The bottom level has a horizontal node.::

        sage: from admcycles.diffstrata import *
        sage: G = LevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[2,-2,0,6,-2,0,-1,-1,0],[-2,-1,0]); G  #  doctest: +SKIP
        LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],True)

    or alternatively::

        sage: LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],quiet=True)
        LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],True)

    We get a warning if the graph has non-stable components: (not any more ;-))::

        sage: G = LevelGraph.fromPOlist([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[2,-2,0,6,-2,0,-1,-1,0,-2],[-3,-2,0,-1]); G  # doctest: +SKIP
        Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
        Warning: Graph not stable!
        LevelGraph([1, 3, 0, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]],[(3, 2), (6, 5), (7, 8), (9, 10)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0, 10: -2},[-3, -2, 0, -1],True)
    """
    def __init__(self, genera, legs, edges, poleorders, levels, cover_of_k=1, deck=None, quiet=False):
        super().__init__(
            genera, legs, edges, poleorders, levels, 1, quiet)
        self._extended_adjacency_list = None
        self.cover_of_k = cover_of_k
        if deck is None:
            if cover_of_k is None:
                self.deck = None
            elif cover_of_k == 1:
                self.deck = {l : l for l in self.leglist}
            else:
                raise ValueError()
        else:
            self.deck = deck
            assert all((deck[e[0]], deck[e[1]]) in edges for e in edges)

        """
        #TODO: Make this check optional

        if self.cover_of_k is not None:
            # Check that the k-th power of the deck transformation is the identity
            deck_pow = self.deck
            for i in range(cover_of_k-1):
                deck_pow = {l1 : self.deck[l2] for l1, l2 in deck_pow.items()}
            assert deck_pow == {l : l for l in self.leglist}
        """

    @classmethod
    def fromKLevelGraph(cls, kLG):
        if kLG.k != 1:
            raise ValueError()

        return cls(kLG.genera, kLG.legs, kLG.edges, kLG.poleorders, kLG.levels, quiet=kLG.quiet)

    @classmethod
    def fromPOlist(cls, genera, legs, edges,
                   poleordersaslist, levels, cover_of_k=1, deck=None, quiet=False):
        """
        This gives a LevelGraph where the poleorders are given as a list, not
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
        return cls(genera, legs, edges, poleorderdict, levels, cover_of_k,
                   deck, quiet)

    def __repr__(self):
        return "LevelGraph(" + self.input_as_string() + ")"

    def __hash__(self):
        return hash(repr(self))

    def __str__(self):
        return ("LevelGraph " + repr(self.genera) + ' ' + repr(self.legs) + ' '
                + repr(self.edges) + ' ' + repr(self.poleorders) + ' '
                + repr(self.levels))

    def input_as_string(self):
        """
        return a string that can be given as argument to __init__ to give self
        """
        return (repr(self.genera) + ',' + repr(self.legs) + ','
                + repr(self.edges) + ',' + repr(self.poleorders) + ','
                + repr(self.levels) + ',' + repr(self.cover_of_k) + ','
                + repr(self.deck) + ',True')

    ##########################################################
    # Interface:
    # --- provide a series of methods that translate various data
    # (maybe this can be optimised by smart caching later, so only
    # these should be used...)
    # up to now, we have:
    # * prongs_list :
    # returns : list of tuples (edge,prong)
    # * prong :
    #            INPUT : edge
    # returns : prong order at edge
    # * _pointtype :
    #            INPUT : order (integer)
    # returns : pole/marked point/zero (string)
    # * is_meromorphic :
    # returns : boolean (check for pole among marked points)
    # * highestorderpole :
    #            INPUT : vertex
    # returns : leg name (at v) or -1 if none found
    # * rename_legs_by :
    #            INPUT : n
    # returns : a new level graph whose legs are obtained by adding n to each
    #           leg of self.
    # * deck_v :
    # returns : the induced deck transformation on the vertices
    #########################################################

    @cached_method
    def _pointtype(self, order):
        if order < 0:
            return "pole"
        elif order == 0:
            return "marked point"
        else:
            return "zero"

    @cached_method
    def is_meromorphic(self):
        """
        Returns True iff at least one of the MARKED POINTS is a pole.
        """
        return any(self.orderatleg(l) < 0 for l in self.list_markings())

    @cached_method
    def highestorderpole(self, v):
        """
        Returns the leg with the highest order free pole at v, -1 if no poles found.
        """
        minorder = 0
        leg = -1
        for l in self.list_markings(v):
            if self.orderatleg(l) < minorder:
                minorder = self.orderatleg(l)
                leg = l
        return leg

    def rename_legs_by(self, n):
        new_legs = [[l + n for l in ll] for ll in self.legs]
        new_edges = [(e1 + n, e2 + n) for (e1, e2) in self.edges]
        new_poleorders = {l + n : o for l, o in self.poleorders.items()}
        new_deck = {l1 + n : l2 + n for l1, l2 in self.deck.items()}
        return LevelGraph(self.genera, new_legs, new_edges, new_poleorders, self.levels, self.cover_of_k, new_deck)

    @cached_method
    def deck_v(self):
        res = {}
        for v, ls in enumerate(self.legs):
            l = ls[0]
            res[v] = self.vertex(self.deck[l])
        return res

    def set_deck(self, cover_of_k, deck):
        self.cover_of_k = cover_of_k
        self.deck = deck

    @cached_method
    def descending_automorphisms(self):
        """
        Return the subset of automorphisms that descend to well-defined automorphisms of the quotient.

        Unlike EmbeddedLevelGraph.descending_automorphisms, this considers automorhpisms
        of the totally marked cover.
        """
        if self.cover_of_k is not None and self.cover_of_k > 2:
            if "warning_desc_auth_shown" not in globals():
                global warning_desc_auth_shown
                warning_desc_auth_shown = True
                print("Warning: The current implementation of descending automorphisms may be wrong for k>2")
        ret = []
        for v_map, l_map in self.automorphisms():
            # each vertex has a adjacent edge, hence it suffices to check
            # compatibility on the legs
            if all(l_map[self.deck[l]] == self.deck[l_map[l]]
                    for l in flatten(self.legs)):
                ret.append((v_map, l_map))
        return ret
    #########################################################
    # end interface
    #########################################################

    def list_all_criss_cross_unique(self):
        import admcycles.diffstrata.auxiliary as aux

        ccs = [self]
        yield self

        # We only need to consider edges for which both ends 
        # of the deck-image lie on differnet vertices.
        # TODO there are additional constrains, i.e. there must
        # be more then one edge.
        leg_to_v = {l : v for v, ls in enumerate(self.legs) for l in ls}
        relevant_edges = []
        other_edges = []
        for (l1, l2) in self.edges:
            if leg_to_v[l1] != leg_to_v[self.deck[l1]] and \
                    leg_to_v[l2] != leg_to_v[self.deck[l2]]:
                relevant_edges.append((l1, l2))
            else:
                other_edges.append((l1, l2))

        def graph_from_operation(g):
            new_edges = []
            for e in self.edges:
                if e[0] in g:
                    new_edges.append((g[e[0]], e[1]))
                else:
                    new_edges.append(e)
            return LevelGraph(self.genera, self.legs, new_edges, self.poleorders, self.levels, self.cover_of_k, self.deck, self.quiet)

        top_ends = [i for i, _ in relevant_edges]
        deck_res = {i: j for i, j in self.deck.items() if i in top_ends}
        top_orbits = aux.get_orbits(deck_res)
        gens = [{i: self.deck[i] for i in o} for o in top_orbits]
        orders = [len(o) for o in top_orbits]
        # We only need to consider those generators of G for which
        # we obtain a non-isomorphic graph by applying them once.
        relevant_gens = []
        relevant_orders = []
        tmp_ccs = []
        for g, o in zip(gens, orders):
            LG = graph_from_operation(g)
            if not self.is_isomorphic(LG):
                relevant_gens.append(g)
                relevant_orders.append(o)
                if not any(G.is_isomorphic(LG) for G in tmp_ccs):
                    tmp_ccs.append(LG)
                    yield LG
        ccs.extend(tmp_ccs)

        # Now we need to compute all the group elements of the form
        # g1^d1 * ... * gn^dn where gi are relevant gens and there is
        # more then on di != 0
        powers = []
        for g, o in zip(relevant_gens, relevant_orders):
            pws = {1: g}
            tmp = g
            for i in range(2, o):
                tmp = {i: g[j] for i, j in tmp.items()}
                pws[i] = tmp
            powers.append(pws)
                
        group_elems = []
        for ds in cartesian_product_iterator([range(0, o) for o in relevant_orders]):
            if sum(ds) <= 1:
                continue
            tmp = {}
            for d, pws in zip(ds, powers):
                if d == 0:
                    continue
                tmp.update(pws[d])
            group_elems.append(tmp)
        # For those group elements, we create the corresponding graphs
        for g in group_elems:
            LG = graph_from_operation(g)
            if not any(G.is_isomorphic(LG) for G in ccs):
                ccs.append(LG)
                yield LG

    def list_all_criss_cross(self):
        import admcycles.diffstrata.auxiliary as aux

        top_ends = [i for i, _ in self.edges]
        deck_res = {i: j for i, j in self.deck.items() if i in top_ends}
        top_orbits = aux.get_orbits(deck_res)
        group = [{}]
        for o in top_orbits:
            deck_o = {i: i for i in o}
            for _ in range(len(o)):
                group_old = group
                group = []
                for g in group_old:
                    tmp = g.copy()
                    tmp.update(deck_o)
                    group.append(tmp)
                    deck_o = {i: self.deck[j] for i, j in deck_o.items()}
        for g, os in cartesian_product_iterator((group, subsets(top_orbits))):
            to_permute = flatten(os)
            new_edges = []
            for e in self.edges:
                if e[0] in to_permute:
                    new_edges.append((g[e[0]], e[1]))
                else:
                    new_edges.append(e)
            yield LevelGraph(self.genera, self.legs, new_edges, self.poleorders, self.levels, self.cover_of_k, self.deck, self.quiet)

    #################################################################
    #### Methods for finding cycles
    #################################################################
    def extended_adjacency_list(self, v):
        """
        Returns the list of all vertices adjacent to v together with all edges
        between those vertices

        EXAMPLES ::
            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: G = KLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5, 7], [6]],[(1, 3), (2, 4), (5, 6)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 0, 6: -2, 7: 8},[-2, -1, 0],1,True)
            sage: dict(G.extended_adjacency_list(0))
            {1: [(1, 3), (2, 4)]}
            sage: dict(G.extended_adjacency_list(1))
            {0: [(1, 3), (2, 4)], 2: [(5, 6)]}
            sage: dict(G.extended_adjacency_list(2))
            {1: [(5, 6)]}
        """
        if self._extended_adjacency_list is None:
            self._extended_adjacency_list = {v : defaultdict(list) for v in range(len(self.genera))}
            for e in self.edges:
                l1, l2 = e
                v1 = self.vertex(l1)
                v2 = self.vertex(l2)
                self._extended_adjacency_list[v1][v2].append(e)
                self._extended_adjacency_list[v2][v1].append(e)
        return self._extended_adjacency_list[v]

    def simple_cycles(self, v):
        """
        For a vertex v, generate a list of all simple cycles through
        v "at or above level", i.e. a list of tuples of edges (e_1, ..., e_n)
        such that v is incident to e_1 and e_n.

        Args:
            v (int): vertex number (index of self.genera)

        Yields:
            ((int), (int)): tuple of tuples ((v, ..., v), (e_1, ..., e_n))

        EXAMPLES ::
            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: G = KLevelGraph([1, 3, 0],[[1, 2], [3, 4, 5, 7], [6]],[(1, 3), (2, 4), (5, 6)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 0, 6: -2, 7: 8},[-2, -1, 0],1,True)
            sage: sorted(G.simple_cycles(0))
            [((0, 1, 0), ((1, 3), (2, 4))), ((0, 1, 0), ((2, 4), (1, 3)))]
            sage: list(G.simple_cycles(1))
            []
            sage: list(G.simple_cycles(2))
            []
        """
        L = self.levelofvertex(v)
        def al(v1):
            return {v: es for v, es in self.extended_adjacency_list(v1).items() \
                    if self.levelofvertex(v) >= L}

        # A list of partial cycles starting in v of the form
        # ([e_1, ..., e_n], [v_1, ..., v_n]), where
        # the lists are the edges (resp. vertices) used.
        # (v_1 is the first vertex visited after visiting v.)
        partial_cycles = [([e], [v1]) for v1, es in al(v).items() for e in es]

        while partial_cycles:
            es, vs = partial_cycles.pop()
            if vs[-1] == v:
                yield (tuple([v] + vs), tuple(es))
                continue
            possible_nexts = al(vs[-1])
            for v1 in possible_nexts:
                if v1 in vs:
                    # The cycles wouldn't be simple
                    continue
                for e in possible_nexts[v1]:
                    if e in es:
                        # The cycle wouldn't be simple
                        continue
                    partial_cycles.append((es + [e], vs + [v1]))

    def pole_paths(self, v):
        """
        For a vertex v, generate a list of all simple paths through
        v "at or above level" that start and end in a marked pole.

        Args:
            v (int): vertex number (index of self.genera)

        Yields:
            ((int), (int), l1, l2): tuple of tuples ((v, ..., v), (e_1, ..., e_n), l1, l2), where l1, l2 are the poles.

        EXAMPLES ::
            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: G = KLevelGraph([1, 3],[[1, 2, 6, 8], [3, 4, 5, 7]],[(1, 3), (2, 4)],{1: 0, 2: 0, 3: -2, 4: -2, 5: -1, 6: 2, 7: 9, 8: -2},[-1, 0],1,True)
            sage: sorted(G.pole_paths(0))
            [((1, 0), ((1, 3),), 5, 8), ((1, 0), ((2, 4),), 5, 8)]
            sage: list(G.pole_paths(1))
            []
        """
        L = self.levelofvertex(v)
        def al(v1):
            return {v: es for v, es in self.extended_adjacency_list(v1).items() \
                    if self.levelofvertex(v) >= L}

        # We first search for all paths from v to a pole and join the afterwards.
        paths_to_poles = [] # List of tuples ([edges], [vertices], l)
        def join_path(p):
            es, vs, l = p
            vs = vs[1:] # remove v for now
            for p2 in paths_to_poles:
                if any(v1 in vs for v1 in p2[1]) or \
                        any(e1 in es for e1 in p2[0]):
                    # Joined path would not be simple
                    continue
                yield (tuple(list(reversed(vs)) + [v] + p2[1]),
                        tuple(list(reversed(es)) + p2[0]),
                        l, p2[2])
            paths_to_poles.append((es, vs, l))


        # A list of partial paths starting in v of the form
        # ([e_1, ..., e_n], [v, v_1, ..., v_n]), where
        # the lists are the edges (resp. vertices) used.
        # (v_1 is the first vertex visited after visiting v.)
        partial_paths = [([], [v])]

        while partial_paths:
            es, vs = partial_paths.pop()
            for l in self.freepolesatvertex(vs[-1]):
                for p in join_path((es, vs, l)):
                    yield p
            possible_nexts = al(vs[-1])
            for v1 in possible_nexts:
                if v1 in vs:
                    # The cycles wouldn't be simple
                    continue
                for e in possible_nexts[v1]:
                    if e in es:
                        # The cycle wouldn't be simple
                        continue
                    partial_paths.append((es + [e], vs + [v1]))

    #################################################################
    # Extract a subgraph
    #################################################################

    def extract(self, vertices, edges):
        """
        Extract the subgraph of self (as a LevelGraph) consisting of vertices
        (as list of indices) and edges (as list of edges).

        Returns the levelgraph consisting of vertices, edges and all legs on
        vertices (of self) with their original poleorders and the original
        level structure.

        Note that the deck transformation of the extracted graph may no longer
        be valid.
        """
        newvertices = deepcopy([self.genera[i] for i in vertices])
        newlegs = deepcopy([self.legs[i] for i in vertices])
        newedges = deepcopy(edges)
        newpoleorders = deepcopy({l: self.orderatleg(l)
                                  for l in flatten(newlegs)})
        newlevels = deepcopy([self.levels[i] for i in vertices])
        leglist = flatten(newlegs)
        newdeck = {l1 : l2 for l1, l2 in self.deck.items() if l1 in leglist and l2 in leglist}
        return LevelGraph(newvertices, newlegs, newedges,
                           newpoleorders, newlevels, self.cover_of_k, newdeck)

    def levelGraph_from_subgraph(self, G):
        """
        Returns the LevelGraph associated to a subgraph of underlying_graph
        (with the level structure induced by self)
        """
        vertex_list = [v[0] for v in G.vertices() if v[2] == 'LG']
        return self.extract(vertex_list, G.edge_labels())

    def stratum_from_level(self, l, excluded_poles=None):
        """
        Return the KLevelStratum at (relative) level l.

        INPUT:

        l (int): relative level number (0,...,codim)

        excluded_poles (tuple, defaults to None): a list of poles (legs of the graph,
        that are marked points of the stratum!) to be ignored for r-GRC.

        OUTPUT:

        KLevelStratum: the KLevelStratum, i.e.

        * a list of Signatures (one for each vertex on the level)
        * a list of residue conditions, i.e. a list [res_1,...,res_r]
          where each res_k is a list of tuples [(i_1,j_1),...,(i_n,j_n)]
          where each tuple (i,j) refers to the point j (i.e. index) on the
          component i and such that the residues at these points add up
          to 0.
        * a dictionary of legs, i.e. n -> (i,j) where n is the original
          number of the point (on the LevelGraph self) and i is the
          number of the component, j the index of the point in the signature tuple.

        Note that KLevelStratum is a GeneralisedStratum together with
        a leg dictionary.
        """
        if self.is_horizontal():
            raise NotImplementedError("Cannot extract levels of a graph with horizontal edges!")
        internal_l = self.internal_level_number(l)
        # first, we extract the obvious information from self at this level:
        vv = self.verticesonlevel(internal_l)
        legs_on_level = []
        sigs = []
        res_cond = []
        leg_dict = {}
        for i, v in enumerate(vv):
            legs_on_level += [deepcopy(self.legsatvertex(v))]
            leg_dict.update([(n, (i, j))
                             for j, n in enumerate(legs_on_level[-1])])
            sig_v = Signature(tuple(self.orderatleg(leg)
                                    for leg in legs_on_level[-1]))
            sigs += [sig_v]
        # Now we construct the deck transformation for the new signature
        deck = {}
        for n, p in leg_dict.items():
            deck[p] = leg_dict[self.deck[n]]
        # Now we hunt for residue conditions.
        # We work with the underlying graph to include the "level at infinity":
        # We "cheat" here, to catch the edges going up from level l: These are the
        # edges of the graph above level l-1 that have a vertex on level l:
        # (see below for parsing of these edges)
        ee = []
        for e in self.UG_above_level(internal_l - 1).edges(sort=True):
            for UG_vertex in e[:2]:
                if UG_vertex[2] == 'res':
                    continue
                if self.levelofvertex(UG_vertex[0]) == internal_l:
                    ee.append(e)
                    break
        G = self.UG_above_level(internal_l)
        conn_comp = G.connected_components_subgraphs()
        # Residue conditions are obtained by sorting the poles on this level
        # by connected component of G they are attached to (note that this
        # includes the "level at infinity"!)
        for c in conn_comp:
            # if there is a free pole in c, we ignore this component
            if self._redeemed_by_merom_in_comp(
                    c, excluded_poles=excluded_poles):
                continue
            res_cond_c = []
            # Otherwise we record all poles to attached to this component in one
            # residue condition:
            for e in ee:
                # We work with edges of the underlying graph here, so we have to
                # be a bit more careful. Recall that edges of the underlying graph are of
                # the form:
                # * (UG_vertex, UG_vertex, edge name) if it's an edge of LG or
                # * (UG_vertex, UG_vertex, resiedgej) if it's an edge to level infinity
                # Here UG_vertex is either of the form (vertex number, genus, 'LG') or
                # (i, 0, 'res') where
                # i is the number of the vertex at infinity and resiedgej is the edge
                # connecting the residue i to the leg j (of self).
                if e[0] in c or e[1] in c:
                    # res_cond contains tuples (i,j) where i is the index of the
                    # component and j the index of the pole in sig_i.
                    #
                    # We need find the vertex on this level (i.e. not in c)
                    if e[0] in c:
                        UG_vertex = e[1]
                    else:
                        UG_vertex = e[0]
                    # to find the pole on v, we have to distinguish if this is an
                    # edge of self or if it connects to a residue at infinity:
                    edge = e[2]
                    if 'res' in edge:
                        # the leg is the number after 'edge' in the edge
                        # string:
                        _, leg = edge.split('edge')
                        leg = int(leg)
                    else:
                        # edge consists of (leg_top,leg_bot) and leg_bot is on
                        # level i:
                        leg = edge[1]
                    # We retrieve the stratum point from leg_dict:
                    res_cond_c += [leg_dict[leg]]
            if res_cond_c:
                res_cond += [res_cond_c]
        return admcycles.diffstrata.generalisedkstratum.KLevelStratum(
            self.cover_of_k, sigs, deck, res_cond, leg_dict)

    @cached_method
    def quotient_with_map(self):
        import admcycles.diffstrata.auxiliary as aux
        ltau = self.deck
        vtau = self.deck_v()
        l_orbits = aux.get_orbits(ltau) # Orbits are the new legs, numbered 1,...,n
        # We sort the l_orbits to make sure that the new legs are numbered in some deterministic way.
        l_orbits.sort(key=lambda x: min(x))
        v_orbits = aux.get_orbits(vtau) # Orbits are the new vertices, numbered 0,...,m
        lmap = {}
        for i, o in enumerate(l_orbits):
            for l in o:
                lmap[l] = i + 1
        vmap = {}
        for i, o in enumerate(v_orbits):
            for v in o:
                vmap[v] = i

        leg_attachment = {} # Dictionary of new legs -> new vertices
        new_poleorders = {}
        for i, o in enumerate(l_orbits):
            leg_attachment[i + 1] = vmap[self.vertex(o[0])]
            new_poleorders[i + 1] = (self.poleorders[o[0]] + 1) * len(o) - self.cover_of_k

        new_legs = [[] for _ in v_orbits]
        for l, v in leg_attachment.items():
            new_legs[v].append(l)

        attached_poles = [[new_poleorders[l] for l in ls] for ls in new_legs]
        new_genera = [int((sum(poles) / self.cover_of_k + 2) / 2) for poles in attached_poles]

        new_edges = list(set(tuple(sorted([lmap[l1], lmap[l2]])) for l1, l2 in self.edges))
        new_levels = [self.levels[o[0]] for o in v_orbits]

        base = KLevelGraph(new_genera, new_legs, new_edges, new_poleorders,
                           new_levels, self.cover_of_k, quiet=True)

        return (base, lmap)

    def quotient(self):
        return self.quotient_with_map()[0]

    #################################################################
    # Check Residue condition (via inconvenient vertices/edges)
    #################################################################

    @cached_method
    def is_inconvenient_vertex(self, v):
        """
        Check if vertex is inconvenient, i.e.
        * g = 0
        * no simple poles
        * there exists a pole order m_i such that m_i > sum(m_j)-p-1
        Return boolean
        """
        # inconvenient vertices are of genus 0 and have no simple poles.
        if self.genus(v) > 0 or len(self.simplepolesatvertex(v)) > 0:
            return False
        # check inequality
        ll = self.legsatvertex(v)
        poles = [l for l in ll if self.orderatleg(l) < 0]
        polesum = sum([-self.orderatleg(l) for l in poles])
        p = len(poles)
        for l in ll:
            if self.orderatleg(l) > polesum - p - 1:
                return True
        return False

    def _redeemed_by_merom_in_comp(self, G, excluded_poles=None):
        """
        Check if there is a pole in the subgraph G (intended to be a connected
        component above a vertex).

        excluded_poles are ignored (for r-GRC).

        Returns boolean (True = exists a pole)
        """
        if excluded_poles is None:
            excluded_poles = []
        for w in G.vertices(sort=False):
            if w[2] == 'res':  # vertex at infinity
                continue
            for l in self.list_markings(w[0]):
                if (self.orderatleg(l) < 0) and (l not in excluded_poles) and \
                        (l not in self.nonfree_poles):
                    return True
        return False

    @cached_method
    def is_illegal_vertex(self, v, excluded_poles=None):
        """
        Check if vertex is inconvenient and is not redeemed, i.e.
        * v is inconvenient
        * there are no two separate edges to the same connected component above (i.e. loop above)
        * if meromorphic: v is not connected to higher level marked poles

        We can also pass a tuple (hashing!) of poles that are to be excluded because of
        residue conditions.

        Return boolean
        """
        if not self.is_inconvenient_vertex(v):
            return False
        l = self.levelofvertex(v)
        # in the underlying_graph, vertices are of the form (index in genera,
        # genus, 'LG'):
        v_graph = self.UG_vertex(v)
        # edges not going down from v:
        ee = [e for e in self.edgesatvertex(v) if self.levelofleg(e[0]) >= l
              and self.levelofleg(e[1]) >= l]
        # in the holomorphic case, legal inconvenient vertices need at least
        # two edges not going down
        if len(ee) < 1 and not self.is_meromorphic():
            return True
        # check if v has two edges into one connected component that don't lie below v,
        # i.e. if v can be redeemed:
        abovegraph = self.UG_above_level(l - 1)
        cc = self.underlying_graph.subgraph([w for w in abovegraph.connected_component_containing_vertex(
            v_graph) if w[2] == 'res' or self.levelofvertex(w[0]) >= l])
        cc.delete_vertex(v_graph)
        conn_comp = cc.connected_components_subgraphs()
        if excluded_poles is None:
            excluded_poles = []
        freepoles = len([l for l in self.list_markings(v) if (
            self.orderatleg(l) < 0) and (l not in excluded_poles)])
        for G in conn_comp:
            # edges from v to G:
            # (Careful: cc does not have any edges with v anymore, so we must use abovegraph!)
            eeG = [e for e in abovegraph.edges(sort=True)
                   if (e[0] == v_graph and e[1] in G.vertices(sort=False))
                   or (e[1] == v_graph and e[0] in G.vertices(sort=False))]
            if len(eeG) > 1:
                # redeemed :-)
                return False
            # in the meromorphic case, we also check if a "free" pole exists in
            # a connected component above v
            if self.is_meromorphic() and self._redeemed_by_merom_in_comp(G,
                                                                         excluded_poles=excluded_poles):
                freepoles += 1
        if freepoles >= 2:
            # redeemed :-)
            return False
        return True

    @cached_method
    def is_illegal_edge(self, e, excluded_poles=None):
        """
        Check if edge is illegal, i.e. if
        * e is horizontal (not loop) and
        * there no simple loop over e
        * there is no "free" pole over each end point

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        Return boolean
        """
        if not self.is_horizontal(e) or (e[0] == e[1]):
            return False
        # check if there is a simple loop above e, i.e. if the subgraph
        # above e is still connected after e is removed (e is not a bridge)
        l = self.levelofleg(e[0])
        # note that verticesabove checks for >l
        abovegraph = self.UG_above_level(l - 1)
        # edges are encoded by (self.vertex(e[0]),self.vertex(e[1]),e) in
        # underlying_graph!
        cut = abovegraph.is_cut_edge(
            (self.UG_vertex(
                self.vertex(
                    e[0])), self.UG_vertex(
                self.vertex(
                    e[1])), e))
        # True = e is a cut-edge, i.e. connected components increase when removing e, i.e. no loop above,
        #       i.e. illegal unless also meromorphic
        # False = graph has a loop, i.e. not illegal
        if not cut:
            return False
        else:
            if self.is_meromorphic():
                # if there are "free" poles above the endpoints, we are still
                # fine
                abovegraph.delete_edge(
                    (self.UG_vertex(
                        self.vertex(
                            e[0])), self.UG_vertex(
                        self.vertex(
                            e[1])), e))
                polesfound = 0
                for l in e:
                    v = self.vertex(l)
                    G = abovegraph.connected_component_containing_vertex(
                        self.UG_vertex(v))
                    if self._redeemed_by_merom_in_comp(
                            abovegraph.subgraph(G), excluded_poles=excluded_poles):
                        polesfound += 1
                if polesfound == 2:
                    # we are fine
                    return False
        # no redemption :/
        return True

    @cached_method
    def embedded_level_graph(self):
        """
        Returns one possible embedded level graph with self as the underlying graph

        WARNING: This function is only supposed to work if self is connected,
        but for performance reasons we do not check this!
        """
        sig = []
        dmp = {}
        deck = {}
        for i, l in enumerate(flatten(self.list_markings())):
            sig.append(self.poleorders[l])
            dmp[l] = (0, i)
        for l, p in dmp.items():
            deck[p] = dmp[self.deck[l]]
        dlevels = {l: l for l in self.levels}
        sig_list = [Signature(sig)]
        X = admcycles.diffstrata.generalisedkstratum.GeneralisedKStratum(self.cover_of_k, sig_list, deck)
        # We need to correct dmp
        dmp = {l: X._rename_dict[p] for l, p in dmp.items()}
        return admcycles.diffstrata.embeddedlevelgraph.EmbeddedLevelGraph(X, self, dmp, dlevels)

    @cached_method
    def is_legal(self, quiet=False, excluded_poles=None):
        """
        Check if self has illegal vertices or edges.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        WARNING: This function is only supposed to work if self is connected,
        but for performance reasons we do not check this!

        Return boolean
        """
        return self.embedded_level_graph().is_legal()

    #################################################################
    # Squishing ---- i.e. contracting horizontal edges / levels
    #################################################################

    def squish_horizontal(self, e):
        """
        Squish the horizontal edge e and return the new graph.

        Note that deck may no longer be valid afterwards.

        EXAMPLES::

            sage: from admcycles.diffstrata import *
            sage: G = LevelGraph.fromPOlist([1,1], [[1,2],[3,4]], [(2,3)], [1,-1,-1,1],[0,0])
            sage: G.squish_horizontal((2,3))
            LevelGraph([2],[[1, 4]],[],{1: 1, 4: 1},[0],True)
        """
        # make sure v <= w
        [v, w] = sorted([self.vertex(e[0]), self.vertex(e[1])])

        if not self.is_horizontal(e):
            print("Warning: " + repr(e) +
                  " is not a horizontal edge -- Not contracting.")
            return (self.genera, self.legs, self.edges,
                    self.poleorders, self.levels)

        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        newdeck = {l1 : l2 for l1, l2 in self.deck.items()
                       if l1 not in e and l2 not in e}
        if v == w:
            # --horizontal loop getting contracted---
            # add genus to node:
            newgenera[v] += 1
        else:
            # --horizontal edge getting contracted---
            # transfer genus and legs from w to v:
            newgenera[v] += newgenera[w]
            newlegs[v] += newlegs[w]
            # remove all traces of w
            newgenera.pop(w)
            newlegs.pop(w)
            newlevels.pop(w)
        # remove edge:
        newedges.remove(e)
        # remove legs
        newlegs[v].remove(e[0])
        newlegs[v].remove(e[1])
        # remove poleorders
        del newpoleorders[e[1]]
        del newpoleorders[e[0]]

        return [newgenera, newlegs, newedges, newpoleorders, newlevels, self.cover_of_k, newdeck]

    def squish_vertical_slow(self, l, adddata, quiet=False):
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
        level l-1. We then create a new LevelGraph with the same data as self,
        the only difference being that all vertices of level l-1 have now been
        assigned level l. We then remove all (now horizontal!) edges in ee.

        In particular, all points and edges retain their numbering (only the level might have changed).

        WARNING: Level l-1 does not exist anymore afterwards!!!

        Downside: At the moment we get a warning for each edge in ee, as these
        don't have legal pole orders for being horizontal (so checkedgeorders
        complains each time the constructor is called :/).
        """
        if l is None:
            return self
        ll = self.nextlowerlevel(l)
        if ll is False:
            if not quiet:
                print("Warning: Illegal level to contract: " + repr(l))
            if adddata:
                return (self, False, None)
            else:
                return self

        if not quiet:
            print("Squishing levels", l, "and", ll)

        vv = self.verticesonlevel(ll)
        # edges that go to next lower level, i.e. will be contracted
        ee = [e for e in self.edgesatlevel(l)
              if self.levelofleg(e[1]) == ll and not self.is_horizontal(e)]

        if not quiet:
            print("Contracting edges", ee)

        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        newdeck = deepcopy(self.deck)

        # raise level
        for v in vv:
            newlevels[v] = l
        returngraph = KLevelGraph(
            newgenera,
            newlegs,
            newedges,
            newpoleorders,
            newlevels,
            self.cover_of_k,
            newdeck,
            True)
        # contract edges that are now horizontal:
        for e in ee:
            returngraph = returngraph.squish_horizontal(e)

        if adddata:
            return (returngraph, True, flatten(ee))
        else:
            return returngraph

    def squish_vertical(self, l, quiet=True):
        """
        Squish the level l (and the next lower level!) and return the new graph.

        WARNING: Level l-1 does not exist anymore afterwards!!!

        Implementation:
        At the moment, we remember all the edges (ee) that connect level l to
        level l-1. We then create a new KLevelGraph with the same data as self,
        the only difference being that all vertices of level l-1 have now been
        assigned level l. We then remove all edges in ee.

        (In contrast to the old squish_vertical_slow, this is now done in
        one step and not recursively so we avoid a lot of the copying of graphs.)

        In particular, all points and edges retain their numbering (only the level might have changed).

        Args:
            l (int): (internal) level number
            quiet (bool, optional): No output. Defaults to True.

        Returns:
            LevelGraph: new levelgraph with one level less.

        EXAMPLES::

            sage: from admcycles.diffstrata import *
            sage: G = LevelGraph.fromPOlist([1,2], [[1],[2,3,4]], [(1,2)], [0,-2,1,3],[0,-1])
            sage: G.squish_vertical(0)
            LevelGraph([3],[[3, 4]],[],{3: 1, 4: 3},[0],True)
        """
        if l is None:
            return self
        ll = self.nextlowerlevel(l)
        levelset = set([l, ll])
        if ll is False:
            if not quiet:
                print("Warning: Illegal level to contract: " + repr(l))
            else:
                return (self.genera, self.legs, self.edges,
                        self.poleorders, self.levels, self.cover_of_k, self.deck)
        vertices = self.verticesonlevel(l) + self.verticesonlevel(ll)
        # edges that go to next lower level, i.e. will be contracted
        edges = [e for e in self.edges if set(
            [self.levelofleg(e[0]), self.levelofleg(e[1])]) == levelset]
        # we use two dictionaries for quick lookup while we reorder the info:
        genus_of_vertex = {v: self.genus(v) for v in vertices}
        vertex_of_leg = {
            leg: v for v in vertices for leg in self.legsatvertex(v)}
        legs_of_vertex = {v: self.legsatvertex(v)[:] for v in vertices}
        deleted_legs = []
        while edges:
            start, end = edges.pop()
            v = vertex_of_leg[start]
            w = vertex_of_leg[end]
            del vertex_of_leg[start]
            del vertex_of_leg[end]
            legs_of_vertex[v].remove(start)
            legs_of_vertex[w].remove(end)
            deleted_legs.extend([start, end])
            if v == w:
                # if e (now) connects a vertex to itself, increase its genus
                genus_of_vertex[v] += 1
            else:
                # if e connects two different vertices, combine their data
                # (moving everything from w to v)
                genus_of_vertex[v] += genus_of_vertex[w]
                del genus_of_vertex[w]
                for leg in legs_of_vertex[w]:
                    vertex_of_leg[leg] = v
                    legs_of_vertex[v].append(leg)
                del legs_of_vertex[w]
        # Build new graph with this data:
        # We use sets for more efficient lookup:
        vertices = set(vertices)
        deleted_legs = set(deleted_legs)

        newgenera = []
        newlegs = []
        newlevels = []
        # we copy the untouched vertices and insert the new ones:
        for v in range(len(self.genera)):
            if v in vertices:
                if v in genus_of_vertex:
                    newgenera.append(genus_of_vertex[v])
                    newlegs.append(legs_of_vertex[v][:])
                    newlevels.append(l)
                # otherwise it has been deleted
            else:
                newgenera.append(self.genus(v))
                newlegs.append(self.legsatvertex(v)[:])
                newlevels.append(self.levelofvertex(v))

        # for the edges, we remove those with a deleted edge:
        newedges = []
        for start, end in self.edges:
            if start in deleted_legs:
                assert end in deleted_legs
                continue
            assert end not in deleted_legs
            newedges.append((start, end))
        # for the new poleorders, we only have to remove the deleted legs:
        newpoleorders = {
            leg: p for leg,
            p in self.poleorders.items() if leg not in deleted_legs}

        # we gather the subset of deck consisting of the still existing
        # vertices
        leglist = flatten(newlegs)
        newdeck = {l1 : l2 for l1, l2 in self.deck.items() if l1 in leglist}
        assert all(l in leglist for l in newdeck.values())

        return LevelGraph(newgenera, newlegs, newedges, newpoleorders,
                          newlevels, self.cover_of_k, newdeck, quiet=True)

    def delta(self, k, quiet=False):
        """
        Squish all levels except for the k-th.

        Note that delta(1) contracts everything except top-level and that
        the argument is interpreted via internal_level_number

        WARNING: Currently giving an out of range level (e.g.
            0 or >= maxlevel) squishes the entire graph!!!

        Return the corresponding divisor.
        """
        G = self
        if self.is_horizontal():
            raise NotImplementedError("Cannot delta a graph with horizontal edges!")
        # recursive squishing forces us to go backwards, as the lower squished
        # level is always removed.
        for i in reversed(range(self.numberoflevels() - 1)):
            # unfortunately delta and squish use slightly incompatible level
            # numbering, as the "illegal" squish here is k-1
            if abs(k) - 1 == i:
                continue
            if not quiet:
                print("Squishing level", i)
            # note that it is important that internal_level_number of
            # self and not G is called in the argument, as the relative
            # numbering of levels in G changes, but the internal names don't
            G = G.squish_vertical(self.internal_level_number(i), quiet=quiet)
        return G

    #################################################################
    # end Squishing
    #################################################################

    def relabel(self, legdict, tidyup=True):
        new_legs = []
        for vlegs in self.legs:
            list1 = [legdict[i] for i in vlegs]
            if tidyup:
                list1.sort()
            new_legs.append(list1)
        new_edges = [(legdict[e[0]], legdict[e[1]]) for e in self.edges]
        new_poleorders = {legdict[i]: j for i, j in self.poleorders.items()}
        new_deck = {legdict[i]: legdict[j] for i, j in self.deck.items()}
        if tidyup:
            new_edges.sort()
            new_poleorders = {a: b for a, b in sorted(new_poleorders.items())}
        newLG = LevelGraph(self.genera, new_legs, new_edges,
                           new_poleorders, self.levels, self.cover_of_k,
                           new_deck)
        return newLG

    #################################################################
    # Twist groups
    #################################################################

    def twist_group(self, quiet=True, with_degree=False):
        """
        This should not be needed! The stack factor should be computed
        using AdditiveGenerator.stack_factor!!!

        Calculate the index of the simple twist group inside the twist group.

        with_degree=True: return a tuple (e,g) where
            * e = index of simple twist in twist
            * g = index of twist group in level rotation group

        """
        # horizontal edges => trivial twist group :-)
        if self.is_horizontal():
            return 1
        N = len(self.edges)
        M = FreeModule(ZZ, N)
        # kernel of projections to Z/prong Z
        K = M.submodule([M.basis()[i] * self.prong(e)
                         for i, e in enumerate(self.edges)])
        if not quiet:
            print("kernel:", K)
        # submodule generated by edges crossing level i
        # i.e. image of R^Gamma (level rotation group) in ZZ^edges
        t_basis = [sum([M.basis()[i] for i, e in enumerate(self.edges)
                        if self.crosseslevel(e, self.internal_level_number(l))])
                   for l in range(1, self.numberoflevels())]
        E = M.submodule(t_basis)
        if not quiet:
            print("t-module:", E)
        # simple twist group: lcm of delta(l) edge prongs*t_i
        deltas = [self.delta(l, True) for l in range(1, self.numberoflevels())]
        if not quiet:
            print("deltas:", deltas)
        ll = [lcm([d.prong(e) for e in d.edges]) for d in deltas]
        if not quiet:
            print("lcms:", ll)
        st_basis = [sum([ll[l - 1] * M.basis()[i] for i, e in enumerate(self.edges)
                         if self.crosseslevel(e, self.internal_level_number(l))])
                    for l in range(1, self.numberoflevels())]
        S = M.submodule(st_basis)
        if not quiet:
            print("simple twist group:")
            print(S)
            print("Intersection:")
            print(K.intersection(E))
        # K.intersection(E) = Twist group (in ZZ^edges)
        tw_gr = K.intersection(E)
        if with_degree:
            return (S.index_in(tw_gr), tw_gr.index_in(E))
        else:
            return S.index_in(tw_gr)
