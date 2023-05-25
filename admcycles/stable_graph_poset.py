r"""
Poset of decorated graphs.

In the following module, we use the following terminology. A *pre-morphism* of
decorated graphs is a choice vertex_map between two decorated graphs that
preserve adjacencies. A *morphism* a morphism is a pre-morphism together with a
choice of lifts of the remaining edges

The function :func:`pre_morphism_lifts` from this module allows to reconstruct
the list of morphisms from a given pre-morphism.

Note that a morphism in the above sense does not specify which specific edge in
a multiedge goes since in a :class:`admcycles.decorated_graph.DecoratedGraph`
the multiedges are indistinguishable. This information is partially encoded in
the multiplicity available in
:class:`admcycles.decorated_graph.DecoratedGraphMorphism.multiplicity`.
"""


from collections import defaultdict
import itertools
import numbers

from sage.structure.sage_object import SageObject
from sage.libs.gap.libgap import libgap
from sage.sets.disjoint_set import DisjointSet_of_integers

from .decorated_graph import DecoratedGraph, DecoratedGraphMorphism, trivial_decorated_graph, _edge
from .integer_list import is_trivial_group, orbit_representatives, integer_lists_lex
from .moduli import MODULI_SM, MODULI_TL, MODULI_ST, get_moduli, num_edges_bound, _moduli_to_str


def vertex_merge_check(g1, g2, contracted_edge, vertex_map):
    assert g1.num_verts() == g2.num_verts() + 1
    h = DecoratedGraph(g2.num_verts(), mutable=True)
    for v in g1.vertices():
        h._genera[vertex_map[v]] += g1._genera[v]
        h._markings[vertex_map[v]] += g1._markings[v]
    for v in g2.vertices():
        h._markings[v].sort(reverse=True)
    for u, v, m in g1.edges():
        if (u, v) == contracted_edge:
            assert vertex_map[u] == vertex_map[v]
            h._loops[vertex_map[u]] += m - 1
        else:
            h.add_edge(vertex_map[u], vertex_map[v], m)
    assert h == g2


def loop_contraction_check(g1, g2, contracted_loop, vertex_map):
    assert g1.num_verts() == g2.num_verts()
    h = DecoratedGraph(g1.num_verts(), mutable=True)
    for v in g1.vertices():
        h._genera[vertex_map[v]] = g1._genera[v]
        h._markings[vertex_map[v]] = list(g1._markings[v])
    for u, v, m in g1.edges():
        h.add_edge(vertex_map[u], vertex_map[v], m)
    v = vertex_map[contracted_loop]
    assert h._loops[v]
    h._loops[v] -= 1
    h._genera[v] += 1
    assert h == g2


def loops_preimages(g1, g2, atom, v, edges, loops):
    r"""
    Helper for :func:`pre_morphism_lifts`.

    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.stable_graph_poset import loops_preimages
        sage: g1 = DecoratedGraph([0, 1, 0], [[], [], [1]], [(0, 2, 1), (1, 2, 1), (0, 0, 1)])
        sage: g2 = DecoratedGraph([1], [[1]], [(0, 0, 1)])
        sage: atom = [0, 1, 2]
        sage: v = 0
        sage: edges = [(0, 2, 0, 1), (1, 2, 0, 1)]
        sage: loops = [(0, 0, 1)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 0): 1}]

        sage: g1 = DecoratedGraph([0], [[]], [(0, 0, 2)])
        sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
        sage: atom = [0]
        sage: v = 0
        sage: edges = []
        sage: loops = [(0, 0, 2)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 0): 1}]

        sage: g1 = DecoratedGraph([0, 0, 0, 0, 0], [[], [], [], [], []], [(0, 1, 2), (0, 3, 1), (1, 4, 1), (2, 3, 1), (3, 4, 1), (2, 2, 1), (4, 4, 1)])
        sage: g2 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1), (1, 1, 2)])
        sage: atom = [0, 1, 3, 4]
        sage: v = 1
        sage: edges = [(0, 1, 0, 2), (0, 3, 0, 1), (1, 4, 0, 1), (3, 4, 0, 1)]
        sage: loops = [(4, 0, 1)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 1): 1, (3, 4): 1},
         {(0, 1): 1, (1, 4): 1},
         {(0, 1): 1, (0, 3): 1},
         {(0, 1): 2},
         {(3, 4): 1, (4, 4): 1},
         {(1, 4): 1, (4, 4): 1},
         {(0, 3): 1, (4, 4): 1},
         {(0, 1): 1, (4, 4): 1}]
    """
    assert list(atom) == sorted(atom)
    nl2 = g2._loops[v]
    if not nl2:
        if (all(m_low == 0 for u, v, m_low, m_high in edges) and
                all(m_low == 0 for v, m_low, m_high in loops)):
            yield {}
        return
    nv1 = len(atom)
    if nv1 == 1:
        if loops[0][1] <= nl2 <= loops[0][2]:
            yield {(atom[0], atom[0]): nl2}
        return

    edge_multiplicities = [m_high for u, v, m_low, m_high in edges]
    edge_lower_bounds = [m_low for u, v, m_low, m_high in edges]
    loop_multiplicities = [m_high for v, m_low, m_high in loops]
    loop_lower_bounds = [m_low for v, m_low, m_high in loops]
    ne1 = sum(edge_multiplicities)
    nl1 = sum(loop_multiplicities)
    assert nv1 - 1 <= ne1 + nl1 - nl2
    assert nl2 <= ne1 + nl1
    assert all(0 <= m_low <= m_high for _, _, m_low, m_high in edges)
    assert all(0 <= m_low <= m_high for _, m_low, m_high in loops)

    # iterate through the nl2-subsets of edges or loops whose complement
    # is connected. We contract a edges and b loops. These numbers must
    # satisfy
    #   a + b = ne1 + nl1 - nl2
    #   nv1 - 1 <= a <= ne1
    #   ne1 - a >= sum(edge_lower_bounds)
    #   0 <= b <= nl1 - sum(loop_lower_bounds)
    min_contracted_edges = max(nv1 - 1, ne1 - nl2 + sum(loop_lower_bounds))
    max_contracted_edges = min(ne1 - sum(edge_lower_bounds), ne1 + nl1 - nl2)
    assert min_contracted_edges >= 0
    assert max_contracted_edges >= 0
    for a in range(min_contracted_edges, max_contracted_edges + 1):
        b = ne1 + nl1 - nl2 - a
        if nv1 == 2:
            # optimize an easy case
            assert len(edge_multiplicities) == 1
            remaining_edges = [ne1 - a]
            remaining_edges = [((u, v), m) for (u, v, _, m0), m in zip(edges, remaining_edges) if m]
            for remaining_loops in integer_lists_lex(nl1 - b, nl1 - b, loop_lower_bounds, loop_multiplicities):
                remaining_loops = [((v, v), m) for (v, _, m0), m in zip(loops, remaining_loops) if m]
                yield dict(remaining_edges + remaining_loops)

        else:
            # in the general case, we simply drop the non-connected ones
            # TODO: it should not be too hard to implement a smarter iterator which
            # does not go via filtering
            # See https://gitlab.com/modulispaces/admcycles/-/issues/102
            for remaining_edges in integer_lists_lex(ne1 - a, ne1 - a, edge_lower_bounds, edge_multiplicities):
                # connexity check
                U = DisjointSet_of_integers(atom[-1] + 1)
                fusions = 0
                for (u, v, _, m0), m in zip(edges, remaining_edges):
                    if m != m0:
                        if U.find(u) != U.find(v):
                            fusions += 1
                            U.union(u, v)
                if fusions != len(atom) - 1:
                    continue
                remaining_edges = [((u, v), m) for (u, v, _, m0), m in zip(edges, remaining_edges) if m]
                for remaining_loops in integer_lists_lex(nl1 - b, nl1 - b, loop_lower_bounds, loop_multiplicities):
                    remaining_loops = [((v, v), m) for (v, _, m0), m in zip(loops, remaining_loops) if m]
                    yield dict(remaining_edges + remaining_loops)


def _check_vertex_map(g1, g2, vertex_map):
    for u, v, m in g1.edges():
        U = vertex_map[u]
        V = vertex_map[v]
        if U != V:
            assert g2.has_edge(U, V)

    vertex_partition = [[] for _ in range(g2.num_verts())]
    for i, j in enumerate(vertex_map):
        vertex_partition[j].append(i)

    for u2, v2, m2 in g2._graph.edges(sort=False):
        assert m2 == sum(g1._graph.edge_label(u1, v1)
                         for u1 in vertex_partition[u2]
                         for v1 in g1._graph.neighbor_iterator(u1)
                         if v1 in vertex_partition[v2])


def pre_morphism_lifts(g1, g2, vertex_map, forced_edges=None):
    r"""
    Return the list of edge preimages from the decorated graph ``g1``
    to the decorated graph ``g2`` with the the given pre-morphism ``vertex_map``.

    INPUT:

    g1, g2: decorated graphs

    vertex_map: tuple or list
      the mapping of the vertices of ``g1`` to the ones of ``g2``

    forced_edges: optional dictionary
      some edges in ``g1`` that are forced to be in the edge preimages
      of the morphism

    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.stable_graph_poset import pre_morphism_lifts

        sage: g1 = DecoratedGraph([0, 1, 0], [[], [], [1]], [(0, 2, 1), (1, 2, 1), (0, 0, 1)])
        sage: g2 = DecoratedGraph([1], [[1]], [(0, 0, 1)])
        sage: vertex_map = (0, 0, 0)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{(0, 0): {(0, 0): 1}}]

        sage: g1 = DecoratedGraph([0], [[]], [(0, 0, 2)])
        sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
        sage: vertex_map = (0,)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{(0, 0): {(0, 0): 1}}]

        sage: g1 = DecoratedGraph([0, 0], [[3, 2], [4, 1]], [(0, 1, 1)])
        sage: g2 = DecoratedGraph([0], [[4, 3, 2, 1]], [])
        sage: vertex_map = (0, 0)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{}]

        sage: g1 = DecoratedGraph([0, 0, 0, 0], [[], [], [], []], [(0, 0, 2), (1, 1, 1), (0, 1, 1), (1, 2, 1), (2, 3, 1), (2, 2, 1), (3, 3, 1)])
        sage: g2 = DecoratedGraph([2, 1], [[], []], [(0, 0, 1), (0, 1, 1), (1, 1, 1)])
        sage: vertex_map = (0, 0, 1, 1)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{(0, 0): {(1, 1): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(3, 3): 1}},
         {(0, 0): {(1, 1): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(2, 2): 1}},
         {(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(3, 3): 1}},
         {(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(2, 2): 1}}]
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 0): 1}))
        [{(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(3, 3): 1}},
         {(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(2, 2): 1}}]
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 0): 1, (2, 2): 1}))
        [{(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 1}, (1, 1): {(2, 2): 1}}]
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 0): 1, (1, 1): 1}))
        []

        sage: g1 = DecoratedGraph([0, 0, 0], [[], [2, 1], [3]], [(0, 2, 1), (1, 2, 1), (0, 0, 1)])
        sage: g2 = DecoratedGraph([0, 0], [[2, 1], [3]], [(0, 1, 1), (1, 1, 1)])
        sage: vertex_map = (1, 0, 1)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 2): 1, (1, 2): 1}))
        []

        sage: g1 = DecoratedGraph([0, 1], [[], []], [(0, 1, 1), (0, 0, 1)])
        sage: g2 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
        sage: vertex_map = (1, 0)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 0): 1}))
        []

        sage: g1 = DecoratedGraph([0, 0, 0], [[1], [2], [3]], [(0, 1, 1), (0, 2, 1), (1, 2, 1)])
        sage: g2 = DecoratedGraph([0, 0], [[2, 1], [3]], [(0, 1, 2)])
        sage: vertex_map = (0, 0, 1)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{(0, 1): {(0, 2): 1, (1, 2): 1}}]

        sage: g1 = DecoratedGraph([0, 0, 0], [[1], [2], [3]], [(0, 1, 1), (0, 2, 1), (1, 2, 1)])
        sage: g2 = DecoratedGraph([0], [[3, 2, 1]], [(0, 0, 1)])
        sage: vertex_map = (0, 0, 0)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map))
        [{(0, 0): {(1, 2): 1}}, {(0, 0): {(0, 2): 1}}, {(0, 0): {(0, 1): 1}}]

        sage: g = DecoratedGraph([0, 1], [[2, 1], [3]], [(0, 1, 1)])
        sage: vertex_map = (0, 1)
        sage: list(pre_morphism_lifts(g, g, vertex_map))
        [{(0, 1): {(0, 1): 1}}]
        sage: list(pre_morphism_lifts(g, g, vertex_map, {(0, 1): 0}))
        [{(0, 1): {(0, 1): 1}}]
        sage: list(pre_morphism_lifts(g, g, vertex_map, {(0, 1): 1}))
        [{(0, 1): {(0, 1): 1}}]

        sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
        sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
        sage: vertex_map = (0, 0)
        sage: list(pre_morphism_lifts(g1, g2, vertex_map, {(0, 1): 2}))
        [{(0, 0): {(0, 1): 2}}]
    """
    nv2 = g2.num_verts()
    if forced_edges is None:
        forced_edges = {}

    vertex_partition = [[] for _ in range(nv2)]
    for i, j in enumerate(vertex_map):
        vertex_partition[j].append(i)

    # preimages of edges which are not self-loops are trivial to find : they
    # are edges between the groups
    edge_preimages = defaultdict(dict)
    edges = [[] for _ in range(nv2)]  # edges in g1 for each atom
    loops = [[] for _ in range(nv2)]  # loops in g1 for each atom
    for u, v, m1 in g1.edges():
        U = vertex_map[u]
        V = vertex_map[v]
        if U == V:
            if u == v:
                loops[U].append((u, forced_edges.get((u, u), 0), m1))
            else:
                edges[U].append((u, v, forced_edges.get((u, v), 0), m1))
        else:
            edge_preimages[_edge(U, V)][(u, v)] = m1
            if (u, v) in forced_edges:
                forced_edges[u, v] = max(0, forced_edges[u, v] - m1)

    for u, v, m1 in g1.edges():
        if vertex_map[u] != vertex_map[v] and forced_edges.get((u, v)):
            return

    # To determine preimages of loops, we have much more work. In each vertex
    # partition, we need to contract a spanning subgraph
    for preimages_lists in itertools.product(*(loops_preimages(g1, g2, atom, v, edges[v], loops[v]) for v, atom in enumerate(vertex_partition))):
        answer = dict(edge_preimages)
        for v, data in enumerate(preimages_lists):
            if data:
                answer[(v, v)] = dict(data)
        yield answer


def generic_morphisms(g, g1, g2, vertex_map1, vertex_map2):
    r"""
    Iterate through the pairs ``(mor1, mor2)`` of morphisms from ``g``
    to respectively ``g1`` and ``g2`` so that the pre-images of the
    edges could cover the whole ``g``.

    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.stable_graph_poset import generic_morphisms
        sage: g = DecoratedGraph([0, 0, 0], [[1], [2], [3]], [(0, 1, 1), (0, 2, 1), (1, 2, 1)])
        sage: g1 = DecoratedGraph([0, 0], [[2, 1], [3]], [(0, 1, 2)])
        sage: g2 = DecoratedGraph([0], [[3, 2, 1]], [(0, 0, 1)])
        sage: vertex_map1 = (0, 0, 1)
        sage: vertex_map2 = (0, 0, 0)
        sage: len(list(generic_morphisms(g, g1, g2, vertex_map1, vertex_map2)))
        1

        sage: g = DecoratedGraph([0, 1], [[2, 1], [3]], [(0, 1, 1)])
        sage: vertex_map = (0, 1)
        sage: len(list(generic_morphisms(g, g, g, vertex_map, vertex_map)))
        1

        sage: g = DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
        sage: g1 = DecoratedGraph([1], [[]], [(0, 0, 1)])
        sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
        sage: vertex_map1 = (0, 0)
        sage: vertex_map2 = (0, 0)
        sage: len(list(generic_morphisms(g, g1, g2, vertex_map1, vertex_map2)))
        1

    """
    for edge_preimages1 in pre_morphism_lifts(g, g1, vertex_map1):
        forced_edges = {(u, v): m for (u, v, m) in g.edges(multiplicities=True)}
        for preimages in edge_preimages1.values():
            for edge, m in preimages.items():
                forced_edges[edge] -= m
        assert all(m >= 0 for m in forced_edges.values())
        for edge_preimages2 in pre_morphism_lifts(g, g2, vertex_map2, forced_edges):
            yield (edge_preimages1, edge_preimages2)


class StableGraphPoset(SageObject):
    r"""
    Poset of stable graphs of given genus and markings.
    """
    def __init__(self, g, markings):
        self._g = g
        if isinstance(markings, numbers.Integral):
            markings = list(range(markings, 0, -1))
        else:
            markings = sorted(markings, reverse=True)
        self._markings = markings
        self._n = len(markings)

        # Vertices are integers
        g0 = trivial_decorated_graph(g, markings)
        # list of stable graphs
        self._graphs = [g0]
        # inverse lookup of _graphs
        self._graph_indices = {g0: 0}

        # TODO: if optimization is needed, instead of lists of tuples we should
        # rather use contiguous memory here
        # lists of (j, u, v, relabel) for each graph
        self._edge_contractions = [[]]
        # list of lists of (j, v, relabel)
        self._loop_contractions = [[]]
        # list of lists of (j, poset_edge_index)
        self._edge_degenerations = [[]]
        # list of lists of (j, poset_edge_index)
        self._loop_degenerations = [[]]

        # list of graph indices so that _by_rank_and_moduli[r][moduli] is
        # the list of rank r graphs with the given moduli (there are 5 of them)
        self._by_rank_and_moduli = [[[0], [], [], [], []]]
        self._by_rank_and_moduli.extend([[]] for _ in range(3 * self._g - 3 + self._n))
        # list of number of edges for each graph
        self._ranks = [0]
        # list of moduli for each graph
        self._moduli = [MODULI_SM]

    def _repr_(self):
        return "StableGraphPoset({}, {})".format(self._g, self._markings)

    def _update(self, r, moduli=MODULI_ST):
        r"""
        Update the datastructure up to level ``r`` (included) and ``moduli`` (included).
        """
        if len(self._by_rank_and_moduli[r]) > moduli:
            return

        for s in range(1, min(3 * self._g - 3 + self._n, r) + 1):
            for m in range(len(self._by_rank_and_moduli[s]), moduli + 1):
                assert len(self._by_rank_and_moduli[s]) == m
                self._by_rank_and_moduli[s].append([])

                # generate stable graphs with given moduli m from the previous levels
                for mm in range(m + 1):
                    for i in self._by_rank_and_moduli[s - 1][mm]:
                        g = self._graphs[i]
                        for h in g.canonical_degenerations(current_moduli=mm, target_moduli=m):
                            h = h.canonical_label()
                            if h in self._graph_indices:
                                raise RuntimeError('s = {}, m = {}, mm = {}, g = {}, h = {}'.format(s, _moduli_to_str[m], _moduli_to_str[mm], g, h))
                            self._graph_indices[h] = len(self._graphs)
                            self._by_rank_and_moduli[s][m].append(len(self._graphs))
                            self._graphs.append(h)
                            self._ranks.append(s)
                            self._moduli.append(m)
                            self._edge_contractions.append([])
                            self._loop_contractions.append([])
                            self._edge_degenerations.append([])
                            self._loop_degenerations.append([])

                for i in self._by_rank_and_moduli[s][m]:
                    g = self._graphs[i]
                    nv = g.num_verts()

                    # build the list of edge contractions
                    for u, v in g._graph.edges(labels=False, sort=False):
                        gg = g.copy(mutable=True)
                        gg.contract_edge(u, v)
                        relabel1 = list(range(v)) + [u] + list(range(v, nv - 1))
                        ggg, relabel2 = gg.canonical_label(certificate=True)
                        j = self._graph_indices[ggg]
                        relabel = tuple(relabel2[w] for w in relabel1)
                        self._edge_degenerations[j].append((i, len(self._edge_contractions[i])))
                        self._edge_contractions[i].append((j, u, v, relabel))

                    # build the list of loop contractions
                    for v, l in enumerate(g._loops):
                        if l:
                            gg = g.copy(mutable=True)
                            gg.contract_edge(v, v)
                            ggg, relabel = gg.canonical_label(certificate=True)
                            j = self._graph_indices[ggg]
                            self._loop_degenerations[j].append((i, len(self._loop_degenerations[i])))
                            self._loop_contractions[i].append((j, v, relabel))

    def identify(self, g):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.stable_graph_poset import StableGraphPoset

            sage: P = StableGraphPoset(2, 2)
            sage: g = DecoratedGraph([2], [[2, 1]])
            sage: P.identify(g)
            (0, (0,))

            sage: P = StableGraphPoset(2, 2)
            sage: g = DecoratedGraph([1, 1], [[1], [2]], [(0, 1, 1)])
            sage: P.identify(g)
            (2, (0, 1))
            sage: g = DecoratedGraph([1, 1], [[2], [1]], [(0, 1, 1)])
            sage: P.identify(g)
            (2, (1, 0))
        """
        ne = g.num_edges()
        mod = g.moduli()
        self._update(ne, mod)
        can, relabel = g.canonical_label(certificate=True)
        try:
            i = self._graph_indices[can]
        except KeyError:
            raise ValueError('invalid graph: g={} in {}'.format(g, self))
        return (i, relabel)

    def __len__(self):
        return 3 * self._g - 3 + self._n

    def __getitem__(self, arg):
        r"""
        Return the list of canonical representatives of stable graphs with ``r`` edges.

        EXAMPLES::

            sage: from admcycles.stable_graph_poset import StableGraphPoset
            sage: P = StableGraphPoset(2, 2)
            sage: P[1]
            [DecoratedGraph([2, 0], [[], [2, 1]], [(0, 1, 1)]),
             DecoratedGraph([1, 1], [[1], [2]], [(0, 1, 1)]),
             DecoratedGraph([1, 1], [[], [2, 1]], [(0, 1, 1)]),
             DecoratedGraph([1], [[2, 1]], [(0, 0, 1)])]
            sage: P[1, 'rational_tails']
            [DecoratedGraph([2, 0], [[], [2, 1]], [(0, 1, 1)])]
            sage: P[2, 'compact_type']
            [DecoratedGraph([1, 0, 1], [[], [1], [2]], [(0, 1, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [], [2, 1]], [(0, 1, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [1], [2]], [(0, 2, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [], [2, 1]], [(0, 2, 1), (1, 2, 1)])]
            sage: P[2, 'tree_like']
            [DecoratedGraph([1, 0, 1], [[], [1], [2]], [(0, 1, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [], [2, 1]], [(0, 1, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [1], [2]], [(0, 2, 1), (1, 2, 1)]),
             DecoratedGraph([1, 1, 0], [[], [], [2, 1]], [(0, 2, 1), (1, 2, 1)]),
             DecoratedGraph([1, 0], [[1], [2]], [(0, 1, 1), (1, 1, 1)]),
             DecoratedGraph([1, 0], [[], [2, 1]], [(0, 1, 1), (1, 1, 1)]),
             DecoratedGraph([0], [[2, 1]], [(0, 0, 2)]),
             DecoratedGraph([0, 1], [[1], [2]], [(0, 1, 1), (0, 0, 1)]),
             DecoratedGraph([1, 0], [[], [2, 1]], [(0, 1, 1), (0, 0, 1)]),
             DecoratedGraph([0, 1], [[], [2, 1]], [(0, 1, 1), (0, 0, 1)])]

        TESTS::

            sage: from admcycles.decorated_graph import stable_graphs
            sage: P = StableGraphPoset(2, [1] * 4)
            sage: assert set(P[2, 'rational_tails']) == set(g.canonical_label() for g in stable_graphs(2, [1] * 4, rmax=2, moduli='rational_tails')[-1])
            sage: assert set(P[2, 'compact_type']) == set(g.canonical_label() for g in stable_graphs(2, [1] * 4, rmax=2, moduli='compact_type')[-1])
            sage: assert set(P[2, 'tree_like']) == set(g.canonical_label() for g in stable_graphs(2, [1] * 4, rmax=2, moduli='tree_like')[-1])
        """
        if isinstance(arg, numbers.Integral):
            r = int(arg)
            moduli = MODULI_ST
        elif isinstance(arg, tuple) and len(arg) == 2 and isinstance(arg[0], numbers.Integral):
            r = int(arg[0])
            moduli = get_moduli(arg[1])
        if r < 0:
            raise IndexError('index must be positive')
        if r > num_edges_bound(self._g, self._n, moduli):
            return []
        self._update(r, moduli)
        return [self._graphs[i] for m in range(moduli + 1) for i in self._by_rank_and_moduli[r][m]]

    def num_verts(self, r=None, moduli=None):
        r"""
        Return the number of stable graphs in this poset.

        If ``r`` is provided, only give the number of stable graphs with ``r``
        edges.

        EXAMPLES::

            sage: from admcycles.stable_graph_poset import StableGraphPoset
            sage: for g, n in [(0, 4), (1, 1), (0, 5), (1, 2), (0, 6), (1, 3), (2, 0), (2, 1), (2, 2)]:
            ....:      P = StableGraphPoset(g, n)
            ....:      print(g, n, P.num_verts())
            ....:      for moduli in range(5):
            ....:          print(' ', P.num_verts(moduli=moduli), [P.num_verts(r, moduli) for r in range(3 * g - 3 + n + 1)])
            0 4 4
              1 [1, 0]
              4 [1, 3]
              4 [1, 3]
              4 [1, 3]
              4 [1, 3]
            1 1 2
              1 [1, 0]
              1 [1, 0]
              1 [1, 0]
              2 [1, 1]
              2 [1, 1]
            0 5 26
              1 [1, 0, 0]
              26 [1, 10, 15]
              26 [1, 10, 15]
              26 [1, 10, 15]
              26 [1, 10, 15]
            1 2 5
              1 [1, 0, 0]
              2 [1, 1, 0]
              2 [1, 1, 0]
              4 [1, 2, 1]
              5 [1, 2, 2]
            0 6 236
              1 [1, 0, 0, 0]
              236 [1, 25, 105, 105]
              236 [1, 25, 105, 105]
              236 [1, 25, 105, 105]
              236 [1, 25, 105, 105]
            1 3 23
              1 [1, 0, 0, 0]
              8 [1, 4, 3, 0]
              8 [1, 4, 3, 0]
              16 [1, 5, 7, 3]
              23 [1, 5, 10, 7]
            2 0 7
              1 [1, 0, 0, 0]
              1 [1, 0, 0, 0]
              2 [1, 1, 0, 0]
              6 [1, 2, 2, 1]
              7 [1, 2, 2, 2]
            2 1 16
              1 [1, 0, 0, 0, 0]
              1 [1, 0, 0, 0, 0]
              3 [1, 1, 1, 0, 0]
              10 [1, 2, 4, 2, 1]
              16 [1, 2, 5, 5, 3]
            2 2 75
              1 [1, 0, 0, 0, 0, 0]
              2 [1, 1, 0, 0, 0, 0]
              10 [1, 3, 4, 2, 0, 0]
              36 [1, 4, 10, 12, 7, 2]
              75 [1, 4, 13, 24, 23, 10]
        """
        if moduli is None:
            moduli = MODULI_ST
        if r is None:
            return sum(len(self[r, moduli]) for r in range(3 * self._g - 3 + self._n + 1))
        return len(self[r, moduli])

    def morphisms(self, g1, g2):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.stable_graph_poset import StableGraphPoset

            sage: P = StableGraphPoset(0, 4)
            sage: g1 = DecoratedGraph([0, 0], [[3, 2], [4, 1]], [(0, 1, 1)])
            sage: g2 = DecoratedGraph([0], [[4, 3, 2, 1]], [])
            sage: list(P.morphisms(g1, g2))
            [DecoratedGraphMorphism(
                 domain=DecoratedGraph([0, 0], [[3, 2], [4, 1]], [(0, 1, 1)]),
                 codomain=DecoratedGraph([0], [[4, 3, 2, 1]], []),
                 vertex_images=(0, 0),
                 edge_preimages={})]

            sage: P = StableGraphPoset(2, 0)
            sage: g1 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
            sage: list(P.morphisms(g1, g2))
            [DecoratedGraphMorphism(
                 domain=DecoratedGraph([0], [[]], [(0, 0, 2)]),
                 codomain=DecoratedGraph([1], [[]], [(0, 0, 1)]),
                 vertex_images=(0,),
                 edge_preimages={(0, 0): {(0, 0): 1}})]

            sage: P = StableGraphPoset(2, [1])
            sage: g1 = DecoratedGraph([0, 1, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1)])
            sage: g2 = DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)])
            sage: list(P.morphisms(g1, g2))
            [DecoratedGraphMorphism(
                 domain=DecoratedGraph([0, 1, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1)]),
                 codomain=DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)]),
                 vertex_images=(1, 0, 2),
                 edge_preimages={(0, 1): {(0, 1): 1}, (1, 2): {(0, 2): 1}}),
             DecoratedGraphMorphism(
                 domain=DecoratedGraph([0, 1, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1)]),
                 codomain=DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)]),
                 vertex_images=(1, 2, 0),
                 edge_preimages={(0, 1): {(0, 2): 1}, (1, 2): {(0, 1): 1}})]

            sage: g1 = DecoratedGraph([0, 0, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1), (1, 1, 1)])
            sage: g2 = DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)])
            sage: len(list(P.morphisms(g1, g2)))
            2
        """
        for vertex_map in self.pre_morphisms(g1, g2):
            for edge_preimages in pre_morphism_lifts(g1, g2, vertex_map):
                yield DecoratedGraphMorphism(g1, g2, vertex_map, edge_preimages, check=False)

    # TODO: handle a max on the number of edges to look for
    def _pre_morphisms(self, i1, i2, relabel1=None):
        r"""
        Return the list of pre-morphisms between the graphs of indices ``i1``
        and ``i2``.
        """
        g1 = self._graphs[i1]
        g2 = self._graphs[i2]
        ne1 = self._ranks[i1]
        ne2 = self._ranks[i2]

        edge_diff = ne1 - ne2
        if edge_diff < 0:
            return []

        nv1 = g1.num_verts()
        nv2 = g2.num_verts()
        vertex_diff = nv1 - nv2
        if vertex_diff < 0 or vertex_diff > edge_diff:
            return []

        genus1 = sum(g1._genera)
        genus2 = sum(g2._genera)

        num_loop_contractions = ne1 - ne2 - vertex_diff
        if genus2 != genus1 + num_loop_contractions:
            return []

        nl2 = g2.num_loops()

        if edge_diff == 0:
            if i1 == i2:
                if relabel1 is None:
                    relabel1 = tuple(range(nv1))
                return [tuple(p(v) for v in relabel1) for p in g2.automorphism_group()]
            else:
                return []

        # perform a breadth first search in the poset
        # TODO: this is a big waste if g2 has few edges as we run through
        #       2^g1.num_edges() intermediate steps to obtain in the end
        #       binomial(g1.num_edges(), g2.num_edges()) morphisms.
        mod1 = self._moduli[i1]
        mod2 = self._moduli[i2]
        assert mod2 <= mod1
        self._update(ne1, self._moduli[i1])

        front = defaultdict(set)
        new_front = defaultdict(set)

        # perform vertex_diff many vertex merges
        if relabel1 is None:
            relabel1 = tuple(range(nv1))
        front[i1].add(relabel1)
        for ne in range(ne1, ne1 - vertex_diff, -1):
            for i, morphisms in front.items():
                for j, _, _, vertex_map in self._edge_contractions[i]:
                    for morphism in morphisms:
                        new_front[j].add(tuple(vertex_map[v] for v in morphism))
            front, new_front = new_front, front
            new_front.clear()

        for i in list(front):
            if self._graphs[i].num_loops() != nl2 + edge_diff - vertex_diff:
                front.pop(i)

        # perform the remaining loop contractions
        for ne in range(ne1 - vertex_diff, ne2, -1):
            for i, morphisms in front.items():
                for j, _, vertex_map in self._loop_contractions[i]:
                    for morphism in morphisms:
                        new_front[j].add(tuple(vertex_map[v] for v in morphism))
            front, new_front = new_front, front
            new_front.clear()

        # now compose with the inverse relabelling of can2 if needed and possily
        # some automorphisms
        if i2 not in front:
            return []

        aut = g2.automorphism_group()
        if is_trivial_group(aut):
            return list(front[i2])
        else:
            # TODO: do something less stupid
            answer = set()
            for morphism in front[i2]:
                for p in aut.iteration(algorithm="BFS"):
                    answer.add(tuple(p(v) for v in morphism))
            return list(answer)

    def pre_morphisms(self, g1, g2, canonical=False):
        r"""
        Return the list of pre-morphisms from ``g1`` to ``g2``.

        The graphs ``g1`` and ``g2`` are required to have the correct genus
        and markings. However, they need not be in canonical forms.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.stable_graph_poset import StableGraphPoset

            sage: P = StableGraphPoset(2, 0)
            sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 0, 1), (0, 1, 1), (1, 1, 1)])
            sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: P.pre_morphisms(g1, g2)
            [(0, 0)]
            sage: g1 = DecoratedGraph([0, 1], [[], []], [(0, 1, 1), (0, 0, 1)])
            sage: g2 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: P.pre_morphisms(g1, g2)
            [(0, 1), (1, 0)]
            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: P.pre_morphisms(g, g)
            [(0, 1), (1, 0)]

            sage: P = StableGraphPoset(2, [1])
            sage: g1 = DecoratedGraph([0, 1, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1)])
            sage: g2 = DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)])
            sage: P.pre_morphisms(g1, g2)
            [(1, 0, 2), (1, 2, 0)]
        """
        if not isinstance(g1, DecoratedGraph) or not isinstance(g2, DecoratedGraph) or g1.is_mutable() or g2.is_mutable():
            raise TypeError('g1 and g2 must be immutable decorated graphs')
        if not (g1.genus() == g2.genus() == self._g and g1.num_markings() == g2.num_markings() == self._n):
            raise ValueError('g1 and g2 must have the same genus and markings as in the poset')

        ne1 = g1.num_edges()
        nv1 = g1.num_verts()
        mod1 = g1.moduli()
        ne2 = g2.num_edges()
        nv2 = g2.num_verts()
        mod2 = g2.moduli()
        if ne1 < ne2 or mod1 < mod2 or nv2 > nv1:
            return []
        self._update(ne1, mod1)
        can1, relabel1 = g1.canonical_label(certificate=True)
        can2, relabel2 = g2.canonical_label(certificate=True)
        i1 = self._graph_indices[can1]
        i2 = self._graph_indices[can2]

        ans = self._pre_morphisms(i1, i2, relabel1)
        if not ans:
            return []
        relabel2_inverse = [None] * len(relabel2)
        for i, j in enumerate(relabel2):
            relabel2_inverse[j] = i
        return [tuple(relabel2_inverse[v] for v in morphism) for morphism in ans]

    def generic_common_degenerations(self, g1, g2, moduli=MODULI_ST, modiso=False, canonical=False, group_by_domain=False):
        r"""
        Iterate through the generic common degenerations of the decorated
        graphs ``g1`` and ``g2``.

        OUTPUT:

        a list of triples ``(mor1, mor2)`` where ``mor1`` and ``mor2`` are morphisms
        with the same domain and codomains respectively ``g1`` and ``g2``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.stable_graph_poset import StableGraphPoset

            sage: P = StableGraphPoset(0, 5)
            sage: g1 = DecoratedGraph([0, 0], [[1, 2], [3, 4, 5]], [(0, 1, 1)])
            sage: g2 = DecoratedGraph([0, 0], [[1, 2, 3], [4, 5]], [(0, 1, 1)])
            sage: len(list(P.generic_common_degenerations(g1, g2)))
            1
            sage: h1 = g1.relabel((1, 0))
            sage: len(list(P.generic_common_degenerations(h1, g2)))
            1

            sage: P = StableGraphPoset(1, 1)
            sage: g1 = DecoratedGraph([1], [[1]], [])
            sage: g2 = DecoratedGraph([0], [[1]], [(0, 0, 1)])
            sage: list(P.generic_common_degenerations(g1, g2))
            [(DecoratedGraphMorphism(
                  domain=DecoratedGraph([0], [[1]], [(0, 0, 1)]),
                  codomain=DecoratedGraph([1], [[1]], []),
                  vertex_images=(0,),
                  edge_preimages={}),
              DecoratedGraphMorphism(
                  domain=DecoratedGraph([0], [[1]], [(0, 0, 1)]),
                  codomain=DecoratedGraph([0], [[1]], [(0, 0, 1)]),
                  vertex_images=(0,),
                  edge_preimages={(0, 0): {(0, 0): 1}}))]

            sage: P = StableGraphPoset(1, 3)
            sage: g1 = DecoratedGraph([0], [[3, 2, 1]], [(0, 0, 1)])
            sage: g2 = DecoratedGraph([0, 0], [[1, 2], [3]], [(0, 1, 1), (1, 1, 1)])
            sage: len(list(P.generic_common_degenerations(g1, g2)))
            2
            sage: from admcycles.moduli import MODULI_TL
            sage: len(list(P.generic_common_degenerations(g1, g2, MODULI_TL)))
            1

            sage: P = StableGraphPoset(2, 0)
            sage: g = DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
            sage: sum(1 for _ in P.generic_common_degenerations(g, g))
            4
            sage: sum(1 for _ in P.generic_common_degenerations(g, g, modiso=True))
            2
            sage: for h, morphisms in P.generic_common_degenerations(g, g, group_by_domain=True):
            ....:     print(h)
            ....:     print(len(list(morphisms)))
            DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
            4

            sage: g1 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: for g, morphisms in P.generic_common_degenerations(g1, g2, group_by_domain=True):
            ....:     print(g)
            ....:     print(len(list(morphisms)))
            DecoratedGraph([0, 0], [[], []], [(0, 1, 1), (0, 0, 1), (1, 1, 1)])
            2

            sage: g1 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: g2 = DecoratedGraph([0, 0], [[], []], [(0, 1, 1), (0, 0, 1), (1, 1, 1)])
            sage: for h, morphisms in P.generic_common_degenerations(g1, g2, group_by_domain=True):
            ....:     print(h)
            ....:     print(len(list(morphisms)))
            DecoratedGraph([0, 0], [[], []], [(0, 1, 1), (0, 0, 1), (1, 1, 1)])
            4

            sage: P = StableGraphPoset(1, 2)
            sage: g1 = DecoratedGraph([0, 0], [[2, 1], []], [(0, 1, 1), (1, 1, 1)])
            sage: g2 = DecoratedGraph([1], [[2, 1]], [])
            sage: len(list(P.generic_common_degenerations(g1, g2)))
            1

            sage: P21 = StableGraphPoset(2, 1)
            sage: g1 = DecoratedGraph([1, 1], [[], [1]], [(0, 1, 1)])
            sage: len(list(P21.generic_common_degenerations(g1, g1)))
            3
        """
        r1 = g1.num_edges()
        r2 = g2.num_edges()
        if not r1:
            # avoid generating a big list of graphs
            mor1 = g2.trivial_morphism(codomain=g1, check=False)
            mor2 = g2.identity_morphism()
            if group_by_domain:
                yield (g2, [(mor1, mor2)])
            else:
                yield (mor1, mor2)
            return
        if not r2:
            # avoid generating a big list of graphs
            mor1 = g1.identity_morphism()
            mor2 = g1.trivial_morphism(codomain=g2, check=False)
            if group_by_domain:
                yield (g1, [(mor1, mor2)])
            else:
                yield (mor1, mor2)
            return

        dim = 3 * self._g - 3 + self._n
        # avoid expensive group stuff when not needed
        modiso = modiso and (g1.num_verts() != 1 or g2.num_verts() != 1)

        moduli_g1_g2 = max(g1.moduli(), g2.moduli())
        if moduli_g1_g2 == MODULI_TL:
            # NOTE: MODULI_TL is not stable under common degenerations
            moduli_g1_g2 = MODULI_ST
        if moduli is not None:
            moduli = min(moduli_g1_g2, moduli)
        else:
            moduli = moduli_g1_g2

        self._update(min(r1 + r2, dim), moduli)
        h1, relabel1 = g1.canonical_label(certificate=True)
        h2, relabel2 = g2.canonical_label(certificate=True)
        relabel1_inv = [None] * len(relabel1)
        for i, j in enumerate(relabel1):
            relabel1_inv[j] = i
        relabel2_inv = [None] * len(relabel2)
        for i, j in enumerate(relabel2):
            relabel2_inv[j] = i
        i1 = self._graph_indices[h1]
        i2 = self._graph_indices[h2]

        # TODO: what to do with the vertex map
        vertex_maps1 = [tuple(relabel1_inv[v] for v in vertex_map1) for vertex_map1 in vertex_maps1]
        vertex_maps2 = [tuple(relabel2_inv[v] for v in vertex_map2) for vertex_map2 in vertex_maps2]
        rmax = 3 * self._g - 3 + self._n
        for i, all_pairs in self._generic_common_degenerations(i1, i2, rmax, modiso):
            # TODO
            raise NotImplementedError

    def _generic_common_degenerations(self, i1, i2, rmax, moduli, modiso, return_sizes=False):
        g1 = self._graphs[i1]
        g2 = self._graphs[i2]
        r1 = self._ranks[i1]
        r2 = self._ranks[i2]
        moduli_g1_g2 = max(self._moduli[i1], self._moduli[i2])
        if moduli_g1_g2 == MODULI_TL:
            # NOTE: MODULI_TL is not stable under common degenerations
            moduli_g1_g2 = MODULI_ST
        if moduli is not None:
            moduli = min(moduli_g1_g2, moduli)
        else:
            moduli = moduli_g1_g2

        if not i1:
            # avoid generating a big list of graphs
            mor1 = g2.trivial_morphism(codomain=g1, check=False)
            mor2 = g2.identity_morphism()
            yield (i2, g2, [((mor1, mor2), 1)]) if return_sizes else (i2, g2, [(mor1, mor2)])
            return
        if not r2:
            # avoid generating a big list of graphs
            mor1 = g1.identity_morphism()
            mor2 = g1.trivial_morphism(codomain=g2, check=False)
            yield (i1, g1, [((mor1, mor2), 1)]) if return_sizes else (i1, g1, [((mor1, mor2), 1)])
            return

        def descendants(indices, moduli):
            s = set(j for i in indices for j, _ in self._edge_degenerations[i] if self._moduli[j] <= moduli)
            s.update(j for i in indices for j, _ in self._loop_degenerations[i] if self._moduli[j] <= moduli)
            return s

        if not r1:
            descendants1 = descendants2 = set([i2])
        elif not r2:
            descendants1 = descendants2 = set([i1])
        else:
            descendants1 = set([i1])
            descendants2 = set([i2])
            for r in range(r1, r2):
                descendants1 = descendants(descendants1, moduli)
            for r in range(r2, r1):
                descendants2 = descendants(descendants2, moduli)

        # NOTE: we can restrict the search to the descendants that correspond
        # to morphisms where the preimages of mor1 and mor2 intersect
        for r in range(max(r1, r2), min(r1 + r2, rmax) + 1):
            for i in descendants1.intersection(descendants2):
                h = self._graphs[i]
                nv = h.num_verts()
                all_pairs = []
                vertex_maps1 = self._pre_morphisms(i, i1, tuple(range(nv)))
                vertex_maps2 = self._pre_morphisms(i, i2, tuple(range(nv)))

                if not vertex_maps1 or not vertex_maps2:
                    continue

                h = self._graphs[i]

                # TODO: it is very naive to pick a complete product here
                vertex_maps = itertools.product(vertex_maps1, vertex_maps2)
                if modiso:
                    aut = h.automorphism_group()

                    def action(x, g):
                        return (tuple(g._act_on_list_on_position(list(x[0]))),
                                tuple(g._act_on_list_on_position(list(x[1]))))

                    vertex_maps = orbit_representatives(aut, vertex_maps, action, return_sizes=True)
                else:
                    vertex_maps = [(m, 1) for m in vertex_maps]

                # TODO: we might have stabilizer of the g1 and g2 vertex partitions
                # of g. In that situation, some morphisms could be identified
                # now we look for generic (g1, g2)-morphisms that is, the union
                # of the pre-images of the edges of g1 and g2 cover g
                for (vertex_map1, vertex_map2), vertex_map_orbit_size in vertex_maps:
                    morphism_pairs = [(DecoratedGraphMorphism(h, g1, vertex_map1, edge_preimages1, check=False),
                                       DecoratedGraphMorphism(h, g2, vertex_map2, edge_preimages2, check=False))
                                      for edge_preimages1, edge_preimages2 in generic_morphisms(h, g1, g2, vertex_map1, vertex_map2)]
                    if not morphism_pairs:
                        continue

                    if modiso:
                        if not is_trivial_group(aut):
                            partition1 = [[] for _ in range(g1.num_verts())]
                            for v, vi in enumerate(vertex_map1):
                                partition1[vi].append(aut._domain_to_gap[v])
                            stab1 = libgap.Stabilizer(aut, partition1, libgap.OnTuplesSets)
                            partition2 = [[] for _ in range(g2.num_verts())]
                            for v, vi in enumerate(vertex_map2):
                                partition2[vi].append(aut._domain_to_gap[v])
                            stab2 = libgap.Stabilizer(aut, partition2, libgap.OnTuplesSets)
                            stab = aut.subgroup(gap_group=libgap.Intersection(stab1, stab2))
                        else:
                            stab = aut

                        def action(x, g):
                            return (x[0].domain_automorphism_action(g),
                                    x[1].domain_automorphism_action(g))

                        morphism_pairs = [(x, vertex_map_orbit_size * orbit_size) for x, orbit_size in orbit_representatives(stab, morphism_pairs, action, return_sizes=True)]
                        if not return_sizes:
                            morphism_pairs = [x for x in morphism_pairs]

                    all_pairs.extend(morphism_pairs)

                if all_pairs:
                    yield (i, h, all_pairs)

            if r < r1 + r2:
                # prepare for next round
                descendants1 = descendants(descendants1, moduli)
                descendants2 = descendants(descendants2, moduli)
