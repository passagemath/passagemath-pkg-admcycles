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
from sage.combinat.integer_lists.invlex import IntegerListsLex

from .decorated_graph import DecoratedGraph, DecoratedGraphMorphism, trivial_decorated_graph
from .vectors_mod_perm_group import is_trivial_group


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
    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.stable_graph_poset import loops_preimages
        sage: g1 = DecoratedGraph([0, 1, 0], [[], [], [1]], [(0, 2, 1), (1, 2, 1), (0, 0, 1)])
        sage: g2 = DecoratedGraph([1], [[1]], [(0, 0, 1)])
        sage: atom = [0, 1, 2]
        sage: v = 0
        sage: edges = [(0, 2, 1), (1, 2, 1)]
        sage: loops = [(0, 1)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 0): 1}]

        sage: g1 = DecoratedGraph([0], [[]], [(0, 0, 2)])
        sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
        sage: atom = [0]
        sage: v = 0
        sage: edges = []
        sage: loops = [(0, 2)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 0): 1}]

        sage: g1 = DecoratedGraph([0, 0, 0, 0, 0], [[], [], [], [], []], [(0, 1, 2), (0, 3, 1), (1, 4, 1), (2, 3, 1), (3, 4, 1), (2, 2, 1), (4, 4, 1)])
        sage: g2 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1), (1, 1, 2)])
        sage: atom = [0, 1, 3, 4]
        sage: v = 1
        sage: edges = [(0, 1, 2), (0, 3, 1), (1, 4, 1), (3, 4, 1)]
        sage: loops = [(4, 1)]
        sage: list(loops_preimages(g1, g2, atom, v, edges, loops))
        [{(0, 1): 2},
         {(0, 1): 1, (0, 3): 1},
         {(0, 1): 1, (1, 4): 1},
         {(0, 1): 1, (3, 4): 1},
         {(0, 1): 1, (4, 4): 1},
         {(0, 3): 1, (4, 4): 1},
         {(1, 4): 1, (4, 4): 1},
         {(3, 4): 1, (4, 4): 1}]
    """
    nl2 = g2._loops[v]
    if not nl2:
        yield {}
        return
    nv1 = len(atom)
    if nv1 == 1:
        yield {(atom[0], atom[0]): nl2}
        return

    edge_multiplicities = [m for u, v, m in edges]
    loop_multiplicities = [m for v, m in loops]
    ne1 = sum(edge_multiplicities)
    nl1 = sum(loop_multiplicities)
    assert nv1 - 1 <= ne1 + nl1 - nl2
    assert nl2 <= ne1 + nl1

    # iterate through the nl2-subsets of edges or loops whose complement
    # is connected. We contract a edge and b loops. These numbers must
    # satisfy
    # a + b = ne1 + nl1 - nl2
    # nv1 - 1 <= a <= ne1
    # 0 <= b <= nl1 (or equivalently ne1 - nl2 <= a <= ne1 + nl1 - nl2)
    min_contracted_edges = max(nv1 - 1, ne1 - nl2)
    max_contracted_edges = min(ne1, ne1 + nl1 - nl2)
    for a in range(min_contracted_edges, max_contracted_edges + 1):
        b = ne1 + nl1 - nl2 - a

        if nv1 == 2:
            # optimize an easy case
            assert len(edge_multiplicities) == 1
            remaining_edges = [ne1 - a]
            remaining_edges = [((u, v), m) for (u, v, m0), m in zip(edges, remaining_edges) if m]
            for remaining_loops in IntegerListsLex(nl1 - b, length=len(loop_multiplicities), ceiling=loop_multiplicities, element_constructor=list):
                remaining_loops = [((v, v), m) for (v, m0), m in zip(loops, remaining_loops) if m]
                yield dict(remaining_edges + remaining_loops)

        else:
            # in the general case, we rely on Graph.is_connected()
            for remaining_edges in IntegerListsLex(ne1 - a, length=len(edge_multiplicities), ceiling=edge_multiplicities, element_constructor=list):
                s1 = g1._graph.subgraph(vertices=atom, edges=[(u, v) for (u, v, m0), m in zip(edges, remaining_edges) if m != m0])
                if not s1.is_connected():
                    continue
                remaining_edges = [((u, v), m) for (u, v, m0), m in zip(edges, remaining_edges) if m]
                for remaining_loops in IntegerListsLex(nl1 - b, length=len(loop_multiplicities), ceiling=loop_multiplicities, element_constructor=list):
                    remaining_loops = [((v, v), m) for (v, m0), m in zip(loops, remaining_loops) if m]
                    yield dict(remaining_edges + remaining_loops)


def pre_morphism_lifts(g1, g2, vertex_map):
    r"""
    Return the list of morphisms from the decorated graph ``g1``
    to the decorated graph ``g2`` with the the given pre-morphism ``vertex_map``.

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
    """
    nv2 = g2.num_verts()

    vertex_partition = [[] for _ in range(nv2)]
    for i, j in enumerate(vertex_map):
        vertex_partition[j].append(i)

    # preimages of edges which are not self-loops are trivial
    # to find : they are edges between the groups

    edge_preimages = defaultdict(dict)
    edges = [[] for _ in range(nv2)]  # edges in g1 for each atom
    loops = [[] for _ in range(nv2)]  # loops in g1 for each atom
    for u, v, m in g1.edges():
        U = vertex_map[u]
        V = vertex_map[v]
        if U == V:
            if u == v:
                loops[U].append((u, m))
            else:
                edges[U].append((u, v, m))
        else:
            if U > V:
                U, V = V, U
            edge_preimages[(U, V)][(u, v)] = m

    # To determine preimages of loops, we have much more
    # work. In each vertex partition, we need to contract
    # a spanning subgraph
    for preimages_lists in itertools.product(*(loops_preimages(g1, g2, atom, v, edges[v], loops[v]) for v, atom in enumerate(vertex_partition))):
        answer = dict(edge_preimages)
        for v, data in enumerate(preimages_lists):
            if data:
                answer[(v, v)] = dict(data)
        yield answer


class StableGraphPoset(SageObject):
    r"""
    Poset of stable graphs of given genus and markings.

    Edges in the poset correspond to pre-morphisms.
    """
    def __init__(self, g, markings):
        self._g = g
        if isinstance(markings, numbers.Integral):
            markings = list(range(markings, 0, -1))
        else:
            markings = sorted(markings, reverse=True)
        self._markings = markings
        self._n = len(markings)

        # g -> (edge contraction, loop contraction)
        self._edges = [{trivial_decorated_graph(g, markings): ((), ())}]

    def _repr_(self):
        return "StableGraphPoset({}, {})".format(self._g, self._markings)

    def _check(self):
        r"""
        TESTS::

            sage: from admcycles.stable_graph_poset import StableGraphPoset
            sage: for (g, n) in [(0, 5), (0, 6), (1, 1), (1, 2), (2, 0), (2, 1)]:
            ....:     P = StableGraphPoset(g, n)
            ....:     P._update(3 * g - 3 + n)
            ....:     P._check()
        """
        for s in range(len(self._edges)):
            for g, (vertex_merges, loop_contractions) in self._edges[s].items():
                for h, contracted_edge, vertex_map in vertex_merges:
                    vertex_merge_check(g, h, contracted_edge, vertex_map)
                for h, contracted_loop, vertex_map in loop_contractions:
                    loop_contraction_check(g, h, contracted_loop, vertex_map)

    def _update(self, r):
        r"""
        Update the datastructure up to level ``r`` (included).
        """
        for s in range(len(self._edges), min(3 * self._g - 3 + self._n, r) + 1):
            new_edges = {}
            for g in self._edges[-1]:
                for h in g.canonical_degenerations():
                    nv = len(h._genera)
                    h = h.canonical_label()

                    vertex_merges = []
                    for u, v in h._graph.edges(labels=False):
                        hh = h.copy(mutable=True)
                        hh.contract_edge(u, v)
                        relabel1 = list(range(v)) + [u] + list(range(v, nv - 1))
                        hhh, relabel2 = hh.canonical_label(certificate=True)
                        assert hhh in self._edges[-1]
                        vertex_merges.append((hhh, (u, v), tuple(relabel2[w] for w in relabel1)))
                    loop_contractions = []
                    for v in range(nv):
                        if h._loops[v]:
                            hh = h.copy(mutable=True)
                            hh.contract_edge(v, v)
                            hhh, relabel = hh.canonical_label(certificate=True)
                            assert hhh in self._edges[-1]
                            loop_contractions.append((hhh, v, relabel))
                    new_edges[h] = (tuple(vertex_merges), tuple(loop_contractions))
            self._edges.append(new_edges)

    def __iter__(self):
        for r in range(3 * self._g - 3 + self._n + 1):
            yield self[r]

    def __getitem__(self, r):
        r"""
        Return the list of canonical representatives of stable graphs with ``r`` edges.

        EXAMPLES::

            sage: from admcycles.stable_graph_poset import StableGraphPoset
            sage: StableGraphPoset(2, 1)[1]
            [DecoratedGraph([1], [[1]], [(0, 0, 1)]),
             DecoratedGraph([1, 1], [[], [1]], [(0, 1, 1)])]
        """
        dim = 3 * self._g - 3 + self._n
        if not isinstance(r, numbers.Integral) or r < 0 or r > dim:
            raise ValueError('invalid input r={} > 3g-3+n={}'.format(r, dim))
        self._update(r)
        return list(self._edges[r])

    def num_verts(self, r=None):
        r"""
        Return the number of stable graphs in this poset.

        If ``r`` is provided, only give the number of stable graphs with ``r``
        edges.

        EXAMPLES::

            sage: from admcycles.stable_graph_poset import StableGraphPoset
            sage: print(list(map(len, StableGraphPoset(0, 4))))
            [1, 3]
            sage: print(list(map(len, StableGraphPoset(1, 1))))
            [1, 1]
            sage: print(list(map(len, StableGraphPoset(0, 5))))
            [1, 10, 15]
            sage: print(list(map(len, StableGraphPoset(1, 2))))
            [1, 2, 2]
            sage: print(list(map(len, StableGraphPoset(0, 6))))
            [1, 25, 105, 105]
            sage: print(list(map(len, StableGraphPoset(1, 3))))
            [1, 5, 10, 7]
            sage: print(list(map(len, StableGraphPoset(2, 0))))
            [1, 2, 2, 2]
            sage: print(list(map(len, StableGraphPoset(0, 7))))
            [1, 56, 490, 1260, 945]
            sage: print(list(map(len, StableGraphPoset(1, 4))))
            [1, 12, 43, 68, 39]
            sage: print(list(map(len, StableGraphPoset(2, 1))))
            [1, 2, 5, 5, 3]
            sage: print(list(map(len, StableGraphPoset(1, 5))))
            [1, 27, 171, 470, 610, 297]
            sage: print(list(map(len, StableGraphPoset(2, 2))))
            [1, 4, 13, 24, 23, 10]
            sage: print(list(map(len, StableGraphPoset(2, 3))))
            [1, 9, 40, 112, 179, 156, 58]
            sage: print(list(map(len, StableGraphPoset(3, 0))))
            [1, 2, 5, 9, 12, 8, 5]
        """
        if r is None:
            return sum(len(self[r]) for r in range(3 * self._g - 3 + self._n + 1))
        return len(self[r])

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
            sage: list(P.morphisms(g1, g2))
            [DecoratedGraphMorphism(
                 domain=DecoratedGraph([0, 0, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1), (1, 1, 1)]),
                 codomain=DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)]),
                 vertex_images=(1, 0, 2),
                 edge_preimages={(0, 1): {(0, 1): 1}, (1, 2): {(0, 2): 1}}),
             DecoratedGraphMorphism(
                 domain=DecoratedGraph([0, 0, 1], [[1], [], []], [(0, 1, 1), (0, 2, 1), (1, 1, 1)]),
                 codomain=DecoratedGraph([1, 0, 1], [[], [1], []], [(0, 1, 1), (1, 2, 1)]),
                 vertex_images=(1, 2, 0),
                 edge_preimages={(0, 1): {(0, 2): 1}, (1, 2): {(0, 1): 1}})]
        """
        for vertex_map in self.pre_morphisms(g1, g2):
            for edge_preimages in pre_morphism_lifts(g1, g2, vertex_map):
                yield DecoratedGraphMorphism(g1, g2, vertex_map, edge_preimages, check=False)

    def pre_morphisms(self, g1, g2):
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
        if not isinstance(g1, DecoratedGraph) or not isinstance(g2, DecoratedGraph):
            raise TypeError('g1 and g2 must be decorated graphs')
        if not (g1.genus() == g2.genus() == self._g and g1.num_markings() == g2.num_markings() == self._n):
            raise ValueError('g1 and g2 must have the same genus and markings as in the poset')

        ne1 = g1.num_edges()
        ne2 = g2.num_edges()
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
            ans, perm = g1.is_isomorphic(g2, certificate=True)
            if ans:
                return [tuple(p(v) for v in perm) for p in g2.automorphism_group()]
            else:
                return []

        # perform a breadth first search in the poset
        # TODO: this is a big waste if g2 has few edges as we run through
        #       2^g1.num_edges() intermediate steps to obtain in the end
        #       binomial(g1.num_edges(), g2.num_edges()) morphisms.
        self._update(ne1)
        can1, relabel1 = g1.canonical_label(certificate=True)
        can2, relabel2 = g2.canonical_label(certificate=True)
        # TODO: here we should get can1 as a key in self._edges
        # since the automorphism group is cached
        # one stupid way to do this would have to be a can -> can dictionary
        assert can1 in self._edges[ne1]
        assert can2 in self._edges[ne2]

        front = defaultdict(set)
        new_front = defaultdict(set)

        # perform vertex_diff many vertex merges
        front[can1].add(relabel1)
        for ne in range(ne1, ne1 - vertex_diff, -1):
            for g, morphisms in front.items():
                for h, contracted_edge, vertex_map in self._edges[ne][g][0]:
                    for morphism in morphisms:
                        new_front[h].add(tuple(vertex_map[v] for v in morphism))
            front, new_front = new_front, front
            new_front.clear()

        assert all(g.num_verts() == nv2 for g in front)
        for g in list(front):
            if g.num_loops() != nl2 + edge_diff - vertex_diff:
                front.pop(g)

        # perform the remaining loop contractions
        for ne in range(ne1 - vertex_diff, ne2, -1):
            for g, morphisms in front.items():
                for h, contracted_loop, vertex_map in self._edges[ne][g][1]:
                    for morphism in morphisms:
                        new_front[h].add(tuple(vertex_map[v] for v in morphism))
            front, new_front = new_front, front
            new_front.clear()

        assert all(g.num_verts() == nv2 and g.num_edges() == ne2 and g.num_loops() == nl2 for g in front)

        # now compose with the inverse relabelling to can2 and possily
        # some automorphisms
        if can2 not in front:
            return []
        relabel2_inverse = [None] * len(relabel2)
        for i, j in enumerate(relabel2):
            relabel2_inverse[j] = i
        aut = can2.automorphism_group()
        if is_trivial_group(aut):
            return [tuple(relabel2_inverse[v] for v in morphism) for morphism in front[can2]]
        else:
            # TODO: do something less stupid
            answer = set()
            for morphism in front[can2]:
                for p in aut:
                    answer.add(tuple(relabel2_inverse[p(v)] for v in morphism))
            return list(answer)
