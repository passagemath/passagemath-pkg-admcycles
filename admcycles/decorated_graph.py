r"""
Decorated graphs and morphisms

This modules contain two main classes : :class:`DecoratedGraph`
and :class:`DecoratedGraphMorphism`.

A :class:`DecoratedGraph` is a graph with genera and markings
at each vertex. It is similar to
:class:`~admcycles.stable_graph.StableGraph` but without labellings
of the legs. A :class:`DecoratedGraphMorphism` is an edge contraction
between two :class:`DecoratedGraph`.
"""

from collections import defaultdict
import itertools
import numbers

from sage.structure.sage_object import SageObject
from sage.libs.gap.libgap import libgap
from sage.arith.misc import binomial, factorial
from sage.graphs.graph import Graph
from sage.graphs.base.static_sparse_backend import StaticSparseBackend
from sage.groups.perm_gps.permgroup import PermutationGroup

from .union_find import UnionFind
from .vectors_mod_perm_group import vectors_mod_perm_group, is_trivial_group

def _edge(u, v):
    return (u, v) if u <= v else (v, u)


def to_exp_list(p):
    r"""
    EXAMPLES::

        sage: from admcycles.decorated_graph import to_exp_list
        sage: to_exp_list([3, 1, 1])
        ([3, 1], [1, 2])
        sage: to_exp_list([3, 3, 1])
        ([3, 1], [2, 1])
        sage: to_exp_list([2, 2, 2])
        ([2], [3])
    """
    if not p:
        return [], []
    parts = []
    mults = []
    i = 0
    while i < len(p):
        c = p[i]
        m = 1
        i += 1
        while i < len(p) and p[i] == c:
            i += 1
            m += 1
        parts.append(c)
        mults.append(m)
    return parts, mults


def static_sparse_graph(graph):
    r"""
    Return a copy of ``graph`` as a static sparse graph.

    This function is much faster than calling ``graph.copy(immutable=True)``.
    But still, when computing the list of stable graphs in the degeneration
    poset, most of the time is spent in copying sage graphs.
    """
    ans = Graph.__new__(Graph)
    ans._backend = StaticSparseBackend(graph, loops=False, multiedges=False)
    ans._immutable = True
    ans._pos = None
    ans._weighted = True
    ans._latex_opts = None
    return ans


class DecoratedGraph(SageObject):
    r"""
    A decorated graph is a graph on {0, 1, ..., num_verts-1} with allowed loops and
    multiple edges that has "genus" and "marking" decorations at its vertices.

    It is represented as a list of genera (as many as vertices), a list of loops
    (as many as vertices), a list of markings (as many as vertices) and an
    underlying simple sage graphs whose edge labels encode the edge multiplicity.
    """
    __slots__ = ['_graph',  # underlying sage graph on vertex set {0, 1, ..., num_verts - 1}
                            # with multiplicity encoded as edge labels
                 '_genera',  # list of genera at the vertices
                 '_loops',  # list of loop multiplicity (not stored in _graph)
                 '_markings',  # list of lists of integers; the markings at each vertex
                 '_mutable',  # mutability flag
                 '_vertex_partition',  # cache
                 '_canonical_label',  # cache
                 '_automorphism_group']  # cache

    def __init__(self, genera=None, markings=None, edges=None, mutable=False):
        nv = None
        if genera is not None:
            try:
                nv = len(genera)
            except TypeError:
                nv = int(genera)
                genera = None
        elif markings is not None:
            nv = len(markings)
        if nv is not None:
            graph = Graph(nv, loops=True, multiedges=False)
            if edges is not None:
                graph.add_edges(edges)
        else:
            graph = Graph(edges, loops=True, multiedges=False)
            nv = max(graph.vertices()) + 1

        self._graph = Graph(nv, loops=False, multiedges=False, weighted=True)
        self._loops = [0] * nv
        for i, j, m in graph.edges(sort=False):
            if m is None:
                m = 1
            if not (0 <= i < nv and 0 <= j < nv and isinstance(m, numbers.Integral) and m > 0):
                raise ValueError('invalid graph')
            if i == j:
                self._loops[i] = m
            else:
                self._graph.add_edge(i, j, m)
        if genera is None:
            self._genera = [0] * nv
        else:
            self._genera = list(map(int, genera))
            if len(self._genera) != nv:
                raise ValueError('invalid genera')

        # TODO: allow markings to be None instead of a list of empty lists?
        if markings is None:
            self._markings = [[] for _ in range(nv)]
        else:
            self._markings = [sorted(m, reverse=True) for m in markings]
            if len(self._markings) != len(self._genera):
                raise ValueError('invalid markings')
        self._mutable = True
        if not mutable:
            self.set_immutable()

    @staticmethod
    def _from_stable_graph(stgraph):
        ans = DecoratedGraph.__new__(DecoratedGraph)
        nv = len(stgraph._genera)
        ans._genera = stgraph._genera[:]
        ans._loops = [0] * nv
        ans._graph = Graph(nv, loops=False, multiedges=False, weighted=True)

        leg_to_vertex = {}
        for v, legs in enumerate(stgraph._legs):
            for l in legs:
                leg_to_vertex[l] = v
        edge_to_legs = defaultdict(list)
        for lu, lv in stgraph._edges:
            u = leg_to_vertex[lu]
            v = leg_to_vertex[lv]
            if u <= v:
                edge_to_legs[(u, v)].append((lu, lv))
            else:
                edge_to_legs[(v, u)].append((lv, lu))
        markings = [l[:] for l in stgraph._legs]
        for lu, lv in stgraph._edges:
            markings[leg_to_vertex[lu]].remove(lu)
            markings[leg_to_vertex[lv]].remove(lv)
        ans._markings = [sorted(m, reverse=True) for m in markings]
        for (u, v), value in edge_to_legs.items():
            if u == v:
                ans._loops[u] += len(value)
            else:
                ans._graph.add_edge(u, v, len(value))
        ans._mutable = True
        ans.set_immutable()
        return ans, dict(edge_to_legs)

    def _check_vertex(self, v):
        if not isinstance(v, numbers.Integral):
            raise TypeError('not a vertex')
        v = int(v)
        if v < 0 or v >= len(self._genera):
            raise ValueError('vertex out of range')
        return v

    def _check_edge(self, u, v):
        u = self._check_vertex(u)
        v = self._check_vertex(v)
        if u == v:
            if not self._loops[u]:
                raise ValueError('not an edge')
        elif not self._graph.has_edge(u, v):
            raise ValueError('not an edge')
        return (u, v)

    def has_edge(self, u, v, check=True):
        r"""
        Return whether this graph has an edge between the vertices ``u` and ``v``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 1), (0, 0, 1), (0, 2, 1)])
            sage: g.has_edge(0, 0)
            True
            sage: g.has_edge(0, 1)
            True
            sage: g.has_edge(1, 1)
            False
            sage: g.has_edge(1, 2)
            False
        """
        if check:
            u = self._check_vertex(u)
            v = self._check_vertex(v)
        return bool(self._loops[u]) if u == v else self._graph.has_edge(u, v)

    def add_edge(self, u, v, m=None, check=True):
        if not self._mutable:
            raise ValueError('immutable graph')
        if m is None:
            m = 1
        if check:
            if not isinstance(m, numbers.Integral) and m >= 0:
                raise ValueError('invalid multiplicity')
            u = self._check_vertex(u)
            v = self._check_vertex(v)
        if u == v:
            self._loops[u] += m
        else:
            if self._graph.has_edge(u, v):
                self._graph.set_edge_label(u, v, self._graph.edge_label(u, v) + m)
            else:
                self._graph.add_edge(u, v, m)

    def set_genus(self, v, g, check=True):
        if not self._mutable:
            raise ValueError('immutable graph')
        if check:
            if not isinstance(g, numbers.Integral) and g >= 0:
                raise ValueError('invalid genus')
            v = self._check_vertex(v)
        self._genera[v] = int(g)

    def degree(self, v=None):
        r"""
        Return the list of degrees or the degree of a single vertex if ``v`` is specified.

        The degree takes into account edges, loops and markings (with multiplicities).

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1, 0], [[2, 1, 1], [], [3, 2]], [(0, 0, 2), (0, 1, 3), (1, 2, 1)])
            sage: g.degree()
            [10, 4, 3]
            sage: g.degree(2)
            3
        """
        if v is not None:
            v = self._check_vertex(v)
            return len(self._markings[v]) + 2 * self._loops[v] + sum(self._graph.edge_label(v, w) for w in self._graph.neighbor_iterator(v))
        return [self.degree(v) for v in self.vertices()]

    def copy(self, mutable=None):
        r"""
        Return a copy of this stable graph.

        When asking for an immutable copy of an immutable graph, no copy is
        performed.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 1, 1)], mutable=True)
            sage: g2 = DecoratedGraph([0, 0], [[], []], [(0, 1, 1)], mutable=False)
            sage: g3 = g1.copy(mutable=True)
            sage: g4 = g1.copy(mutable=False)
            sage: g5 = g2.copy(mutable=True)
            sage: g6 = g2.copy(mutable=False)
            sage: g3.contract_edge(0, 1)
            sage: g5.contract_edge(0, 1)
            sage: g1 == g2 == g4 == g6
            True
            sage: g3 == g5
            True
            sage: g2 is g6
            True
        """
        if mutable is None:
            mutable = self._mutable
        if not mutable and not self._mutable:
            # do not copy immutable graphs
            return self

        ans = DecoratedGraph.__new__(DecoratedGraph)
        ans._mutable = True
        ans._graph = self._graph.copy(immutable=False)
        ans._markings = [m[:] for m in self._markings]
        ans._genera = self._genera[:]
        ans._loops = self._loops[:]
        if not mutable:
            ans.set_immutable()
        return ans

    def markings(self, v=None):
        r"""
        Return the list of markings.

        If a vertex ``v`` is provided, then return the list of markings at ``v``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([1, 1], [[2, 1], [3, 1]], [(0, 1)]).markings()
            [3, 2, 1, 1]
        """
        if v is None:
            all_markings = sum(self._markings, [])
            all_markings.sort(reverse=True)
            return all_markings
        # TODO: should we do a copy
        return self._markings[v]

    def num_verts(self):
        r"""
        Return the number of vertices.
        """
        return len(self._genera)

    def num_edges(self, multiplicities=True):
        r"""
        Return the number of edges in the graph.
        """
        if multiplicities:
            return sum(m for _, _, m in self._graph.edges()) + sum(self._loops)
        else:
            return self._graph.num_edges() + sum(map(bool, self._loops))

    def num_loops(self, multiplicities=True):
        r"""
        Return the number of loops.
        """
        return sum(self._loops)

    def edge_multiplicity(self, u, v, check=True):
        if check:
            u, v = self._check_edge(u, v)
        if u == v:
            return self._loops[u]
        else:
            return self._graph.edge_label(u, v)

    def vertices(self):
        r"""
        Return a ``range`` object corresponding to the vertex set of this graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([0], [[1, 2, 3]], []).vertices()
            range(0, 1)
        """
        return range(len(self._genera))

    def edges(self, multiplicities=True, loops=True, sort=False):
        r"""
        Iterate through the edges of this decorated graph.

        If ``multiplicities`` is set to ``True`` (the default) then return a list
        of triples ``(u, v, edge_multiplicity)``. Otherwise, just return pairs
        ``(u, v)``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: list(DecoratedGraph([2], [[]], []).edges())
            []
            sage: list(DecoratedGraph([1], [[]], [(0, 0, 1)]).edges())
            [(0, 0, 1)]
            sage: list(DecoratedGraph([0, 0], [[], []], [(0, 1, 3)]).edges())
            [(0, 1, 3)]
        """
        yield from self._graph.edges(labels=multiplicities, sort=sort)
        if loops:
            if multiplicities:
                yield from ((v, v, m) for v, m in enumerate(self._loops) if m)
            else:
                yield from ((v, v) for v, m in enumerate(self._loops) if m)

    def to_labelled(self, edge_map=False):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: llg = g.to_labelled()
            sage: llg
            [0] [[1, 2, 3, 4]] [(1, 2), (3, 4)]
            sage: llg.to_unlabelled() == g
            True

            sage: g.to_labelled(edge_map=True)[0] == llg
            True
            sage: g.to_labelled(edge_map=True)[1]
            {(0, 0): [(1, 2), (3, 4)]}
        """
        def next_leg(current_leg, taken_legs):
            current_leg += 1
            while current_leg in taken_legs:
                current_leg += 1
            return current_leg

        legs = [sorted(m) for m in self._markings]
        l1 = 0
        taken_legs = set().union(*self._markings)
        edge_to_legs = {}
        for i, j, mult in self.edges():
            edge_to_legs[(i, j)] = []
            for _ in range(mult):
                l0 = next_leg(l1, taken_legs)
                l1 = next_leg(l0, taken_legs)
                legs[i].append(l0)
                legs[j].append(l1)
                edge_to_legs[(i, j)].append((l0, l1))

        from admcycles.stable_graph import StableGraph
        st = StableGraph(self._genera, legs, sum(edge_to_legs.values(), []))
        assert st.g() == self.g()
        assert st.n() == self.n()
        return (st, edge_to_legs) if edge_map else st

    def _repr_(self):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([1, 1], [[], []], [(0, 0, 3)])
            DecoratedGraph([1, 1], [[], []], [(0, 0, 3)])
            sage: DecoratedGraph([1, 1], [[], []], [(0, 0, 3)], mutable=True)
            DecoratedGraph([1, 1], [[], []], [(0, 0, 3)], mutable=True)
        """
        mut_string = ', mutable=True' if self._mutable else ''

        return 'DecoratedGraph({}, {}, {}{})'.format(self._genera, self._markings, list(self.edges(sort=True)), mut_string)

    def is_mutable(self):
        r"""
        Return whether this graph is mutable.
        """
        return self._mutable

    def set_immutable(self):
        r"""
        Set this graph immutable.
        """
        if self._mutable:
            self._graph = static_sparse_graph(self._graph)
            self._mutable = False

    def __eq__(self, other):
        r"""
        Return whether ``self`` and ``other`` are equal.
        """
        if type(self) is not type(other):
            raise TypeError('incomparable')
        return (self._loops == other._loops and
                self._genera == other._genera and
                self._markings == other._markings and
                self._graph == other._graph)

    def __ne__(self, other):
        r"""
        Return whether ``self`` and ``other`` are different.
        """
        if type(self) is not type(other):
            raise TypeError('incomparable')
        return (self._loops != other._loops or
                self._genera != other._genera or
                self._markings != other._markings or
                self._graph != other._graph)

    def __hash__(self):
        r"""
        Return a hash value.

        The graph must be immutable.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([2, 3], [[1, 1], [1, 2]], [(0, 1, 3), (0, 0, 2)], mutable=True)
            sage: hash(g)
            Traceback (most recent call last):
            ...
            TypeError: mutable DecoratedGraph; use .set_immutable() first
            sage: g.set_immutable()
            sage: hash(g) # random
            -4498902808528948456
        """
        if self._mutable:
            raise TypeError('mutable DecoratedGraph; use .set_immutable() first')
        return hash((self._graph, tuple(self._genera), tuple(self._loops), tuple(map(tuple, self._markings))))

    def genus(self):
        r"""
        Return the genus of this stable graph

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([0], [[2, 1]], [(0, 0, 1)]).genus()
            1
        """
        return sum(self._genera) + sum(self._loops) + sum(mult for _, _, mult in self._graph.edges(sort=False)) - self._graph.num_verts() + 1

    g = genus

    def num_markings(self):
        r"""
        Return the number of markings of this stable graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: G = DecoratedGraph([1, 2], [[1, 2], [1, 1]], [(0, 1, 2)])
            sage: G.num_markings()
            4
        """
        return sum(map(len, self._markings))

    n = num_markings

    def is_stable(self, v=None):
        r"""
        Return whether this decorated graph is stable.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([0], [[]], []).is_stable()
            False
            sage: DecoratedGraph([0], [[1, 1]], []).is_stable()
            False
            sage: DecoratedGraph([0], [[]], [(0, 0, 1)]).is_stable()
            False
            sage: DecoratedGraph([1], [[]], []).is_stable()
            False
            sage: DecoratedGraph([0, 0], [[3, 2], [1]], [(0, 1, 1)]).is_stable()
            False

            sage: DecoratedGraph([0], [[1,1,1]], []).is_stable()
            True
            sage: DecoratedGraph([0], [[1]], [(0, 0, 1)]).is_stable()
            True
            sage: DecoratedGraph([0], [[]], [(0, 0, 2)]).is_stable()
            True
            sage: DecoratedGraph([1], [[1]], []).is_stable()
            True
            sage: DecoratedGraph([1], [[]], [(0, 0, 1)]).is_stable()
            True
            sage: DecoratedGraph([0, 0], [[3, 2], [4, 1]], [(0, 1, 1)]).is_stable()
            True
            sage: DecoratedGraph([0, 0], [[1, 1], []], [(0, 1, 1), (1, 1, 1)]).is_stable()
            True
            sage: DecoratedGraph([0, 0], [[1], [1]], [(0, 1, 2)]).is_stable()
            True
        """
        if v is not None:
            v = self._check_vertex(v)
            return 2 * self._genera[v] + 2 * self._loops[v] + len(self._markings[v]) + sum(self._graph.edge_label(v, w) for w in self._graph.neighbor_iterator(v)) >= 3
        return all(self.is_stable(v) for v in self.vertices())

    def is_connected(self):
        r"""
        Return whether the graph is connected.
        """
        return self._graph.is_connected()

    def dimension(self, v=None):
        """
        Return dimension of moduli space at vertex ``v``.

        If v=None, return dimension of the entire stratum parametrized by the graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: G = DecoratedGraph([3, 5], [[7], []], [(0,0,1),(0,1,1)])
            sage: G.dim(0), G.dim(1), G.dim()
            (10, 13, 23)
            sage: DecoratedGraph([0], [[]], [(0, 0, 2)]).dim()
            1
            sage: DecoratedGraph([0, 0], [[], []], [(0, 0, 3)]).dim()
            0
        """
        if v is None:
            return 3 * sum(self._genera) - 3 * len(self._genera) + 2 * sum(self._loops) + 2 * sum(m for _, _, m in self._graph.edges(sort=False)) + sum(map(len, self._markings))
        v = self._check_vertex(v)
        return 3 * self._genera[v] - 3 + 2 * self._loops[v] + sum(self._graph.edge_label(v, w) for w in self._graph.neighbor_iterator(v)) + len(self._markings[v])

    dim = dimension

    def relabel(self, perm, inplace=False, mutable=None):
        r"""
        Relabel the vertices of this stable graph.
        """
        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()
        if inplace:
            if not self._mutable:
                raise ValueError('immutable stable graph; use .set_immutable()')
            if mutable is not None:
                raise ValueError('if inplace, mutable must be None')
            self._graph.relabel(perm, inplace=True)
            ans = self
        else:
            if mutable is None:
                mutable = self._mutable
            ans = DecoratedGraph.__new__(DecoratedGraph)
            ans._graph = self._graph.relabel(perm, inplace=False, immutable=not mutable)
            ans._mutable = mutable

        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        if len(perm) != len(self._genera):
            raise ValueError('invalid permutation')

        # NOTE: if this turns out to be too slow, we can do
        # inplace operations here
        nv = len(self._genera)
        genera = [None] * nv
        loops = [None] * nv
        markings = [None] * nv
        for v in range(nv):
            genera[perm[v]] = self._genera[v]
            loops[perm[v]] = self._loops[v]
            markings[perm[v]] = self._markings[v]

        ans._genera = genera
        ans._loops = loops
        ans._markings = markings

        return ans

    def relabelling_morphism(self, perm, codomain=None):
        r"""
        Return the relabelling from this graph to the one relabelled with the permutation
        ``perm`` of the vertices.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1, 2], [[1], [1, 2], [1, 2, 3]], [(0, 0, 1), (0, 1, 1), (0, 2, 2)])
            sage: g.relabelling_morphism([0, 1, 2])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1, 2], [[1], [2, 1], [3, 2, 1]], [(0, 1, 1), (0, 2, 2), (0, 0, 1)]),
                codomain=DecoratedGraph([0, 1, 2], [[1], [2, 1], [3, 2, 1]], [(0, 1, 1), (0, 2, 2), (0, 0, 1)]),
                vertex_images=(0, 1, 2),
                edge_preimages={(0, 0): {(0, 0): 1}, (0, 1): {(0, 1): 1}, (0, 2): {(0, 2): 2}})
            sage: g.relabelling_morphism([1, 0, 2])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1, 2], [[1], [2, 1], [3, 2, 1]], [(0, 1, 1), (0, 2, 2), (0, 0, 1)]),
                codomain=DecoratedGraph([1, 0, 2], [[2, 1], [1], [3, 2, 1]], [(0, 1, 1), (1, 2, 2), (1, 1, 1)]),
                vertex_images=(1, 0, 2),
                edge_preimages={(0, 1): {(0, 1): 1}, (1, 1): {(0, 0): 1}, (1, 2): {(0, 2): 2}})
            sage: g.relabelling_morphism([1, 2, 0])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1, 2], [[1], [2, 1], [3, 2, 1]], [(0, 1, 1), (0, 2, 2), (0, 0, 1)]),
                codomain=DecoratedGraph([2, 0, 1], [[3, 2, 1], [1], [2, 1]], [(0, 1, 2), (1, 2, 1), (1, 1, 1)]),
                vertex_images=(1, 2, 0),
                edge_preimages={(0, 1): {(0, 2): 2}, (1, 1): {(0, 0): 1}, (1, 2): {(0, 1): 1}})

        TESTS::

            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 1), (0, 2, 1), (1, 2, 1)])
            sage: for aut in g.automorphism_group():
            ....:     assert g.relabelling_morphism(aut, codomain=g) == g.relabelling_morphism(aut)
        """
        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        if codomain is None:
            codomain = self.copy(mutable=True)
            codomain.relabel(perm, inplace=True)
            codomain.set_immutable()

        return DecoratedGraphMorphism(self, codomain, perm, {(perm[u], perm[v]) if perm[u] < perm[v] else (perm[v], perm[u]): {(u, v): m} for u, v, m in self.edges()}, check=False)

    def vertex_partition(self):
        r"""
        Helper for canonical labelling and automorphism group.

        OUTPUT:

        a triple ``(partition, features, atom_id)`` where

        - ``partition`` - is a list of lists representating an ordered
          partition of the vertices. The partition is equivariant under
          relabelling.

        - ``features`` - is a list of tuples of the same length as
          ``partition``. Each element in this list represents a characteristic
          of the vertices in the corresponding atom of the partition.

        - ``atom_id`` - is a list of integers of the same length as the number
          of vertices in this graph such that the element at position ``v`` is
          the atom number of ``v`` in ``partition``

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0, 1], [[1], [], [], []], [(0, 1, 1), (0, 2, 1), (1, 1, 1), (2, 2, 1), (0, 3, 1)])
            sage: partition, features, atom_id = g.vertex_partition()
            sage: partition
            ((1, 2), (3,), (0,))
            sage: atom_id
            (2, 0, 0, 1)
        """
        try:
            return self._vertex_partition
        except AttributeError:
            pass
        nv = self._graph.num_verts()
        partition = defaultdict(list)
        for v in range(nv):
            markings = tuple(self._markings[v])
            multiplicities = tuple(sorted((self._graph.edge_label(v, w) for w in self._graph.neighbor_iterator(v))))
            dimension = 3 * self._genera[v] - 3 + 2 * self._loops[v] + sum(multiplicities) + len(markings)
            feature = (markings, dimension, self._genera[v], self._loops[v], multiplicities)
            partition[feature].append(v)
        atom_id = [None] * nv
        atoms = []

        features = sorted(partition)
        for i, key in enumerate(features):
            atoms.append(partition[key])
            for v in partition[key]:
                atom_id[v] = i

        ans = (tuple(tuple(atom) for atom in atoms), tuple(features), tuple(atom_id))
        if not self._mutable:
            self._vertex_partition = ans
        return ans

    def canonical_label(self, certificate=False):
        r"""
        Return a canonical labelling of this stable graph.

        The output is always immutable. Make a copy if you need to mutate it.
        If ``certificate`` is set to ``True`` also return a mapping.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: sg1 = DecoratedGraph([2, 1, 1], [[1], [1], [1]], [(0, 1, 1), (1, 2, 1)])
            sage: sg2 = DecoratedGraph([1, 2, 1], [[1], [1], [1]], [(1, 2, 1), (2, 0, 1)])
            sage: sg3 = DecoratedGraph([2, 1, 1], [[1], [2], [3]], [(0, 0, 1), (0, 1, 1), (1, 2, 1)])
            sage: sg4 = DecoratedGraph([2, 1, 1], [[3], [2], [1]], [(0, 0, 1), (1, 1, 2), (0, 1, 1), (1, 2, 1)])
            sage: sg5 = DecoratedGraph([0, 0, 0, 0], [[], [], [], []], [(0, 1, 2), (1, 2, 1), (2, 3, 2), (3, 0, 1)])

            sage: for sg in [sg1, sg2, sg3, sg4, sg5]:
            ....:     assert sg.is_isomorphic(sg.canonical_label()) and sg.canonical_label().is_isomorphic(sg)
            ....:     can, phi = sg.canonical_label(certificate=True)
            ....:     assert sg.relabel(phi, inplace=False) == can, sg
        """
        try:
            return self._canonical_label if certificate else self._canonical_label[0]
        except AttributeError:
            pass

        partition = self.vertex_partition()[0]
        nv = self._graph.num_verts()
        if all(len(atom) == 1 for atom in partition):
            # trivial partition
            perm = [None] * nv
            for i, atom in enumerate(partition):
                perm[atom[0]] = i
            h = self._graph.relabel(perm, inplace=False, immutable=True)
            perm = tuple(perm)
        else:
            h, perm = self._graph.canonical_label(partition=partition, edge_labels=True, certificate=True)
            h = static_sparse_graph(h)
            perm = tuple(perm[v] for v in range(nv))

        H = DecoratedGraph.__new__(DecoratedGraph)
        H._graph = h
        H._genera = [None] * nv
        H._loops = [None] * nv
        H._markings = [None] * nv
        H._mutable = False
        for v, g, l, m in zip(perm, self._genera, self._loops, self._markings):
            H._genera[v] = g
            H._loops[v] = l
            H._markings[v] = m[:]
        H._canonical_label = (H, tuple(range(nv)))
        canonical_label = (H, perm)
        if not self._mutable:
            self._canonical_label = canonical_label
        return canonical_label if certificate else canonical_label[0]

    def canonical_relabelling_morphism(self):
        r"""
        Return the morphism from this graph to its canonical labels.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 0, 1), (0, 1, 1), (0, 2, 2)])
            sage: mor = g.canonical_relabelling_morphism()
            sage: mor # random
            sage: mor.codomain() == g.canonical_label()
            True
        """
        can, relabel = self.canonical_label(certificate=True)
        return self.relabelling_morphism(relabel, codomain=can)

    def is_isomorphic(self, other, certificate=False):
        r"""
        Return whether ``self`` and ``other`` are isomorphic.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: sg1 = DecoratedGraph([1, 1, 2], [[1], [1], [1]], [(0, 1, 1), (1, 2, 1)])
            sage: sg2 = DecoratedGraph([1, 2, 1], [[1], [1], [1]], [(1, 2, 1), (2, 0, 1)])
            sage: sg3 = DecoratedGraph([2, 1, 1], [[1], [1], [1]], [(0, 1, 1), (1, 2, 1)])
            sage: for s in [sg1, sg2, sg3]:
            ....:     for t in [sg1, sg2, sg3]:
            ....:         ans = s.is_isomorphic(t)
            ....:         assert ans, (s, t)
            ....:         ans, phi = s.is_isomorphic(t, certificate=True)
            ....:         assert ans, (s, t)
            ....:         assert s.relabel(phi) == t

            sage: sg1 = DecoratedGraph([1, 1, 2], [[1], [2], [3]], [(0, 0, 1), (0, 1, 1), (1, 2, 1)])
            sage: sg2 = DecoratedGraph([1, 2, 1], [[1], [3], [2]], [(0, 0, 1), (1, 2, 1), (2, 0, 1)])
            sage: sg3 = DecoratedGraph([2, 1, 1], [[3], [2], [1]], [(2, 2, 1), (0, 1, 1), (1, 2, 1)])
            sage: for s in [sg1, sg2, sg3]:
            ....:     for t in [sg1, sg2, sg3]:
            ....:         ans = s.is_isomorphic(t)
            ....:         assert ans, (s, t)
            ....:         ans, phi = s.is_isomorphic(t, certificate=True)
            ....:         assert ans, (s, t)
            ....:         assert s.relabel(phi) == t
        """
        partition_self, features_self, _ = self.vertex_partition()
        partition_other, features_other, _ = other.vertex_partition()
        if features_self != features_other or any(len(atom_self) != len(atom_other) for atom_self, atom_other in zip(partition_self, partition_other)):
            return (False, None) if certificate else False

        if not certificate:
            return self.canonical_label() == other.canonical_label()
        H1, phi = self.canonical_label(True)
        H2, psi = other.canonical_label(True)
        if H1 == H2:
            nv = len(self._genera)
            psi_inv = [None] * nv
            for i, j in enumerate(psi):
                psi_inv[j] = i
            return (True, [psi_inv[phi[i]] for i in range(nv)])
        else:
            return (False, None)

    def automorphism_group(self):
        r"""
        Return the automorphism group of the underlying graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([1, 1, 1], [[], [], []], [(0, 1, 1), (0, 2, 1), (1, 2, 1)]).automorphism_group()
            Permutation Group with generators [(1,2), (0,1)]
            sage: DecoratedGraph([1, 1, 1], [[1], [1], [2]], [(0, 1, 1), (0, 2, 1), (1, 2, 1)]).automorphism_group()
            Permutation Group with generators [(0,1)]
        """
        try:
            return self._automorphism_group
        except AttributeError:
            pass
        partition = self.vertex_partition()[0]
        if all(len(atom) == 1 for atom in partition):
            group = PermutationGroup([[]], domain=list(self.vertices()))
        else:
            group = self._graph.automorphism_group(partition=partition, edge_labels=True)
        if not self._mutable:
            self._automorphism_group = group
        return group

    def vertices_are_in_same_orbit(self, v1, v2):
        r"""
        Return whether the vertices ``v1`` and ``v2`` belong to the same orbit
        under the automorphism group of this graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: stg = DecoratedGraph([1, 1, 1], [[], [], []], [(0, 1, 1), (1, 2, 1)])
            sage: [(u, v) for u in stg.vertices() for v in stg.vertices() if stg.vertices_are_in_same_orbit(u, v)]
            [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)]
        """
        # NOTE: check can be dropped if time consuming
        self._check_vertex(v1)
        self._check_vertex(v2)

        # equality
        if v1 == v2:
            return True

        # try to avoid computing the automorphism group by looking at the vertex partition
        atom_id = self.vertex_partition()[2]
        if atom_id[v1] != atom_id[v2]:
            return False

        group = self.automorphism_group()
        if all(g.is_one() for g in group.gens()):
            # trivial automorphism group
            return False
        v1 = group._domain_to_gap[v1]
        v2 = group._domain_to_gap[v2]
        return libgap.RepresentativeAction(group, v1, v2) != libgap.fail

    def edge_orbit_representatives(self):
        r"""
        Return a list of representatives of edge orbits under the action
        of the automorphism group.

        The output is a list of triples ``(u, v, orbit_size)`` where ``(u, v)``
        is an edge and ``orbit_size`` the size of its orbit under the
        automorphism group.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: DecoratedGraph([0, 0, 0], [[], [], []], [(0, 0, 1), (0, 1, 1), (1, 1, 1), (1, 2, 1), (2, 2, 1)]).edge_orbit_representatives()
            [(0, 1, 2), (0, 0, 2), (1, 1, 1)]
        """
        aut = self.automorphism_group()
        if is_trivial_group(aut):
            return [(u, v, 1) for u, v in self.edges(multiplicities=False)]

        edges = []
        for u, v in self._graph.edges(labels=False):
            U = aut._domain_to_gap[u]
            V = aut._domain_to_gap[v]
            edges.append([U, V] if U <= V else [V, U])
        edge_orbits = libgap.Orbits(aut, edges, libgap.OnSets)

        loops = [aut._domain_to_gap[u] for u in self.vertices() if self._loops[u]]
        loop_orbits = libgap.Orbits(libgap(aut), loops, libgap.OnPoints)

        return [(aut._domain_from_gap[int(orbit[0][0])], aut._domain_from_gap[int(orbit[0][1])], int(orbit.Size())) for orbit in edge_orbits] + [(aut._domain_from_gap[int(orbit[0])], aut._domain_from_gap[int(orbit[0])], int(orbit.Size())) for orbit in loop_orbits]

    def edges_are_in_same_orbit(self, u1, v1, u2, v2, oriented=True, check=True):
        r"""
        Return whether the edges ``(u1, v1)`` and ``(u2, v2)`` belong to the same orbit
        under the automorphism group of this graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: stg = DecoratedGraph([1, 1, 1], [[], [], []], [(0, 0, 1), (0, 1, 1), (1, 2, 1), (2, 2, 1)])
            sage: edges = list(stg.edges(multiplicities=False))
            sage: edges.extend([(v,u) for u,v in edges if u != v])
            sage: [(e1, e2) for e1 in edges for e2 in edges if stg.edges_are_in_same_orbit(*e1, *e2) if e1 != e2]
            [((0, 1), (2, 1)),
             ((1, 2), (1, 0)),
             ((0, 0), (2, 2)),
             ((2, 2), (0, 0)),
             ((1, 0), (1, 2)),
             ((2, 1), (0, 1))]
            sage: [(e1, e2) for e1 in edges for e2 in edges if stg.edges_are_in_same_orbit(*e1, *e2, oriented=False) if e1 != e2]
            [((0, 1), (1, 2)),
             ((0, 1), (1, 0)),
             ((0, 1), (2, 1)),
             ((1, 2), (0, 1)),
             ((1, 2), (1, 0)),
             ((1, 2), (2, 1)),
             ((0, 0), (2, 2)),
             ((2, 2), (0, 0)),
             ((1, 0), (0, 1)),
             ((1, 0), (1, 2)),
             ((1, 0), (2, 1)),
             ((2, 1), (0, 1)),
             ((2, 1), (1, 2)),
             ((2, 1), (1, 0))]
        """
        if check:
            u1, v1 = self._check_edge(u1, v1)
            u2, v2 = self._check_edge(u2, v2)

        # equality
        if (u1, v1) == (u2, v2) or (not oriented and (u1, v1) == (v2, u2)):
            return True

        # loop case
        if u1 == v1 or u2 == v2:
            return u1 == v1 and u2 == v2 and self._loops[u1] and self._loops[u2] and self.vertices_are_in_same_orbit(u1, u2)

        # try to avoid computing the automorphism group by looking at the vertex partition
        atom_id = self.vertex_partition()[2]
        if oriented:
            if (atom_id[u1], atom_id[v1]) != (atom_id[u2], atom_id[v2]):
                return False
        elif (atom_id[u1], atom_id[v1]) != (atom_id[u2], atom_id[v2]) and (atom_id[u1], atom_id[v1]) != (atom_id[v2], atom_id[u2]):
            return False

        group = self.automorphism_group()
        if is_trivial_group(group):
            return False
        u1 = group._domain_to_gap[u1]
        v1 = group._domain_to_gap[v1]
        u2 = group._domain_to_gap[u2]
        v2 = group._domain_to_gap[v2]
        e1 = [u1, v1]
        e2 = [u2, v2]
        if oriented:
            return libgap.RepresentativeAction(group, e1, e2, libgap.OnTuples) != libgap.fail
        else:
            e1 = sorted(e1)
            e2 = sorted(e2)
            return libgap.RepresentativeAction(group, e1, e2, libgap.OnSets) != libgap.fail

    #############
    # Surgeries #
    #############

    def contract_edge(self, u, v):
        r"""
        Contract an edge between the vertices ``u`` and ``v``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: sg = DecoratedGraph([0], [[]], [(0, 0, 2)], mutable=True)
            sage: sg.contract_edge(0, 0)
            sage: sg
            DecoratedGraph([1], [[]], [(0, 0, 1)], mutable=True)

            sage: sg = DecoratedGraph([0, 1], [[2, 1], [3, 1]], [(0, 1, 1)], mutable=True)
            sage: sg.contract_edge(0, 1)
            sage: sg
            DecoratedGraph([1], [[3, 2, 1, 1]], [], mutable=True)

            sage: sg = DecoratedGraph([0, 1], [[2, 1], [3, 1]], [(0, 0, 1), (1, 1, 1), (0, 1, 3)], mutable=True)
            sage: sg.contract_edge(0, 1)
            sage: sg
            DecoratedGraph([1], [[3, 2, 1, 1]], [(0, 0, 4)], mutable=True)
        """
        if not self._mutable:
            raise ValueError('immutable graph')
        u, v = self._check_edge(u, v)
        if u == v:
            if self._loops[u] == 0:
                raise ValueError('not an edge in this stable graph')
            self._loops[u] -= 1
            self._genera[u] += 1
        else:
            if u > v:
                u, v = v, u
            graph = self._graph
            mult = graph.edge_label(u, v)
            neighbors = [(w, self._graph.edge_label(v, w)) for w in graph.neighbor_iterator(v) if w != u]
            graph.delete_vertex(v)
            for w, m in neighbors:
                if graph.has_edge(u, w):
                    graph.set_edge_label(u, w, graph.edge_label(u, w) + m)
                else:
                    graph.add_edge(u, w, m)
            self._genera[u] += self._genera[v]
            self._genera.pop(v)
            self._loops[u] += self._loops[v] + mult - 1
            self._loops.pop(v)
            if self._markings[v]:
                self._markings[u] += self._markings[v]
                self._markings[u].sort(reverse=True)
            self._markings.pop(v)
            self._graph.relabel()

    def edge_contraction_morphism(self, edges, check=True):
        r"""
        Return the morphism obtained by contracting ``edges``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph

            sage: sg = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: sg.edge_contraction_morphism([(0, 0, 1)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0], [[]], [(0, 0, 2)]),
                codomain=DecoratedGraph([1], [[]], [(0, 0, 1)]),
                vertex_images=(0,),
                edge_preimages={(0, 0): {(0, 0): 1}})
            sage: sg.edge_contraction_morphism([(0, 0, 2)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0], [[]], [(0, 0, 2)]),
                codomain=DecoratedGraph([2], [[]], []),
                vertex_images=(0,),
                edge_preimages={})

            sage: sg = DecoratedGraph([0, 1], [[2, 1], [3, 1]], [(0, 0, 1), (1, 1, 1), (0, 1, 3)])
            sage: sg.edge_contraction_morphism([(0, 1, 1)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1], [[2, 1], [3, 1]], [(0, 1, 3), (0, 0, 1), (1, 1, 1)]),
                codomain=DecoratedGraph([1], [[3, 2, 1, 1]], [(0, 0, 4)]),
                vertex_images=(0, 0),
                edge_preimages={(0, 0): {(0, 0): 1, (0, 1): 2, (1, 1): 1}})
            sage: sg.edge_contraction_morphism([(0, 0, 1), (0, 1, 2)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1], [[2, 1], [3, 1]], [(0, 1, 3), (0, 0, 1), (1, 1, 1)]),
                codomain=DecoratedGraph([3], [[3, 2, 1, 1]], [(0, 0, 2)]),
                vertex_images=(0, 0),
                edge_preimages={(0, 0): {(0, 1): 1, (1, 1): 1}})

            sage: g = DecoratedGraph([0, 1, 0], [[], [], []], [(0, 2, 3), (1, 2, 1)])
            sage: g.edge_contraction_morphism([(1, 2, 1)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 1, 0], [[], [], []], [(0, 2, 3), (1, 2, 1)]),
                codomain=DecoratedGraph([0, 1], [[], []], [(0, 1, 3)]),
                vertex_images=(0, 1, 1),
                edge_preimages={(0, 1): {(0, 2): 3}})

            sage: g = DecoratedGraph([0, 0, 0], [[], [], [1]], [(0, 1, 1), (1, 2, 2), (0, 0, 1)])
            sage: g.edge_contraction_morphism([(0, 1, 1)])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 0, 0], [[], [], [1]], [(0, 1, 1), (1, 2, 2), (0, 0, 1)]),
                codomain=DecoratedGraph([0, 0], [[], [1]], [(0, 1, 2), (0, 0, 1)]),
                vertex_images=(0, 0, 1),
                edge_preimages={(0, 0): {(0, 0): 1}, (0, 1): {(1, 2): 2}})
        """
        if check:
            for u, v, m in edges:
                u, v = self._check_edge(u, v)
                if m > self.edge_multiplicity(u, v):
                    raise ValueError('invalid edges')

        codomain = self.copy(mutable=True)
        graph = codomain._graph
        genera = codomain._genera
        loops = codomain._loops
        markings = codomain._markings
        U = UnionFind(self.num_verts())
        remaining_edges = {(u, v): uv_mult for u, v, uv_mult in self.edges()}
        for u, v, m in edges:
            ru = U.find(u)
            rv = U.find(v)
            if ru == rv:
                # loop contraction, nothing to do on the graph
                genera[ru] += m
                loops[ru] -= m
            else:
                if ru > rv:
                    ru, rv = rv, ru

                mult = graph.edge_label(ru, rv)
                neighbors = [(w, graph.edge_label(rv, w)) for w in graph.neighbor_iterator(v) if w != u]
                graph.delete_vertex(rv)
                for w, w_mult in neighbors:
                    if graph.has_edge(u, w):
                        graph.set_edge_label(u, w, graph.edge_label(u, w) + w_mult)
                    else:
                        graph.add_edge(u, w, w_mult)

                loops[ru] += mult - m + loops[rv]
                genera[ru] += genera[rv] + m - 1
                if markings[rv]:
                    markings[ru].extend(markings[rv])
                    markings[ru].sort(reverse=True)
                U.union(u, v)
            remaining_edges[(u, v)] -= m
            assert remaining_edges[(u, v)] >= 0

            assert sorted(graph) == U.roots()

        roots = U.roots()
        roots_relabelling = {r: i for i, r in enumerate(roots)}
        graph.relabel(roots_relabelling)
        codomain._loops = [loops[r] for r in roots]
        codomain._genera = [genera[r] for r in roots]
        codomain._markings = [markings[r] for r in roots]
        codomain.set_immutable()

        vertex_images = [roots_relabelling[U._roots[v]] for v in self.vertices()]

        edge_preimages = {}
        for (u, v), m in remaining_edges.items():
            if not m:
                continue
            im_u = roots_relabelling[U._roots[u]]
            im_v = roots_relabelling[U._roots[v]]
            if im_u > im_v:
                im_u, im_v = im_v, im_u
            if (im_u, im_v) not in edge_preimages:
                edge_preimages[(im_u, im_v)] = {}
            assert (u, v) not in edge_preimages[(im_u, im_v)]
            edge_preimages[(im_u, im_v)][(u, v)] = m

        return DecoratedGraphMorphism(self, codomain, vertex_images, edge_preimages, check=check)

    def canonical_edge(self):
        r"""
        Return the canonical edge of this graph.

        The canonical edge is oriented. In the output ``(u, v)`` the first
        vertex is the canonical vertex.

        The canonical edge is a choice of an edge which is unique up to the
        automorphism group and invariant under relabelling. It is chosen as
        follows. First the :meth:`vertex_partition` determines a partition
        of the vertices into groups. We consider only edges with one end
        in the last group and its second end maximum possible. Then we
        further discriminate by prioritzing loops and higher multiplicity.
        Finally, in case of ties (or presence of automorphisms) we rely
        on canonical labellings of the underlying graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: gr = DecoratedGraph([1,1,1,1], [[], [], [], []], [(0, 1, 1), (0, 2, 1), (0, 3, 1)])
            sage: gr.canonical_edge()  # random
            (0, 3)

            sage: gr = DecoratedGraph([0, 0, 0, 0], [[1], [2], [], []], [(0, 2, 2), (1, 3, 2), (2, 3, 1)])
            sage: e = gr.canonical_edge()
            sage: gr.edge_is_canonical(e[0], e[1])
            True
            sage: gr.edge_is_canonical(e[1], e[0])
            False

        TESTS::

            sage: from admcycles.decorated_graph import stable_graphs
            sage: for (g, n) in [(0, 5), (1, 2), (3, 0)]:
            ....:     dim = 3 * g - 3 + n
            ....:     sgs = stable_graphs(g, n, dim)
            ....:     for r in range(1, dim + 1):
            ....:         for st in sgs[r]:
            ....:             perm = list(range(st.num_verts()))
            ....:             for _ in range(10):
            ....:                 shuffle(perm)
            ....:                 st2 = st.relabel(perm)
            ....:                 u, v = st.canonical_edge()
            ....:                 u2, v2 = st2.canonical_edge()
            ....:                 assert st2.edge_is_canonical(perm[u], perm[v])
            ....:                 assert st2.edge_is_canonical(u2, v2)
            ....:                 assert st2.edges_are_in_same_orbit(perm[u], perm[v], u2, v2), (st, perm)
        """
        if self._graph.num_edges() == 0 and not any(self._loops):
            raise ValueError('stable graph with no edge')

        partition, _, atom_id = self.vertex_partition()
        max_atom = len(partition) - 1

        max_loop = max(self._loops[v] for v in partition[max_atom])
        if max_loop:
            candidates = [v for v in partition[max_atom] if self._loops[v] == max_loop]
            if len(candidates) == 1:
                vmax = candidates[0]
                return (vmax, vmax)
            _, phi = self.canonical_label(certificate=True)
            vmax = max(candidates, key=lambda v: phi[v])
            return (vmax, vmax)

        max_atom_neighbor = 0
        for v in partition[max_atom]:
            if max_atom_neighbor == max_atom:
                break
            max_atom_neighbor = max(max_atom_neighbor, max(atom_id[w] for w in self._graph.neighbor_iterator(v)))

        candidates = [(u, v, self._graph.edge_label(u, v)) for u in partition[-1] for v in self._graph.neighbor_iterator(u) if atom_id[v] == max_atom_neighbor]
        max_edge = max(m for _, _, m in candidates)
        candidates = [(u, v) for u, v, m in candidates if m == max_edge]
        if len(candidates) == 1:
            return candidates[0]
        _, phi = self.canonical_label(certificate=True)
        return max(candidates, key=lambda x: (phi[x[0]], phi[x[1]]))

    def edge_is_canonical(self, u, v, check=True):
        r"""
        Return whether the edge ``(u, v)`` is canonical.

        TODO: test that edge_is_canonical consists of one orbit under automorphism group

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: g.canonical_edge() # random
            (0, 1)
            sage: g.edge_is_canonical(0, 1)
            True
            sage: g.edge_is_canonical(1, 0)
            True
        """
        if check:
            if self._graph.num_edges() == 0 and not any(self._loops):
                raise ValueError('stable graph with no edge')
            u, v = self._check_edge(u, v)

        # only perform some quick False
        # (quick True are done automatically)
        partition, _, atom_id = self.vertex_partition()
        max_atom = len(partition) - 1
        if atom_id[u] != max_atom or atom_id[v] > atom_id[u]:
            return False
        max_loop = max(self._loops[v] for v in partition[-1])
        if max_loop:
            if u != v or self._loops[u] != max_loop:
                return False
        elif atom_id[u] != atom_id[v]:
            uv_mult = self._graph.edge_label(u, v)
            if any(atom_id[w2] > atom_id[v] or (atom_id[w2] == atom_id[v] and self._graph.edge_label(w, w2) > uv_mult) for w in partition[-1] for w2 in self._graph.neighbor_iterator(w)):
                return False

        umax, vmax = self.canonical_edge()
        return self.edges_are_in_same_orbit(u, v, umax, vmax, oriented=True, check=check)

    def parent_graph(self, mutable=False):
        sg = self.copy(mutable=True)
        sg.contract_edge(*self.canonical_edge())
        if not mutable:
            sg.set_immutable()
        return sg

    # TODO: change the name
    def degenerate_nonsep(self, v):
        r"""
        Steal a genus at ``v`` to create a loop.
        """
        if not self._mutable:
            raise ValueError("immutable graph; use a copy")
        v = self._check_vertex(v)
        if not self._genera[v]:
            raise ValueError("no genus availabe at vertex v")
        self._genera[v] -= 1
        self._loops[v] += 1

    # TODO: change the name
    def degenerate_sep(self, v, mult, g, markings, loops, edges, check=True):
        r"""
        Degenerate vertex ``v`` into two vertices linked by an edge
        with multiplicty ``mult``. The created vertex steals
        genera ``g``, ``loops`` many loops and ``edges`` (given
        as pairs ``(v_neighbor, multiplicity)``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: sg = DecoratedGraph([0], [[2, 1]], [(0, 0, 1)], mutable=True)
            sage: sg.degenerate_sep(0, 2, 0, [2], 0, [])
            sage: sg
            DecoratedGraph([0, 0], [[1], [2]], [(0, 1, 2)], mutable=True)
        """
        if not self._mutable:
            raise ValueError("immutable graph")

        if check:
            v = self._check_vertex(v)
            if not isinstance(g, numbers.Integral):
                raise ValueError("invalid genera")
            g = int(g)
            if g < 0 or g > self._genera[v]:
                raise ValueError("invalid genera")
            if not isinstance(mult, numbers.Integral):
                raise ValueError("invalid multiplicity")
            mult = int(mult)
            if mult <= 0 or mult + loops - 1 > self._loops[v]:
                raise ValueError("invalid multiplicity")

        nv = len(self._genera)
        self._graph.add_vertex(nv)
        self._graph.add_edge(v, nv, mult)

        self._genera.append(g)
        self._genera[v] -= g

        self._markings.append([])
        for i in markings:
            self._markings[v].remove(i)
            self._markings[nv].append(i)

        self._loops.append(0)
        self._loops[v] -= mult + loops - 1
        self._loops[nv] = loops

        for w, m in edges:
            if check:
                if not isinstance(m, numbers.Integral):
                    raise ValueError("invalid edges")
                m = int(m)
                if m < 0:
                    raise ValueError("invalid edges")
                if not self._graph.has_edge(v, w):
                    raise ValueError("invalid edges")
            vw_mult = self._graph.edge_label(v, w)
            if m > vw_mult:
                raise ValueError("invalid edges")
            elif m == vw_mult:
                self._graph.delete_edge(v, w)
            else:
                self._graph.set_edge_label(v, w, vw_mult - m)
            self._graph.add_edge(nv, w, m)

    def _splitting_partitions(self, v, moduli):
        pass

    def _canonical_splitting_data(self, v):
        r"""
        Iterate through all the 5-tuples ``(mult, g, marking, loops, edges)``
        to be fed to :meth:`degenerate_sep`.

        If ``up_to_automorphism`` is set to ``True`` then only generate data up
        to the automorphism group. If ``skip_non_canonical`` is set to ``True``
        then ignores data that will not generate canonical degenerations.
        Though it is not guaranteed that the data will generate canonical
        degenerations.
        """
        # The vertex we create (corresponding to the data
        # (edges0, markings0, loops0)) must be a vertex in the maximal
        # partition in the target.
        # TODO: the second vertex (corresponding to the data
        # (edges1, markings1, loops1)) can not be too small. Implement
        # the proper bounds
        # TODO: in some instances, we could shortcut the iteration based on
        # stability and dimensions

        # v must be in the largest partition after the splitting. Hence, it
        # must be alone in partition[-1] because the splitting will necessarily
        # decrease the vertex features.
        partition, features, atom_id = self.vertex_partition()
        max_atom = len(partition) - 1
        if atom_id[v] != max_atom or len(partition[max_atom]) > 1:
            return
        snd_feature = None if len(features) == 1 else features[max_atom - 1]

        g = self._genera[v]
        loops = self._loops[v]
        markings = self._markings[v]
        neighbors = sorted(self._graph.neighbor_iterator(v))
        edge_mults = [self._graph.edge_label(v, w) for w in neighbors]

        # stability condition
        stab = 2 * g + 2 * loops + sum(edge_mults) + len(markings)
        dim = features[max_atom][1]
        assert stab >= 3
        if stab == 3:
            return

        # automorphisms (when required)
        group = self.automorphism_group()
        if not is_trivial_group(group):
            # compute the action of the stabilizer of v on neighbours
            gens = []
            for gen in group.stabilizer(v):
                gen = [gen(v) for v in neighbors]
                if gen != neighbors:  # not the identity
                    gens.append(gen)
            group = None
            if gens:
                group = PermutationGroup(gens, domain=neighbors)
                if is_trivial_group(group):
                    group = None
        else:
            group = None

        def split_edges():
            yield from vectors_mod_perm_group([0] * len(neighbors), edge_mults, group)

        def split_loops():
            return range(1, loops + 2)

        parts, marking_mults = to_exp_list(markings)

        def split_markings():
            if not markings:
                return iter([()])

            # the largest marking must go (as it is the first item in vertex features)
            return itertools.product(*(range(i == 0, c + 1) for i, c in enumerate(marking_mults)))

        def split_genus():
            return range(self._genera[v] + 1)

        # NOTE: all loops must go to the other vertex (the smaller one) because we put
        # priority on loops for canonical_edge
        loops = self._loops[v]
        l0 = 0
        for edges0_mults in split_edges():
            for markings0_mults in split_markings():
                for g0 in split_genus():
                    for mult in split_loops():
                        # check stability condition
                        l1 = loops - mult + 1
                        g1 = g - g0
                        edges1_mults = [m - m0 for m, m0 in zip(edge_mults, edges0_mults)]
                        markings1_mults = tuple([m - m0 for m, m0 in zip(marking_mults, markings0_mults)])
                        stab0 = mult + 2 * g0 + 2 * l0 + sum(edges0_mults) + sum(markings0_mults)
                        stab1 = mult + 2 * g1 + 2 * l1 + sum(edges1_mults) + sum(markings1_mults)
                        assert stab0 + stab1 == stab + 2
                        if stab0 >= 3 and stab1 >= 3:
                            dim0 = stab0 + g0 - 3
                            dim1 = stab1 + g1 - 3
                            assert dim == dim0 + dim1 + 1
                            markings0 = sum(((c,) * m for c, m in zip(parts, markings0_mults)), ())
                            markings1 = sum(((c,) * m for c, m in zip(parts, markings1_mults)), ())
                            mults0 = [m for m in edges0_mults if m]
                            mults0.append(mult)
                            mults0.sort()
                            mults0 = tuple(mults0)
                            mults1 = [m for m in edges1_mults if m]
                            mults1.append(mult)
                            mults1.sort()
                            mults1 = tuple(mults1)
                            new_feature0 = (markings0, dim0, g0, l0, mults0)
                            new_feature1 = (markings1, dim1, g1, l1, mults1)
                            if new_feature1 > new_feature0:
                                continue
                            # NOTE: we can not compare the full features since the
                            # multiplicities of snd_feature might change after splitting
                            if snd_feature is not None and new_feature0[:4] < snd_feature[:4]:
                                continue
                            if any(new_feature1[:4] < features[atom_id[w]][:4] for w, m in zip(neighbors, edges0_mults) if m):
                                continue
                            yield (mult, g0, markings0, l0, [(w, m) for w, m in zip(neighbors, edges0_mults) if m])

    def canonical_degenerations(self, mutable=False, verbose=False):
        r"""
        Iterate through the canonical degenerations of this stable graph.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: sg = DecoratedGraph([0, 0, 0, 0], [[2, 1], [4, 3], [], []], [(0, 2, 1), (1, 3, 1), (2, 3, 2)])
            sage: u, v = sg.canonical_edge()
            sage: sg2 = sg.copy(mutable=True)
            sage: sg2.contract_edge(u, v)
            sage: sg2.set_immutable()
            sage: assert(sg.canonical_label() in [sg3.canonical_label() for sg3 in sg2.canonical_degenerations()])
        """
        nv = self._graph.num_verts()
        if nv == 1:
            v = 0
        else:
            partition, features, atom_id = self.vertex_partition()
            # we must have a single vertex of maximal dimension
            # the dimension is the element at index 1 of vertex features
            if len(partition[-1]) > 1 or (features[-1][0] == () and features[-1][1] == features[-2][1]):
                return
            v = partition[-1][0]

        # loop creation
        if self._genera[v]:
            possibly_canonical = True
            if nv > 1 and len(features) > 1:
                markings, dimension, g, l, mults = features[-1]
                new_feature = (markings, dimension - 1, g - 1, l + 1, mults)
                if new_feature < features[-2]:
                    possibly_canonical = False
            if possibly_canonical:
                sg = self.copy(mutable=True)
                sg.degenerate_nonsep(v)
                if not mutable:
                    sg.set_immutable()
                if sg.edge_is_canonical(v, v, check=False):
                    yield sg
                elif verbose:
                    print('non canonical loop generation')
                    print('  self      = {}'.format(self))
                    print('  v         = {}'.format(v))

        # vertex splitting
        for mult, g0, markings0, loops0, edges0 in self._canonical_splitting_data(v):
            sg = self.copy(mutable=True)
            sg.degenerate_sep(v, mult, g0, markings0, loops0, edges0, check=False)
            if not mutable:
                sg.set_immutable()
            if sg.edge_is_canonical(nv, v, check=False):
                yield sg
            elif verbose:
                print('non canonical splitting')
                print('  self      = {}'.format(self))
                print('  v         = {}'.format(v))
                print('  mult      = {}'.format(mult))
                print('  markings0 = {}'.format(markings0))
                print('  loops0    = {}'.format(loops0))
                print('  edges0    = {}'.format(edges0))


class DecoratedGraphMorphism(SageObject):
    r"""
    Map between two decorated graphs obtained by contracting a certain number
    of edges and performing a relabelling of the vertices.

    Such a morphism is usually created from a given :class:`DecoratedGraph` using the
    methods :meth:`DecoratedGraph.relabelling_morphism` or
    :meth:`DecoratedGraph.edge_contraction_morphism`.

    As with permutations, morphisms are composed from left to right using the
    operator ``*``. In other words, morphisms should be thought as acting on
    the right.

    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
        sage: dom = DecoratedGraph([0, 0], [[], []], [(0, 0, 2), (0, 1, 3)])
        sage: codom = DecoratedGraph([1], [[]], [(0, 0, 3)])
        sage: DecoratedGraphMorphism(dom, codom, (0, 0), {(0, 0): {(0, 0): 1, (0, 1): 2}})
        DecoratedGraphMorphism(
            domain=DecoratedGraph([0, 0], [[], []], [(0, 1, 3), (0, 0, 2)]),
            codomain=DecoratedGraph([1], [[]], [(0, 0, 3)]),
            vertex_images=(0, 0),
            edge_preimages={(0, 0): {(0, 0): 1, (0, 1): 2}})
        sage: DecoratedGraphMorphism(dom, codom, (0, 0), {(0, 0): {(0, 0): 2, (0, 1): 1}})
        DecoratedGraphMorphism(
            domain=DecoratedGraph([0, 0], [[], []], [(0, 1, 3), (0, 0, 2)]),
            codomain=DecoratedGraph([1], [[]], [(0, 0, 3)]),
            vertex_images=(0, 0),
            edge_preimages={(0, 0): {(0, 0): 2, (0, 1): 1}})
    """
    __slot__ = ['_domain', '_codomain', '_vertex_images', '_edge_preimages', '_hash']

    def __init__(self, domain, codomain, vertex_images, edge_preimages, check=True):
        r"""
        INPUT:

        domain : a `~admcycles.decorated_graph.DecoratedGraph`

        codomain: a `~admcycles.decorated_graph.DecoratedGraph`

        vertex_images : list of length ``domain.num_verts()``
          the (surjective) map from the vertices of ``domain`` to the vertices of
          ``codomain``

        edge_preimages: dictionary of dictionaries
          the (injective) map from the edges of ``codomain`` to the edges of
          ``domain``. Dictionary whose keys are the edges in codomain (without
          multiplicity) and the values are dictionaries whose keys are edges in
          the domain and values the (non-zero) multiplicities.

        check: optional boolean (default is ``True``)
          whether to check that input is consistent
        """
        if not isinstance(domain, DecoratedGraph):
            raise ValueError

        self._domain = domain.copy(mutable=False)
        self._codomain = codomain.copy(mutable=False)
        self._vertex_images = tuple(vertex_images)
        self._edge_preimages = edge_preimages

        if check:
            self._check()

    def _check(self):
        if not isinstance(self._domain, DecoratedGraph):
            raise ValueError('invalid domain')
        if not isinstance(self._codomain, DecoratedGraph):
            raise ValueError('invalid codomain')
        if len(self._vertex_images) != self._domain.num_verts() or \
           not all(isinstance(v, numbers.Integral) and 0 <= v < self._codomain.num_verts() for v in self._vertex_images):
            raise ValueError('invalid vertex_images')
        if len(self._edge_preimages) != self._codomain.num_edges(multiplicities=False):
            raise ValueError('invalid edge_preimages')
        for (u1, v1), preimage in self._edge_preimages.items():
            if not self._codomain.has_edge(u1, v1) or u1 > v1 or not all(isinstance(m, numbers.Integral) for m in preimage.values()) or sum(preimage.values()) > self._codomain.edge_multiplicity(u1, v1):
                raise ValueError('invalid edge_preimages {}'.format(self._edge_preimages))
            if not all(self._domain.has_edge(u2, v2) and
                       u2 <= v2 and
                       m > 0 and
                       ((u1, v1) == (self._vertex_images[u2], self._vertex_images[v2]) or (u1, v1) == (self._vertex_images[v2], self._vertex_images[u2])) and
                       m <= self._domain.edge_multiplicity(u2, v2)
                       for (u2, v2), m in preimage.items()):
                raise ValueError('invalid edge_preimages')

    def __eq__(self, other):
        if type(self) is not type(other):
            raise TypeError('incomparable')
        return (self._domain == other._domain and
                self._codomain == other._codomain and
                self._vertex_images == other._vertex_images and
                self._edge_preimages == other._edge_preimages)

    def __ne__(self, other):
        if type(self) is not type(other):
            raise TypeError('incomparable')
        return (self._domain != other._domain or
                self._codomain != other._codomain or
                self._vertex_images != other._vertex_images or
                self._edge_preimages != other._edge_preimages)

    def __hash__(self):
        try:
            return self._hash
        except AttributeError:
            pass
        preimages = tuple(sorted((e, tuple(sorted(preimages.items()))) for e, preimages in self._edge_preimages.items()))
        self._hash = hash((self._domain, self._codomain, self._vertex_images, preimages))
        return self._hash

    def _repr_(self):
        edge_preimages_str = '{' + ', '.join('{e1}: {value}'.format(e1=e1, value='{' + ', '.join('{e2}: {mult}'.format(e2=e2, mult=self._edge_preimages[e1][e2]) for e2 in sorted(self._edge_preimages[e1])) + '}') for e1 in sorted(self._edge_preimages)) + '}'
        return 'DecoratedGraphMorphism(\n    domain={},\n    codomain={},\n    vertex_images={},\n    edge_preimages={})'.format(self._domain, self._codomain, self._vertex_images, edge_preimages_str)

    def domain(self):
        r"""
        Return the domain of this morphism

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0], [[1, 2], [3, 4]], [(0, 1, 2)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: m.domain()
            DecoratedGraph([0, 0], [[2, 1], [4, 3]], [(0, 1, 2)])
        """
        return self._domain

    def codomain(self):
        r"""
        Return the codomain of this morphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0], [[2, 1], [4, 3]], [(0, 1, 2)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: m.codomain()
            DecoratedGraph([0], [[4, 3, 2, 1]], [(0, 0, 1)])
        """
        return self._codomain

    def num_contracted_edges(self):
        r"""
        Return the number of contracted edges by this morphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 2), (1, 2, 2)])
            sage: g.relabelling_morphism([2, 1, 0]).num_contracted_edges()
            0
            sage: g.edge_contraction_morphism([(0, 1, 2)]).num_contracted_edges()
            2
        """
        return self._domain.num_edges() - self._codomain.num_edges()

    def is_relabelling(self):
        r"""
        Return whether this morphism is an automorphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 2), (1, 2, 2)])
            sage: g.relabelling_morphism([2, 1, 0]).is_relabelling()
            True
            sage: g.edge_contraction_morphism([(0, 1, 2)]).is_relabelling()
            False
        """
        return self._domain.num_edges() == self._codomain.num_edges()

    def vertex_image(self, v):
        r"""
        Return the image of the vertex ``v``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1, 0, 0], [[], [], [], []], [(0, 1, 2), (1, 2, 1), (1, 3, 2), (2, 3, 1), (3, 3, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1), (2, 3, 1), (3, 3, 1)])
            sage: m.vertex_image(1)
            0
        """
        v = self._domain._check_vertex(v)
        return self._vertex_images[v]

    def vertex_preimage(self, v):
        r"""
        Return the preimage of the vertex ``v``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1, 0, 0], [[], [], [], []], [(0, 1, 2), (1, 2, 1), (1, 3, 2), (2, 3, 1), (3, 3, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1), (2, 3, 1), (3, 3, 1)])
            sage: m.codomain()
            DecoratedGraph([1, 1], [[], []], [(0, 1, 3), (0, 0, 1)])
            sage: m.vertex_preimage(0)
            [0, 1]
            sage: m.vertex_preimage(1)
            [2, 3]
        """
        v = self._codomain._check_vertex(v)
        return [u for u in self._domain.vertices() if self._vertex_images[u] == v]

    def edge_preimage(self, u, v, check=True):
        if check:
            u, v = self._codomain._check_edge(u, v)
        return self._edge_preimages[(u, v)]

    def domain_vertex_partition(self):
        r"""
        Return the partition of the vertex domain induced by this morphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1, 0, 0], [[], [], [], []], [(0, 1, 2), (1, 2, 1), (1, 3, 2), (2, 3, 1), (3, 3, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1), (2, 3, 1), (3, 3, 1)])
            sage: m.domain_vertex_partition()
            [[0, 1], [2, 3]]
        """
        partition = [[] for _ in range(self._codomain.num_verts())]
        for u in self._domain.vertices():
            partition[self._vertex_images[u]].append(u)
        return partition

    def inverse(self):
        r"""
        Return the inverse of this morphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 1], [[], []], [(0, 1, 3)])
            sage: g.relabelling_morphism((1, 0)).inverse()
            DecoratedGraphMorphism(
                domain=DecoratedGraph([1, 0], [[], []], [(0, 1, 3)]),
                codomain=DecoratedGraph([0, 1], [[], []], [(0, 1, 3)]),
                vertex_images=(1, 0),
                edge_preimages={(0, 1): {(0, 1): 3}})
        """
        if not self.is_relabelling():
            raise ValueError('not invertible')

        nv = self._domain.num_verts()
        relabel_inv = [None] * nv
        for i in range(nv):
            relabel_inv[self._vertex_images[i]] = i

        # TODO: turn check to False
        return DecoratedGraphMorphism(self._codomain, self._domain, relabel_inv, {ee: {e: m} for e, preimages in self._edge_preimages.items() for ee, m in preimages.items()}, check=True)

    def remaining_edges(self):
        r"""
        Iterator through the non-contracted edges.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 1), (1, 1, 2), (0, 2, 2), (2, 2, 1)])
            sage: m = g.edge_contraction_morphism([(0, 2, 1), (2, 2, 1)])
            sage: sorted(m.remaining_edges())
            [(0, 1, 1), (0, 2, 1), (1, 1, 2)]
        """
        for edges in self._edge_preimages.values():
            for (u, v), m in edges.items():
                yield (u, v, m)

    def contracted_edges(self):
        r"""
        Return the list of contracted edges.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 1, 1), (1, 1, 2), (0, 2, 2), (2, 2, 1)])
            sage: m = g.edge_contraction_morphism([(0, 2, 1), (2, 2, 1)])
            sage: sorted(m.contracted_edges())
            [(0, 2, 1), (2, 2, 1)]
        """
        original_edges = set(self._domain.edges(multiplicities=False))
        for edges in self._edge_preimages.values():
            for (u, v), m1 in edges.items():
                m0 = self._domain.edge_multiplicity(u, v)
                if m0 != m1:
                    yield (u, v, m0 - m1)
                original_edges.remove((u, v))
        for u, v in original_edges:
            yield (u, v, self._domain.edge_multiplicity(u, v))

    def multiplicity(self):
        r"""
        Return the number of leg labelled morphisms represented by this
        decorated graph morphism.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
            sage: g1 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
            sage: DecoratedGraphMorphism(g1, g2, [0], {(0, 0): {(0, 0): 1}}).multiplicity()
            4

            sage: g1 = DecoratedGraph([0, 1], [[], []], [(0, 1, 1), (0, 0, 1)])
            sage: g2 = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: DecoratedGraphMorphism(g1, g2, [0, 1], {(0, 1): {(0, 1): 1}}).multiplicity()
            1

            sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
            sage: g2 = DecoratedGraph([1], [[]], [(0, 0, 1)])
            sage: DecoratedGraphMorphism(g1, g2, [0, 0], {(0, 0): {(0, 1): 1}}).multiplicity()
            6

            sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 1, 3)])
            sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: DecoratedGraphMorphism(g1, g2, [0, 0], {(0, 0): {(0, 1): 2}}).multiplicity()
            24

            sage: g1 = DecoratedGraph([0, 0], [[], []], [(0, 1, 1), (0, 0, 1), (1, 1, 1)])
            sage: g2 = DecoratedGraph([0], [[]], [(0, 0, 2)])
            sage: DecoratedGraphMorphism(g1, g2, [0, 0], {(0, 0): {(0, 0): 1, (1, 1): 1}}).multiplicity()
            8
        """
        mult = 1
        for U, V, M in self._codomain.edges():
            mult *= factorial(M)
            if U == V:
                mult *= 2 ** M

            preimage = self._edge_preimages[(U, V)]
            for (u, v), m in preimage.items():
                m0 = self._domain.edge_multiplicity(u, v)
                mult *= binomial(m0, m)
        return mult

    def permutation_is_domain_automorphism_stabilizer(self, perm, check=True):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
            sage: g = DecoratedGraph([0, 0, 0, 0, 0, 0],
            ....:                    [[], [], [], [], [], []],
            ....:                    [(0, 1, 1), (1, 2, 1), (2, 0, 1), (3, 4, 1), (4, 5, 1), (5, 3, 1),
            ....:                     (0, 3, 1), (1, 4, 1), (2, 5, 1)])
            sage: h = DecoratedGraph([0], [[]], [(0, 0, 3)])
            sage: mor = DecoratedGraphMorphism(g, h, [0] * 6, {(0, 0): {(0, 1): 1, (1, 2): 1, (0, 2): 1}})
            sage: sum(1 for perm in g.automorphism_group() if mor.domain_automorphism_action(perm) == mor)
            6
            sage: sum(mor.permutation_is_domain_automorphism_stabilizer(perm) for perm in g.automorphism_group())
            6

            sage: mor = DecoratedGraphMorphism(g, h, [0] * 6, {(0, 0): {(0, 3): 1, (1, 4): 1, (2, 5): 1}})
            sage: sum(1 for perm in g.automorphism_group() if mor.domain_automorphism_action(perm) == mor)
            12
            sage: sum(mor.permutation_is_domain_automorphism_stabilizer(perm) for perm in g.automorphism_group())
            12
        """
        if check:
            if self.domain().relabel(perm) != self.domain():
                raise ValueError('not an automorphism')

        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        return (all(self._vertex_images[v] == self._vertex_images[perm[v]] for v in self._domain.vertices()) and
                 all(preimages == {_edge(perm[u1], perm[v1]): m for (u1, v1), m in preimages.items()} for (u2, v2), preimages in self._edge_preimages.items()))

    def domain_automorphism_action(self, perm, check=True):
        r"""
        Precompose by an automorphism of the domain.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
            sage: g = DecoratedGraph([0, 0, 0, 0, 0, 0],
            ....:                    [[], [], [], [], [], []],
            ....:                    [(0, 1, 1), (1, 2, 1), (2, 0, 1), (3, 4, 1), (4, 5, 1), (5, 3, 1),
            ....:                     (0, 3, 1), (1, 4, 1), (2, 5, 1)])
            sage: h = DecoratedGraph([0], [[]], [(0, 0, 4)])
            sage: mor = DecoratedGraphMorphism(g, h, [0] * 6, {(0, 0): {(0, 1): 1, (1, 2): 1, (1, 4): 1, (4, 5): 1}})
            sage: mor.domain_automorphism_action([1, 2, 0, 4, 5, 3])
            DecoratedGraphMorphism(
                domain=DecoratedGraph([0, 0, 0, 0, 0, 0], [[], [], [], [], [], []], [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 4, 1), (2, 5, 1), (3, 4, 1), (3, 5, 1), (4, 5, 1)]),
                codomain=DecoratedGraph([0], [[]], [(0, 0, 4)]),
                vertex_images=(0, 0, 0, 0, 0, 0),
                edge_preimages={(0, 0): {(0, 2): 1, (1, 2): 1, (2, 5): 1, (3, 5): 1}})
        """
        if check:
            if self.domain().relabel(perm) != self.domain():
                raise ValueError('not an automorphism')

        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        vertex_images = tuple(self._vertex_images[perm[v]] for v in self._domain.vertices())
        edge_preimages = {(u2, v2): {_edge(perm[u1], perm[v1]): m for (u1, v1), m in preimages.items()}
                                     for (u2, v2), preimages in self._edge_preimages.items()}
        return DecoratedGraphMorphism(self._domain, self._codomain, vertex_images, edge_preimages)


def trivial_decorated_graph(g, markings):
    r"""
    Return the trivial stable graph with the given genus ``g`` and ``markings``.

    EXAMPLES::

        sage: from admcycles.decorated_graph import trivial_decorated_graph
        sage: trivial_decorated_graph(2, 0)
         DecoratedGraph([2], [[]], [])
        sage: trivial_decorated_graph(0, 3)
        DecoratedGraph([0], [[3, 2, 1]], [])
        sage: trivial_decorated_graph(0, [1, 1, 1])
        DecoratedGraph([0], [[1, 1, 1]], [])
    """
    if not isinstance(g, numbers.Integral) or g < 0:
        raise ValueError('invalid genus g')
    if isinstance(markings, (tuple, list)):
        markings = sorted(map(int, markings), reverse=True)
    elif isinstance(markings, numbers.Integral):
        markings = list(range(markings, 0, -1))
    else:
        raise TypeError('invalid markings')
    if 3 * g - 3 + len(markings) < 0:
        raise ValueError('unstable data')
    return DecoratedGraph([g], [markings])


def stable_graphs(g, markings, rmax):
    r"""
    Return the list of stable graphs of genus ``g``, given ``markings`` up to
    dimension ``rmax``.

    The output is a list of lists, where each bucket corresponds to the
    decorated graphs of given dimension. This function is similar to
    :func:`admcycles.admcycles.list_strata` but returns a list of lists of
    :class:`DecoratedGraph` rather than a list of
    :class:`admcycles.stable_graph.StableGraph`.

    EXAMPLES::

        sage: from admcycles.decorated_graph import stable_graphs

    Genus zero::

        sage: for n in range(3, 8):
        ....:     print(0, n, list(map(len, stable_graphs(0, n, -3 + n))))
        0 3 [1]
        0 4 [1, 3]
        0 5 [1, 10, 15]
        0 6 [1, 25, 105, 105]
        0 7 [1, 56, 490, 1260, 945]

    Genus 1::

        sage: for n in range(1, 6):
        ....:     print(1, n, list(map(len, stable_graphs(1, n, n))))
        1 1 [1, 1]
        1 2 [1, 2, 2]
        1 3 [1, 5, 10, 7]
        1 4 [1, 12, 43, 68, 39]
        1 5 [1, 27, 171, 470, 610, 297]

    Genus 2::

        sage: for n in range(0, 5):
        ....:     print(2, n, list(map(len, stable_graphs(2, n, 3 + n))))
        2 0 [1, 2, 2, 2]
        2 1 [1, 2, 5, 5, 3]
        2 2 [1, 4, 13, 24, 23, 10]
        2 3 [1, 9, 40, 112, 179, 156, 58]
        2 4 [1, 20, 134, 526, 1262, 1794, 1406, 465]

    Genus 3::

        sage: for n in range(0, 3):
        ....:     print(3, n, list(map(len, stable_graphs(3, n, 6 + n))))
        3 0 [1, 2, 5, 9, 12, 8, 5]
        3 1 [1, 3, 10, 26, 44, 51, 34, 12]
        3 2 [1, 6, 27, 91, 216, 350, 370, 228, 66]

    Genus 4::

        sage: for n in range(0, 2):
        ....:     print(4, n, list(map(len, stable_graphs(4, n, 9 + n))))
        4 0 [1, 3, 7, 21, 43, 75, 89, 81, 42, 17]
        4 1 [1, 4, 17, 57, 161, 344, 565, 657, 534, 259, 67]

    The big ones::

        sage: g=0; n=8; print(list(map(len, stable_graphs(g, n, 3 * g - 3 + n)))) # long time ~ 11 secs
        [1, 119, 1918, 9450, 17325, 10395]
        sage: g=1; n=6; print(list(map(len, stable_graphs(g, n, 3 * g - 3 +n)))) # long time ~ 6 secs
        [1, 58, 634, 2802, 6200, 6780, 2865]
        sage: g=2; n=5; print(list(map(len, stable_graphs(g, n, 3 * g - 3 +n)))) # not tested ~ 26 secs
        [1, 43, 457, 2495, 8373, 17528, 22290, 15770, 4725]
        sage: g=3; n=3; print(list(map(len, stable_graphs(g, n, 3 * g - 3 +n)))) # long time ~ 6 secs
        [1, 13, 82, 361, 1132, 2489, 3744, 3649, 2086, 535]
        sage: g=4; n=2; print(list(map(len, stable_graphs(g, n, 3 * g - 3 + n)))) # not tested ~ 17 secs
        [1, 8, 46, 202, 705, 1919, 3999, 6200, 6890, 5188, 2368, 511]
        sage: g=5; n=0; print(list(map(len, stable_graphs(g, n, 3 * g - 3 + n)))) # long time ~ 6 secs
        [1, 3, 11, 34, 100, 239, 492, 784, 1002, 926, 632, 260, 71]
    """
    if not isinstance(g, numbers.Integral) or not isinstance(rmax, numbers.Integral):
        raise ValueError('invalid input')
    g = int(g)
    rmax = int(rmax)
    if g < 0 or rmax < 0:
        raise ValueError('invalid input')
    graphs = [[trivial_decorated_graph(g, markings)]]
    n = graphs[0][0].num_markings()
    if rmax > 3 * g - 3 + n:
        raise ValueError('invalid argument r')
    for r in range(1, rmax + 1):
        graphs.append([])
        for g in graphs[-2]:
            graphs[-1].extend(g.canonical_degenerations())
    return graphs
