r"""
DecoratedGraphPolynomials to decorate pre-stable graphs

The :class:`Exponent` and :class:`DecoratedGraphPolynomial` below are intended to replace the
:class:`~admcycles.admcycles.KappaPsiPolynomial` class. It uses the
:class:`~admcycles.decorated_graph.DecoratedGraph`.

.. TODO:

    Rather than the pair (stage_graph, moduli) pass a list of socle degrees as
    arguments in all algebra related functions.
"""

import itertools
import numbers
from collections import defaultdict

from sage.misc.misc_c import prod

from sage.structure.sage_object import SageObject

from sage.arith.power import generic_power
from sage.arith.misc import binomial

from sage.combinat.partition import Partitions

from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ

from sage.combinat.integer_vector_weighted import WeightedIntegerVectors

from .moduli import get_moduli, socle_degree, MODULI_ST, _moduli_to_str
from .decorated_graph import to_exp_list
from .integer_list import integer_lists_lex, orbit_representatives
from .symmetric_functions import get_basis, dict_add_inplace, dict_linear_combination, VectorPartition, vector_partitions_v, _basis_to_str, BASIS_MONOMIAL, tuple_basis, list_add_inplace


def tuple_add(t1, t2):
    if not t1:
        return t2
    if not t2:
        return t1
    t = [x + y for x, y in zip(t1, t2)]
    t.extend(t1[len(t):])
    t.extend(t2[len(t):])
    return tuple(t)


def dict_lex_cmp(d1, d2):
    indices1 = sorted(d1)
    indices2 = sorted(d2)
    i = 0
    while i < len(indices1) and i < len(indices2):
        if indices1[i] < indices2[i]:
            return 1
        if indices1[i] > indices2[i]:
            return -1
        key = indices1[i]
        if d1[key] < d2[key]:
            return -1
        if d1[key] > d2[key]:
            return 1
        i += 1
    if len(indices1) < len(indices2):
        return -1
    if len(indices1) > len(indices2):
        return 1

    return 0


# TODO: the datastructure is not optimal. We need a fast access to the list
# of used vertices/edges.
# It would already be better if keys were always vertices.
# Single dict with values v -> (kappa at v, psi_leg at v, psi_edge at v)?
# (and use a global trivial tuple and VectorPartition?)
# where we duplicate edge information
# (would also be more efficient to compute the local degree at v, see in the function
#  degree below)
class Exponent:
    r"""
    Exponent corresponding to a monomial in a polynomial decoration of a stable
    graph.

    This exponent class holds 3 dictionaries attributes: ``kappa``, ``psi_leg``,
    ``psi_edge``
    - ``kappa`` encodes kappa classes at vertices. Keys are vertices
      (non-negative integers), values are ``tuple``.
    - ``psi_leg`` encodes psi classes on legs. Keys are pairs ``(v, l)``
      where ``v`` is a vertex and ``l`` a leg class. Values are
      non-empty ``VectorPartition`` of degree one (aka partition).
    - ``psi_edge`` encodes psi classes on edges. Keys are edges ``(u, v)``
      (with ``u < v``). Values are non-empty ``VectorPartition``. If a
      loop we ask furthermore for the partition to be strict.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
        sage: e = Exponent(kappa={0: (1,)},
        ....:              psi_leg={(2, 1): VectorPartition('(3)^2(1)')},
        ....:              psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)')})
        sage: e
        Exponent(kappa={0: (1,)},
                 psi_leg={(2, 1): VectorPartition('(3)^2(1)')},
                 psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)')})
    """
    __slots__ = ['kappa', 'psi_leg', 'psi_edge', '_hash']

    def __init__(self, kappa=None, psi_leg=None,
                 psi_edge=None, check=False):

        self.kappa = kappa if kappa is not None else {}

        self.psi_leg = psi_leg if psi_leg is not None else {}
        self.psi_edge = psi_edge if psi_edge is not None else {}

        if check:
            self._check()

    @staticmethod
    def _from_kappa_psi_monomial(stgraph, monomial):
        r"""
        Create an exponent from the kappa-psi monomial ``monomial`` on the stable graph ``stgraph``.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: from admcycles.stable_graph import StableGraph
            sage: stgraph = StableGraph([2, 2], [[1, 2, 3, 4, 5, 6, 8], [7, 9]],
            ....:                       [(2, 3), (4, 5), (6, 7), (8, 9)])

            sage: monom = ([[0,1], []], {})
            sage: Exponent._from_kappa_psi_monomial(stgraph, monom)
            Exponent(kappa={0: (0, 1)})

            sage: monom = ([[], []], {1: 1})
            sage: Exponent._from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_leg={(0, 1): VectorPartition('(1)')})

            sage: monom = ([[], []], {2: 1})
            sage: Exponent._from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_edge={(0, 0): VectorPartition('(1,0)')})

            sage: monom = ([[], []], {6: 1, 8:1})
            sage: Exponent._from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_edge={(0, 1): VectorPartition('(1,0)^2')})
        """
        from .decorated_graph import DecoratedGraph
        dg, edge_to_legs = DecoratedGraph._from_stable_graph(stgraph)

        mkappa, mpsi = monomial

        kappa = {}
        for v, kappav in enumerate(mkappa):
            if kappav:
                gv = dg._genera[v]
                nv = dg.degree(v)
                dimv = int(3 * gv - 3 + nv)
                kappa[v] = tuple(map(int, kappav))

        psi_leg = {}
        for v in dg.vertices():
            for l in dg.markings(v):
                if l in mpsi:
                    psi_leg[v, l] = VectorPartition([(mpsi[l],)])

        psi_edge = {}
        for u, v in dg.edges(loops=False, multiplicities=False):
            exp = []
            for (l0, l1) in edge_to_legs[u, v]:
                if l0 in mpsi or l1 in mpsi:
                    exp.append((mpsi.get(l0, 0), mpsi.get(l1, 0)))
            if exp:
                vp = VectorPartition(exp)
                if u == v:
                    vp = vp.to_partition_partition()
                psi_edge[u, v] = vp

        for v in dg.vertices():
            if not dg._loops[v]:
                continue
            exp = []
            for (l0, l1) in edge_to_legs[v, v]:
                if l0 in mpsi or l1 in mpsi:
                    e0 = mpsi.get(l0, 0)
                    e1 = mpsi.get(l1, 0)
                    if e0 >= e1:
                        exp.append((e0, e1))
                    else:
                        exp.append((e1, e0))
            if exp:
                psi_edge[v, v] = VectorPartition(exp)

        # TODO: set check=False below
        return Exponent(kappa, psi_leg, psi_edge, check=True)

    def _check(self, decorated_graph=None):
        r"""
        Test coherence with the given ``decorated_graph`` and ``moduli``.

        TESTS:

        Test that vanishing is correctly dectected::
        """
        if not isinstance(self.kappa, dict) or not isinstance(self.psi_leg, dict) or not isinstance(self.psi_edge, dict):
            raise ValueError('non dictionary attribute')

        for v, e in self.kappa.items():
            if decorated_graph is not None:
                decorated_graph._check_vertex(v)
            elif not isinstance(v, numbers.Integral) or v < 0:
                raise ValueError("invalid vertex {!r} in kappa".format(v))
            if not isinstance(e, tuple) or not all(x >= 0 for x in e) or not e or not e[-1]:
                raise TypeError("invalid exponent {!r} in kappa at vertex v={}".format(e, v))

        for (v, l), e in self.psi_leg.items():
            if decorated_graph is not None:
                decorated_graph._check_vertex(v)
            elif not isinstance(v, numbers.Integral) or v < 0:
                raise ValueError("invalid vertex v={!r} in psi_leg".format(v))
            if not isinstance(l, numbers.Integral) or l < 0 or (decorated_graph is not None and l not in decorated_graph._markings[v]):
                raise TypeError("invalid leg l={!r} in at v={!r} in psi_leg".format(l, v))
            if not isinstance(e, VectorPartition) or not e or e.degree() != 1:
                raise ValueError("invalid exponent e={!r} in psi_leg at vertex v={}".format(e, v))

        for (u, v), e in self.psi_edge.items():
            if decorated_graph is not None:
                u, v = decorated_graph._check_edge(u, v)
            elif not isinstance(u, numbers.Integral) or not isinstance(v, numbers.Integral) or u < 0 or v < u:
                raise TypeError("invalid edge ({!r}, {!r}) in psi_edge".format(u, v))
            if not isinstance(e, VectorPartition) or not e or e.degree() != 2:
                raise ValueError("invalid exponent {!r} in psi_edge at edge=({}, {})".format(e, u, v))
            if u == v and not e.is_partition_partition():
                raise ValueError("invalid exponent {!r} in psi_edge at edge=({}, {})".format(e, u, v))

    def __repr__(self):
        s = []
        if self.kappa:
            s.append('kappa={}'.format(self.kappa))
        if self.psi_leg:
            s.append('psi_leg={}'.format(self.psi_leg))
        if self.psi_edge:
            s.append('psi_edge={}'.format(self.psi_edge))
        return 'Exponent(' + ', '.join(s) + ')'

    def __bool__(self):
        r"""
        Return whether this exponent is non-zero.
        """
        return bool(self.kappa or self.psi_leg or self.psi_edge)

    # TODO: figure out whether we want len(...)
    def __len__(self):
        return len(self.kappa) + len(self.psi_leg) + len(self.psi_edge)

    def str(self, unicode=False):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent
            sage: Exponent(kappa={0: (1,), 1: (1,), 2: (0, 2, 1, 0, 1)}).str()
            '(kappa_1)_0*(kappa_1)_1*(kappa_2^2*kappa_3*kappa_5)_2'
        """
        if unicode:
            kappa_name = "κ"
            psi_name = "ψ"
            index_prefix = ""
            exponent_prefix = ""
            indices = "₀₁₂₃₄₅₆₇₈₉"
            exponents = "⁰¹²³⁴⁵⁶⁷⁸⁹"
        else:
            kappa_name = "kappa"
            psi_name = "psi"
            index_prefix = "_"
            exponent_prefix = "^"
            indices = exponents = "0123456789"

        def num_str(n, digits_str, minus='-'):
            if n < 0:
                raise ValueError
            elif n == 0:
                return digits_str[0]
            else:
                return ''.join(digits_str[d] for d in reversed(ZZ(n).digits(10)))

        result = []
        for v, e in self.kappa.items():
            kappa_str = []
            for deg, power in enumerate(e):
                if not power:
                    continue
                deg += 1
                kappa_str.append(kappa_name + index_prefix + num_str(deg, indices) + (exponent_prefix + num_str(power, exponents) if power != 1 else ''))
            result.append(('({})' + index_prefix + '{}').format('*'.join(kappa_str), num_str(v, indices)))

        for (v, l), mp in self.psi_leg.items():
            result.append(psi_name + index_prefix + 'leg({},{})[{}]'.format(v, l, mp.str()))

        for (u, v), mp in self.psi_edge.items():
            result.append(psi_name + index_prefix + 'edge({},{})[{}]'.format(u, v, mp.str()))

        return '*'.join(result)

    def degree(self, v=None):
        r"""
        Return the total degree of this exponent.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: Exponent().degree()
            0
            sage: Exponent(kappa={0: (0, 1), 1: (2, 2)}).degree()
            8
            sage: e = Exponent(kappa={0: (0, 2)},
            ....:              psi_leg={(0, 0): VectorPartition('(1)'), (2, 1): VectorPartition('(3)^2(1)')},
            ....:              psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)'),
            ....:                        (1, 1): VectorPartition('(2,0)(1,1)')})
            sage: e.degree()
            23
            sage: e.degree(0)
            9
            sage: e.degree(1)
            7
            sage: e.degree(2)
            7
            sage: e.degree(3)
            0
        """
        if v is None:
            return (sum((i + 1) * d for e in self.kappa.values() for i, d in enumerate(e)) +
                    sum(vp.sum_sum() for vp in self.psi_leg.values()) +
                    sum(vp.sum_sum() for vp in self.psi_edge.values()))
        else:
            ans = 0
            if v in self.kappa:
                ans += sum((i + 1) * d for i, d in enumerate(self.kappa[v]))
            for (u, l), vp in self.psi_leg.items():
                if u == v:
                    ans += vp.sum_sum()
            for (u1, u2), vp in self.psi_edge.items():
                if u1 == u2 == v:
                    ans += vp.sum_sum()
                elif u1 == v:
                    ans += vp.sum()[0]
                elif u2 == v:
                    ans += vp.sum()[1]
            return ans

    def num_verts(self):
        if not self:
            return 0
        max_vertex = 0
        if self.kappa:
            max_vertex = max(self.kappa)
        if self.psi_edge:
            max_vertex = max(max_vertex, max(max(u, v) for u, v in self.psi_edge))
        if self.psi_leg:
            max_vertex = max(max_vertex, max(u for u, i in self.psi_leg))
        return max_vertex + 1

    # TODO: maybe this is something we want to cache?
    # TODO: we should be using a sparse datastructure here as sage ETuple
    #       (if the latter had no _length attribute)
    def degrees(self, nv=None, kappa=True, psi_leg=True, psi_edge=True):
        r"""
        Return the degree at each vertex as a list.

        INPUT:

        nv: optional integer
            the number of vertices in the underlying graph

        kappa: boolean (default ``True``)
               whether to include contribution of kappa decoration

        psi_leg: boolean (default ``True``)
                 whether to include contribution of psi_leg decoration

        psi_edge: boolean (default ``True``)
                  whether to include contribution of psi_edge decoration

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: Exponent(kappa={0: (0, 1), 1: (2, 2)}).degrees()
            [2, 6]
            sage: e = Exponent(kappa={0: (0, 2)},
            ....:              psi_leg={(0, 0): VectorPartition('(1)'), (2, 1): VectorPartition('(3)^2(1)')},
            ....:              psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)'),
            ....:                        (1, 1): VectorPartition('(2,0)(1,1)')})
            sage: e.degrees()
            [9, 7, 7]
            sage: e.degrees(5)
            [9, 7, 7, 0, 0]
            sage: e.degrees(kappa=False)
            [5, 7, 7]
        """
        if not self:
            return [0] * nv if nv is not None else []

        if nv is None:
            nv = self.num_verts()

        ans = [0] * nv
        if kappa:
            for v, exp in self.kappa.items():
                ans[v] += sum((i + 1) * d for i, d in enumerate(exp))
        if psi_leg:
            for (u, l), vp in self.psi_leg.items():
                ans[u] += vp.sum_sum()
        if psi_edge:
            for (u1, u2), vp in self.psi_edge.items():
                x, y = vp.sum()
                ans[u1] += x
                ans[u2] += y
        return ans

    def __eq__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return (self.kappa == other.kappa and
                self.psi_leg == other.psi_leg and
                self.psi_edge == other.psi_edge)

    def __ne__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return (self.kappa != other.kappa or
                self.psi_leg != other.psi_leg or
                self.psi_edge != other.psi_edge)

    def _cmp_(self, other):
        r"""
        Return the lexicographic comparison between ``self`` and ``other``.
        """
        if type(self) is not type(other):
            return NotImplemented

        vertices = set().union(self.kappa, other.kappa)
        vertices.update(i for i, j in self.psi_edge)
        vertices.update(j for i, j in self.psi_edge)
        vertices.update(i for i, j in other.psi_edge)
        vertices.update(j for i, j in other.psi_edge)
        legs = defaultdict(set)
        for i, l in self.psi_leg:
            legs[i].add(l)
            vertices.add(i)
        for i, l in other.psi_leg:
            legs[i].add(l)
            vertices.add(i)
        vertices = sorted(vertices)

        for v in vertices:
            if v in self.kappa:
                if v in other.kappa:
                    if self.kappa[v] < other.kappa[v]:
                        return -1
                    if self.kappa[v] > other.kappa[v]:
                        return 1
                else:
                    return 1
            else:
                return -1

    def __lt__(self, other):
        return self._cmp_(other) < 0

    def __le__(self, other):
        return self._cmp_(other) <= 0

    def __gt__(self, other):
        return self._cmp_(other) > 0

    def __ge__(self, other):
        return self._cmp_(other) >= 0

    def vanishes(self, decorated_graph, moduli=MODULI_ST):
        r"""
        Test whether this exponent vanishes on the given ``decorated_graph``.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.decorated_graph_polynomial import kappa_exponent, psi_leg_exponent, psi_edge_exponent
            sage: g = DecoratedGraph([0, 1], [[1, 1, 2], []], [(0, 1, 2), (1, 1, 1)])

        We have (g_0, n_0) = (0, 5) hence socle degree 2::

            sage: [kappa_exponent(0, r).vanishes(g) for r in range(1, 5)]
            [False, False, True, True]
            sage: (kappa_exponent(0, 1) + psi_leg_exponent(0, 1)).vanishes(g)
            False
            sage: (kappa_exponent(0, 1) + 2 * psi_leg_exponent(0, 1)).vanishes(g)
            True
            sage: psi_leg_exponent(0, 1, [2]).vanishes(g)
            False
            sage: psi_leg_exponent(0, 1, [3]).vanishes(g)
            True

        And (g_1, n_1) = (1, 4) hence socle degree 4::

            sage: [kappa_exponent(1, r).vanishes(g) for r in range(1, 6)]
            [False, False, False, False, True]
            sage: (kappa_exponent(1, 2) + psi_edge_exponent(1, 1)).vanishes(g)
            False
            sage: (kappa_exponent(1, 2) + psi_edge_exponent(1, 1) + psi_edge_exponent(0, 1)).vanishes(g)
            False
            sage: (kappa_exponent(1, 1) + psi_edge_exponent(0, 1)).vanishes(g)
            False
            sage: (kappa_exponent(1, 2) + psi_edge_exponent(0, 1, [1, 3])).vanishes(g)
            True
            sage: (kappa_exponent(1, 2) + psi_edge_exponent(0, 1, [2, 1])).vanishes(g)
            False
        """
        if decorated_graph is not None:
            # degree constraint
            deg = self.degrees(decorated_graph.num_verts())
            for v in decorated_graph.vertices():
                d = deg[v]
                gv = decorated_graph._genera[v]
                nv = decorated_graph.degree(v, check=False)
                if d > socle_degree(gv, nv, moduli):
                    return True

            # monomial lengths
            for (v, l), exp in self.psi_leg.items():
                if len(exp) > decorated_graph.marking_multiplicity(l, v, check=False):
                    return True
            for (u, v), exp in self.psi_edge.items():
                if len(exp) > decorated_graph.edge_multiplicity(u, v, check=False):
                    return True

        return False

    def sum_vanishes(self, *args, decorated_graph=None, g=None, n=None, moduli=MODULI_ST):
        r"""
        Return whether adding self and other (ie multiplying monomials) produces
        an exponent that vanishes on ``decorated_graph`` with the given ``moduli``.

        INPUT:

        args: other exponents

        decorated_graph: an optional decorated graph

        moduli: an optional moduli
        """
        if (g is None or n is None) and decorated_graph is None:
            return False

        if g is None:
            g = decorated_graph.genus()
        if n is None:
            n = decorated_graph.num_markings()

        if decorated_graph is None:
            nv = 3 * g - 3 + n
        else:
            nv = decorated_graph.num_verts()

        degrees = self.degrees(nv)
        for exp in args:
            list_add_inplace(degrees, exp.degrees(nv))

        if sum(degrees) > socle_degree(g, n, moduli):
            return True

        if decorated_graph is None:
            return False

        for v in range(nv):
            if degrees[v] > socle_degree(decorated_graph._genera[v], decorated_graph.degree(v, check=False), moduli):
                return True

        return False

    def __add__(self, other):
        r"""
        Adding exponent (corresponding to monomial multiplication in a *multiplicative basis*)

        TESTS::

            sage: from admcycles.decorated_graph_polynomial import kappa_exponent, psi_leg_exponent, psi_edge_exponent
            sage: kappa_exponent(0, 1) + psi_leg_exponent(0, 1) + psi_edge_exponent(0, 1) + psi_edge_exponent(0, 0)
            Exponent(kappa={0: (1,)}, psi_leg={(0, 1): VectorPartition('(1)')}, psi_edge={(0, 1): VectorPartition('(1,0)'), (0, 0): VectorPartition('(1,0)')})
        """
        if type(self) is not type(other):
            raise TypeError

        ans = Exponent.__new__(Exponent)

        ans.kappa = self.kappa.copy()
        for vertex, value in other.kappa.items():
            if vertex not in ans.kappa:
                ans.kappa[vertex] = value
            else:
                ans.kappa[vertex] = tuple_add(ans.kappa[vertex], value)

        ans.psi_leg = self.psi_leg.copy()
        for key, value in other.psi_leg.items():
            if key in ans.psi_leg:
                ans.psi_leg[key] = self.psi_leg[key] + value
            else:
                ans.psi_leg[key] = value

        ans.psi_edge = self.psi_edge.copy()
        for key, value in other.psi_edge.items():
            if key in ans.psi_edge:
                ans.psi_edge[key] = self.psi_edge[key] + value
            else:
                ans.psi_edge[key] = value

        return ans

    # NOTE: we do not check for vanishing here! Should we?
    # TODO: use the underlying decorated graph to bound the monomial product
    def add_monomial(self, other, decorated_graph=None, base_ring=QQ, check=True):
        r"""
        Return the dictionary that expresses the product of these two exponents in the monomial basis.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: Exponent(kappa={0: (1,)}).add_monomial(Exponent(kappa={0: (0,1)}))
            {Exponent(kappa={0: (1, 1)}): 1}
            sage: e1 = Exponent(psi_leg={(0, 1): VectorPartition('(1)^3)')})
            sage: e2 = Exponent(psi_leg={(0, 1): VectorPartition('(2)')})
            sage: e1.add_monomial(e2) == {Exponent(psi_leg={(0, 1): VectorPartition('(2)(1)^3')}): 1,
            ....:                         Exponent(psi_leg={(0, 1): VectorPartition('(3)(1)^2')}): 1}
            True
        """
        if type(self) is not type(other):
            raise TypeError

        # For each possible vertex and half edge we get a dictionary and we need to take
        # the product over all that
        # The kappa part is a bit special since we got a single value per type
        # TODO: for psis we could share dictionaries whenever the key is not
        # both present in self and other
        ans = {}

        kappa = self.kappa.copy()
        for vertex, value in other.kappa.items():
            if vertex not in kappa:
                kappa[vertex] = value
            else:
                kappa[vertex] = tuple_add(kappa[vertex], value)

        one = base_ring.one()

        psi_leg_keys = set(self.psi_leg)
        psi_leg_keys.update(other.psi_leg)
        psi_leg_keys = list(psi_leg_keys)
        psi_leg_values = []
        for key in psi_leg_keys:
            if key in self.psi_leg and key in other.psi_leg:
                if decorated_graph is not None:
                    v, l = key
                    n = decorated_graph.marking_multiplicity(l, v, check=check)
                else:
                    n = None
                psi_leg_values.append(self.psi_leg[key].monomial_product(other.psi_leg[key], n).items())
            elif key in self.psi_leg and key not in other.psi_leg:
                psi_leg_values.append(((self.psi_leg[key], one),))
            elif key not in self.psi_leg and key in other.psi_leg:
                psi_leg_values.append(((other.psi_leg[key], one),))
            else:
                raise RuntimeError

        psi_edge_keys = set(self.psi_edge)
        psi_edge_keys.update(other.psi_edge)
        psi_edge_keys = list(psi_edge_keys)
        psi_edge_values = []
        for key in psi_edge_keys:
            if key in self.psi_edge and key in other.psi_edge:
                if decorated_graph is not None:
                    u, v = key
                    n = decorated_graph.edge_multiplicity(u, v, check=check)
                else:
                    n = None
                if key[0] == key[1]:
                    psi_edge_values.append(self.psi_edge[key].wreath_monomial_product(other.psi_edge[key], n).items())
                else:
                    psi_edge_values.append(self.psi_edge[key].monomial_product(other.psi_edge[key], n).items())
            elif key in self.psi_edge and key not in other.psi_edge:
                psi_edge_values.append(((self.psi_edge[key], one),))
            elif key not in self.psi_edge and key in other.psi_edge:
                psi_edge_values.append(((other.psi_edge[key], one),))
            else:
                raise RuntimeError

        terms = itertools.product(itertools.product(*psi_leg_values), itertools.product(*psi_edge_values))
        ans = {}
        for (psi_leg, psi_edge) in terms:
            exp = Exponent.__new__(Exponent)
            exp.kappa = kappa
            exp.psi_leg = dict(zip(psi_leg_keys, (vp for vp, coeff in psi_leg)))
            exp.psi_edge = dict(zip(psi_edge_keys, (vp for vp, coeff in psi_edge)))
            coeff = one
            if psi_leg:
                coeff *= prod(coeff for vp, coeff in psi_leg)
            if psi_edge:
                coeff *= prod(coeff for vp, coeff in psi_edge)
            ans[exp] = coeff

        return ans

    def __rmul__(self, other):
        if type(self) is not Exponent:
            raise TypeError
        if not isinstance(other, numbers.Integral):
            raise TypeError
        if other < 0:
            raise ValueError
        if not other:
            return Exponent()
        elif other == 1:
            return self
        elif other == 2:
            return self + self
        raise NotImplementedError

    # TODO: this is way too slow
    def __hash__(self):
        try:
            return self._hash
        except AttributeError:
            pass
        kappa = tuple(sorted(self.kappa.items()))
        legs = tuple(sorted(self.psi_leg.items()))
        edges = tuple(sorted(self.psi_edge.items()))
        self._hash = hash((kappa, legs, edges))
        return self._hash

    def relabel_vertices(self, perm):
        r"""
        Return the same exponent but with relabeled vertices.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: e = Exponent(kappa={0: (1,)},
            ....:              psi_leg={(2, 1): VectorPartition('(3)^2(1)')},
            ....:              psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)')})
            sage: e.relabel_vertices([3, 5, 1, 4, 0, 2])
            Exponent(kappa={3: (1,)},
                     psi_leg={(1, 1): VectorPartition('(3)^2(1)')},
                     psi_edge={(3, 5): VectorPartition('(2,0)(1,1)^2(0,1)')})

         sage: e = Exponent(psi_edge={(1, 2): VectorPartition('(1,0)')})
         sage: e.relabel_vertices([2, 1, 0])
         Exponent(psi_edge={(0, 1): VectorPartition('(0,1)')})
        """
        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        ans = Exponent.__new__(Exponent)
        ans.kappa = {perm[i]: v for i, v in self.kappa.items()}
        ans.psi_leg = {(perm[i], l): v for (i, l), v in self.psi_leg.items()}
        ans.psi_edge = {}
        for (i, j), vp in self.psi_edge.items():
            ii = perm[i]
            jj = perm[j]
            if ii > jj:
                ii, jj = jj, ii
                new_data = [(x[0], x[2], x[1], x[3]) for x in vp._data]
                new_data.sort(reverse=True)
                new_data = tuple(new_data)
                vp = VectorPartition._new(new_data)
            ans.psi_edge[(ii, jj)] = vp

        return ans

    def relabel_markings(self, dic):
        ans = Exponent.__new__(Exponent)
        ans.kappa = self.kappa
        ans.psi_edge = self.psi_edge
        ans.psi_leg = {(i, dic.get(l, l)): v for (i, l), v in self.psi_leg.items()}

        return ans

    def expand_monomial_num_terms(self, decorated_graph, check=True):
        mult = ZZ.one()
        for (u, v), vp in self.psi_edge.items():
            edge_mult = decorated_graph.edge_multiplicity(u, v, check=check)
            mult *= vp.expand_wreath_monomial_num_terms(edge_mult) if u == v else vp.expand_monomial_num_terms(edge_mult)
        return mult

    def _to_kappa_psi_monomial(self, stgraph):
        r"""
        Return the ``(kappa, psi)`` corresponding to this exponent.

        This is used to reconstruct the
        :class:`~admcycles.admcycles.KappaPsiPolynomial`.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, VectorPartition
            sage: from admcycles.stable_graph import StableGraph

            sage: stg = StableGraph([0], [[1, 2, 3, 4, 5, 6]], [(1, 2), (3, 4), (5, 6)])
            sage: exp = Exponent(kappa={0: (1,)})
            sage: exp._to_kappa_psi_monomial(stg)
            ([[1]], {})

            sage: exp = Exponent(psi_edge={(0, 0): VectorPartition('(1,0)^3')})
            sage: exp._to_kappa_psi_monomial(stg)
            ([[]], {1: 1, 3: 1, 5: 1})

            sage: exp = Exponent(psi_edge={(0, 0): VectorPartition('(2,0)(1,1)(1,0)')})
            sage: exp._to_kappa_psi_monomial(stg)
            ([[]], {1: 2, 3: 1, 4: 1, 5: 1})

            sage: exp = Exponent(psi_edge={(0, 0): VectorPartition('(2,0)(1,1)')})
            sage: exp._to_kappa_psi_monomial(stg)
            ([[]], {1: 2, 3: 1, 4: 1})
        """
        from .decorated_graph import DecoratedGraph
        dg, edge_to_legs = DecoratedGraph._from_stable_graph(stgraph)

        kappa = []
        for v in range(len(stgraph._genera)):
            if v in self.kappa:
                kappav = list(self.kappa[v])
                while not kappav[-1]:
                    kappav.pop()
            else:
                kappav = []
            kappa.append(kappav)

        psi = {}
        for (v, l), e in self.psi_leg.items():
            if l in psi:
                raise ValueError('marking with multiplicity')
            if sum(x[-1] for x in e._data) != 1:
                raise ValueError('marking with multiplicity')
            psi[l] = e._data[0][1]
        for (u, v), e in self.psi_edge.items():
            for (l0, l1), (e0, e1) in zip(edge_to_legs[u, v], e.flat()):
                if e0:
                    psi[l0] = e0
                if e1:
                    psi[l1] = e1

        return (kappa, psi)

    def _kappa_pullback(self, mor, socles, base_ring):
        # TODO: make faster the computation of the kappa part
        # TODO: use socles to cap the degree efficiently
        one = base_ring.one()
        kappa_lift = DecoratedGraphPolynomial({Exponent(): one}, False)
        for v, t in self.kappa.items():
            for i, j in enumerate(t):
                if j:
                    poly = DecoratedGraphPolynomial({Exponent(kappa={u: tuple_basis(i, i)}): one for u in mor.vertex_preimage(v)}, False)
                    for _ in range(j):
                        kappa_lift = kappa_lift.multiply(poly, mor.domain(), moduli, base_ring)
                        if not kappa_lift:
                            return kappa_lift
        return kappa_lift

    def _psi_leg_pullback(self, mor, socles, base_ring):
        # TODO: when there is no marking multiplicity this could probably be done faster
        # TODO: use socles to cap the degree efficiently
        stg = mor._domain
        one = base_ring.one()
        psi_leg_lift = DecoratedGraphPolynomial({Exponent(): one}, False)
        for (v, i), vp in self.psi_leg.items():
            preimage = [((u, i), stg.marking_multiplicity(i, u, check=False), m) for u, m in mor.marking_preimage(v, i, check=False)]
            term = DecoratedGraphPolynomial({}, True)
            for vps in vp.ordered_splittings(len(preimage), max_sizes=[mm for ui, m, mm in preimage]):
                exp = Exponent(psi_leg={ui: vp2 for (ui, m, mm), vp2 in zip(preimage, vps) if vp2})
                coeff = prod(ZZ(mm).binomial(len(vp2)) / ZZ(m).binomial(len(vp2)) for (ui, m, mm), vp2 in zip(preimage, vps))
                term.iadd_exponent_coefficient(exp, coeff)
            psi_leg_lift = psi_leg_lift.multiply(term, stg, moduli, base_ring)
            if not psi_leg_lift:
                return psi_leg_lift
        return psi_leg_lift

    def _psi_edge_pullback(self, mor, socles, base_ring):
        # TODO: use socles to cap the degree efficiently
        stg = mor._domain
        one = base_ring.one()
        psi_edge_lift = DecoratedGraphPolynomial({Exponent(): one}, False)
        for (v1, v2), vp in self.psi_edge.items():
            preimage = [(u1u2, stg.edge_multiplicity(*u1u2, check=False), m) for u1u2, m in mor.edge_preimage(v1, v2).items()]
            assert sum(mm for u1u2, m, mm in preimage) == mor.codomain().edge_multiplicity(v1, v2, check=False)
            term = DecoratedGraphPolynomial({}, True)
            for vps in vp.ordered_splittings(len(preimage), max_sizes=[mm for uv, m, mm in preimage]):
                coeff = prod(ZZ(mm).binomial(len(vp2)) / ZZ(m).binomial(len(vp2)) for (u1u2, m, mm), vp2 in zip(preimage, vps))
                if v1 == v2 and any(u1u2[0] != u1u2[1] for (u1u2, m, mm) in preimage):
                    # unfold vector partition on loop that became edge
                    unfoldings = [[vp2] if u1u2[0] == u1u2[1] else list(vp2.wreath_orbit()) for (u1u2, m, mm), vp2 in zip(preimage, vps)]
                    for vps2 in itertools.product(*unfoldings):
                        exp_psi = Exponent(psi_edge={u1u2: vp2 for (u1u2, m, mm), vp2 in zip(preimage, vps2) if vp2})
                        term.iadd_exponent_coefficient(exp_psi, coeff)

                else:
                    # edge lifting to edges
                    exp_psi = Exponent(psi_edge={u1u2: vp2 if mor._vertex_images[u1u2[0]] == v1 else vp2.permute((1, 0))
                                                       for (u1u2, m, mm), vp2 in zip(preimage, vps) if vp2})
                    term.iadd_exponent_coefficient(exp_psi, coeff)

            psi_edge_lift = psi_edge_lift.multiply(term, stg, moduli, base_ring)
            if not psi_edge_lift:
                return psi_edge_lift

        return psi_edge_lift

    def pullback(self, mor, moduli=MODULI_ST, base_ring=ZZ, check=True):
        r"""
        Pullback this exponent along the given morphism ``mor``.

        The result is a :class:`DecoratedGraphPolynomial`.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
            sage: from admcycles.decorated_graph_polynomial import kappa_exponent, psi_leg_exponent, psi_edge_exponent

        Some pure kappa pullbacks::

            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: kappa_exponent(0, 1).pullback(m)
            (kappa_1)_0 + (kappa_1)_1

        Some pure psi-leg pullbacks::

            sage: g = DecoratedGraph([1, 1], [[1, 2], [3]], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_leg_exponent(0, 1).pullback(m)
            psi_leg(0,1)[(1)]
            sage: psi_leg_exponent(0, 2).pullback(m)
            psi_leg(0,2)[(1)]
            sage: psi_leg_exponent(0, 3).pullback(m)
            psi_leg(1,3)[(1)]

            sage: g = DecoratedGraph([1, 1], [[1, 1], [1]], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_leg_exponent(0, 1, [2]).pullback(m)
            psi_leg(1,1)[(2)] + psi_leg(0,1)[(2)]
            sage: psi_leg_exponent(0, 1, [3]).pullback(m)
            psi_leg(0,1)[(3)]
            sage: psi_leg_exponent(0, 1, [4]).pullback(m)
            0

        Some pure psi-edge pullbacks::

            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 0), (0, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_edge_exponent(0, 0).pullback(m)
            psi_edge(0,0)[(1,0)]
 
            sage: g = DecoratedGraph([0, 1, 1], [[], [], []], [(0, 0, 2), (0, 1, 2), (0, 2, 1), (1, 2, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_edge_exponent(0, 0).pullback(m)
            psi_edge(0,0)[(1,0)] + 1/2*psi_edge(0,1)[(1,0)] + 1/2*psi_edge(0,1)[(0,1)]
            sage: psi_edge_exponent(0, 0, (1, 1)).pullback(m)
            psi_edge(0,0)[(1,1)] + 1/2*psi_edge(0,1)[(1,1)]

        More examples::

            sage: g1 = DecoratedGraph([0, 0, 0], [[7, 2], [5, 4, 3], [6, 1]], [(0, 1, 1), (0, 2, 1)])
            sage: g2 = DecoratedGraph([0, 0], [[5, 4, 3], [7, 6, 2, 1]], [(0, 1, 1)])
            sage: m = DecoratedGraphMorphism(g1, g2, (1, 0, 1), {(0, 1): {(0, 1): 1}})
            sage: psi_edge_exponent(1, 0).pullback(m)
            psi_edge(0,1)[(1,0)]

            sage: g1 = DecoratedGraph([0, 0], [[5, 4, 3], [6, 2, 1]], [(0, 1, 1)])
            sage: g2 = DecoratedGraph([0], [[6, 5, 4, 3, 2, 1]], [])
            sage: m = DecoratedGraphMorphism(g1, g2, (0, 0), edge_preimages={})
            sage: kappa_exponent(0, [2]).pullback(m)
            2*(kappa_1)_0*(kappa_1)_1

        Another genus 1 with four marked points::

            sage: g = DecoratedGraph([0, 0], [[1], [2, 3, 4]], [(0, 1, 2)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_edge_exponent(0, 0).pullback(m)
            1/2*psi_edge(0,1)[(0,1)]

            sage: g = DecoratedGraph([0, 0], [[1, 2], [3, 4]], [(0, 1, 2)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_edge_exponent(0, 0).pullback(m)
            1/2*psi_edge(0,1)[(0,1)] + 1/2*psi_edge(0,1)[(1,0)]
        """
        # NOTE: pullback is a morphism algebra so that we only need to do it
        # for a single kappa or a single psi_leg or a single psi_edge
        # * psi-classes are transferred
        # * kappa-classes are duplicated for each vertex in the preimage of a
        #   vertex in mor.codomain()
        # The DecoratedGraph object does not make distinction between edges
        # with identical endpoints. A morphism models all possible such choices
        # and the pullback is a sum over all these choices.

        stg = mor._domain
        nv = stg.num_verts()
        if self.degree() > socle_degree(stg.genus(), stg.num_markings(), moduli):
            return DecoratedGraphPolynomial({}, False)

        socles = [socle_degree(stg._genera[v], stg.degree(v, check=False), moduli) for v in stg.vertices()]

        # NOTE: below we can be smarter than iterationg through the product
        # sometimes already a pair (kappa_deg, psi_leg_deg) is already above
        # the socle (so that no psi_edge_deg could go with it)
        kappa_lift_by_degrees = self._kappa_pullback(mor, socles, base_ring).by_degrees(nv)
        psi_leg_lift_by_degrees = self._psi_leg_pullback(mor, socles, base_ring).by_degrees(nv)
        psi_edge_lift_by_degrees = self._psi_edge_pullback(mor, socles, base_ring).by_degrees(nv)
        data = {}
        for (kappa_deg, psi_leg_deg, psi_edge_deg) in itertools.product(kappa_lift_by_degrees, psi_leg_lift_by_degrees, psi_edge_lift_by_degrees):
            vanishes = False
            for v in stg.vertices():
                if kappa_deg[v] + psi_leg_deg[v] + psi_edge_deg[v] > socles[v]:
                    vanishes = True
                    break
            if not vanishes:
                for (kappa_deg, kappa_coeff), (psi_leg_deg, psi_leg_coeff), (psi_edge_deg, psi_edge_coeff) in itertools.product(kappa_lift_by_degrees[kappa_deg], psi_leg_lift_by_degrees[psi_leg_deg], psi_edge_lift_by_degrees[psi_edge_deg]):
                    data[Exponent(kappa=kappa_deg.kappa, psi_leg=psi_leg_deg.psi_leg, psi_edge=psi_edge_deg.psi_edge)] = kappa_coeff * psi_leg_coeff * psi_edge_coeff

        return DecoratedGraphPolynomial(data, False)

    def change_of_basis(self, basis1, basis2, mutable=False):
        r"""
        Return a polynomial with rational coefficients expressing a base change
        for symmetric polynomials used for the psi terms.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial, Exponent, VectorPartition
            sage: e = Exponent(kappa={0: (0, 0, 1)}, psi_edge={(0, 0): VectorPartition('(1,1)(1,0)')})
        """
        ans = {}
        psi_leg_keys = list(self.psi_leg)
        psi_leg = [self.psi_leg[key].change_of_basis(basis1, basis2) for key in psi_leg_keys]
        psi_leg = list(itertools.product(*[dic.items() for dic in psi_leg]))
        psi_edge_keys = list(self.psi_edge)
        psi_edge = [self.psi_edge[key].change_of_basis(basis1, basis2) for key in psi_edge_keys]
        psi_edge = list(itertools.product(*[dic.items() for dic in psi_edge]))

        assert all(len(x) == len(psi_leg_keys) for x in psi_leg), (psi_leg, psi_leg_keys)
        assert all(len(x) == len(psi_edge_keys) for x in psi_edge), (psi_edge, psi_edge_keys)

        ans = {}
        for (leg_data, edge_data) in itertools.product(psi_leg, psi_edge):
            leg_coeff = prod(coeff for _, coeff in leg_data)
            edge_coeff = prod(coeff for _, coeff in edge_data)
            e = Exponent(kappa=self.kappa,
                         psi_leg={key: vp for key, (vp, _) in zip(psi_leg_keys, leg_data)},
                         psi_edge={key: vp for key, (vp, _) in zip(psi_edge_keys, edge_data)})
            assert e not in ans
            ans[e] = leg_coeff * edge_coeff
        return DecoratedGraphPolynomial(ans, mutable)


def kappa_exponent(v, a):
    r"""
    Return the kappa exponent of degree ``a`` at the vertex ``v``

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import kappa_exponent
        sage: kappa_exponent(0, 1)
        Exponent(kappa={0: (1,)})
        sage: kappa_exponent(0, [2, 0, 1])
        Exponent(kappa={0: (2, 0, 1)})
    """
    if not isinstance(v, numbers.Integral) or v < 0:
        raise ValueError('kappa_exponent: invalid vertex')
    if isinstance(a, numbers.Integral):
        if a <= 0:
            raise ValueError('kappa_exponent: invalid degree')
        a = int(a)
        t = tuple_basis(a - 1, a - 1)
    elif isinstance(a, (tuple, list)):
        if not all(isinstance(i, numbers.Integral) and i >= 0 for i in a):
            raise ValueError('kappa_exponent: invalid degrees')
        a = list(a)
        while a and not a[-1]:
            a.pop()
        if not a:
            raise ValueError('kappa_exponent: invalid degrees')
        t = tuple(a)
    else:
        raise TypeError
    v = int(v)
    return Exponent(kappa={v: t})


def make_vector_partition(data, degree):
    if data is None:
        return VectorPartition._new(((1,) + tuple_basis(degree, 0) + (1,),))
    if isinstance(data, VectorPartition):
        pass
    elif isinstance(data, (tuple, list)):
        if all(isinstance(x, numbers.Integral) for x in data):
            vp = VectorPartition([data])
        else:
            vp = VectorPartition(data)
    else:
        raise TypeError('invalid data to build a vector partition')
    if not vp or vp.degree() != degree:
        raise ValueError('invalid data to build a vector partition of degree %d' % degree)
    return vp


def psi_leg_exponent(v, i, vp=None):
    r"""
    Return the psi exponent for the leg labelled ``i`` at vertex ``v``.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import psi_leg_exponent
        sage: psi_leg_exponent(2, 1)
        Exponent(psi_leg={(2, 1): VectorPartition('(1)')})
        sage: psi_leg_exponent(2, 1, [2])
        Exponent(psi_leg={(2, 1): VectorPartition('(2)')})
        sage: psi_leg_exponent(2, 1, [[3], [2]])
        Exponent(psi_leg={(2, 1): VectorPartition('(3)(2)')})
    """
    if not isinstance(v, numbers.Integral) or v < 0:
        raise ValueError('psi_leg_exponent: invalid vertex')
    v = int(v)

    if not isinstance(i, numbers.Integral) or i < 0:
        raise ValueError('psi_leg_exponent: invalid marking')
    i = int(i)

    return Exponent(psi_leg={(v, i): make_vector_partition(vp, 1)})

def psi_edge_exponent(u, v, vp=None):
    r"""
    Return the psi class on the half edge adjacent to ``u`` between ``u`` and ``v``

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import psi_edge_exponent
        sage: psi_edge_exponent(0, 1)
        Exponent(psi_edge={(0, 1): VectorPartition('(1,0)')})
        sage: psi_edge_exponent(1, 0)
        Exponent(psi_edge={(0, 1): VectorPartition('(0,1)')})
        sage: psi_edge_exponent(2, 1, (3, 2))
        Exponent(psi_edge={(1, 2): VectorPartition('(2,3)')})
        sage: psi_edge_exponent(1, 0, [(2,3),(2,3),(1,1)])
        Exponent(psi_edge={(0, 1): VectorPartition('(3,2)^2(1,1)')})

        sage: psi_edge_exponent(3, 3)
        Exponent(psi_edge={(3, 3): VectorPartition('(1,0)')})
        sage: psi_edge_exponent(2, 2, (2, 1))
        Exponent(psi_edge={(2, 2): VectorPartition('(2,1)')})
        sage: psi_edge_exponent(1, 1, [(2,0),(2,0),(1,1),(0,1)])
        Exponent(psi_edge={(1, 1): VectorPartition('(2,0)^2(1,1)(1,0)')})

    TESTS::

        sage: psi_edge_exponent(0, -1)
        Traceback (most recent call last):
        ...
        ValueError: psi_edge_exponent: invalid vertices
        sage: psi_edge_exponent(1, 0, (0, 0))
        Traceback (most recent call last):
        ...
        ValueError: invalid positivity or non-negativity
        sage: psi_edge_exponent(0, 1, (1, 0, 0))
        Traceback (most recent call last):
        ...
        ValueError: invalid data to build a vector partition of degree 2
        sage: psi_edge_exponent(0, 1, 'hello')
        Traceback (most recent call last):
        ...
        TypeError: invalid data to build a vector partition
    """
    if not isinstance(u, numbers.Integral) or not isinstance(v, numbers.Integral) or u < 0 or v < 0:
        raise ValueError('psi_edge_exponent: invalid vertices')
    u = int(u)
    v = int(v)

    vp = make_vector_partition(vp, 2)
    if u > v:
        u, v = v, u
        vp = vp.permute((1, 0))
    elif u == v and not vp.is_partition_partition():
        vp = vp.to_partition_partition()

    return Exponent(psi_edge={(u, v): vp})



class DecoratedGraphPolynomial(SageObject):
    r"""
    Polynomial for decorated graphs.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial, Exponent, VectorPartition
        sage: exp1 = Exponent(kappa={0: (0, 0, 1)})
        sage: exp2 = Exponent(psi_edge={(0, 0): VectorPartition('(1,1)(1,0)')})
        sage: data = {exp1: 1/3, exp2: -3/5}
        sage: DecoratedGraphPolynomial(data)
        1/3*(kappa_3)_0 - 3/5*psi_edge(0,0)[(1,1)(1,0)]
    """
    __slots__ = ['_data', '_mutable', '_hash']

    def __init__(self, data, mutable=False):
        self._data = data
        self._mutable = mutable

    def _check(self, decorated_graph=None, moduli=MODULI_ST, base_ring=None):
        r"""
        Test coherence with the given ``decorated_graph`` and ``base_ring``.
        """
        for exp, coeff in self._data.items():
            if type(exp) != Exponent:
                raise TypeError('invalid key {} of type {}'.format(exp, type(exp)))

            if base_ring is not None and parent(coeff) is not base_ring:
                raise ValueError('the coefficient of {} equal to {} does not belong to the base ring'.format(exp, coeff))

            exp._check(decorated_graph)
            if exp.vanishes(decorated_graph, moduli):
                raise ValueError('vanishing exponent {} on graph {} with moduli {}'.format(exp, decorated_graph, _moduli_to_str[moduli]))

            if base_ring is not None and parent(coeff) is not base_ring:
                raise ValueError('invalid parent for coefficients')

    def exponents(self):
        return self._data.keys()

    def coefficients(self):
        return self._data.values()

    def min_degree(self):
        if not self:
            return -1
        return min(exp.degree() for exp in self._data)

    def max_degree(self):
        if not self:
            return -1
        return max(exp.degree() for exp in self._data)

    def by_degrees(self, nv=None):
        r"""
        Return a dictionary whose keys are degree tuples and keys are lists of
        pairs ``(exponent, coefficient)``.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import kappa_monomial, psi_leg_monomial, psi_edge_monomial
            sage: p = (kappa_monomial(0, [2, 0, 2]) + kappa_monomial(1, [0, 2])) * (psi_edge_monomial(0, 1, [1, 2]) + psi_leg_monomial(1, 0) + psi_leg_monomial(1, 1))
            sage: by_deg = p.by_degrees()
        """
        if not self:
            return {}

        if nv is None:
            nv = max(exp.num_verts() for exp in self.exponents()) + 1

        ans = {}
        for exp, coeff in self._data.items():
            deg = tuple(exp.degrees(nv))
            if deg in ans:
                ans[deg].append((exp, coeff))
            else:
                ans[deg] = [(exp, coeff)]
        return ans

    @staticmethod
    def from_decstratum(ds, basis='p'):
        r"""
        EXAMPLES::

            sage: from admcycles.admcycles import decstratum
            sage: from admcycles.stable_graph import StableGraph
            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial, Exponent, VectorPartition
            sage: g = StableGraph([2, 2], [[1, 2, 3, 4, 5, 6, 8], [7, 9]],
            ....:                 [(2, 3), (4, 5), (6, 7), (8, 9)])

            sage: ds = decstratum(g, psi={1: 1})
            sage: DecoratedGraphPolynomial.from_decstratum(ds, 'm')
            psi_leg(0,1)[(1)]

        In the following example we get a factor `1/4` and `1/2` because the
        psi loop monomials `(2,1)` and `(1, 1)` expand respectively as `psi_1^2
        psi_2 + psi_1  psi_2^2 + psi_3^2 psi_4 + psi_3 psi_4^2` and `psi_1
        psi_2 + psi_3 psi_4`::

            sage: ds1 = decstratum(g, psi={2: 1, 3: 2})
            sage: ds2 = decstratum(g, psi={2: 2, 3: 1})
            sage: exp = Exponent(psi_edge={(0, 0): VectorPartition('(2,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1, 'm') == DecoratedGraphPolynomial.from_decstratum(ds2, 'm') == DecoratedGraphPolynomial({exp: 1/4})
            True

            sage: ds1 = decstratum(g, psi={2: 1, 3: 1})
            sage: exp = Exponent(psi_edge={(0, 0): VectorPartition('(1,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1, 'm') == DecoratedGraphPolynomial({exp: 1/2})
            True

        In the following example we get a factor `1/2` and `1` because the psi
        edge monomials `(2,1)(1,1)` and `(1,1)^2` expands respectively as
        `psi_6 psi_7 psi_8^2 psi_9 + psi_6 psi_7 psi_8 psi_9` and `psi_6
        psi_7 psi_8 psi_9`::

            sage: ds1 = decstratum(g, psi={6: 1, 7: 1, 8: 2, 9: 1})
            sage: ds2 = decstratum(g, psi={6: 2, 7: 1, 8: 1, 9: 1})
            sage: exp = Exponent(psi_edge={(0, 1): VectorPartition('(2,1)(1,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1, 'm') == DecoratedGraphPolynomial.from_decstratum(ds2, 'm') == DecoratedGraphPolynomial({exp: 1/2})
            True

            sage: ds1 = decstratum(g, psi={6: 1, 7: 1, 8: 1, 9: 1})
            sage: exp = Exponent(psi_edge={(0, 1): VectorPartition('(1,1)^2')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1, 'm') == DecoratedGraphPolynomial({exp: 1}, 'm')
            True
        """
        from .decorated_graph import DecoratedGraph
        dg, edge_to_legs = DecoratedGraph._from_stable_graph(ds.gamma)
        data = {}
        for monom, coeff in zip(ds.poly.monom, ds.poly.coeff):
            exp = Exponent._from_kappa_psi_monomial(ds.gamma, monom)
            data[exp] = coeff / exp.expand_monomial_num_terms(dg)

        poly = DecoratedGraphPolynomial(data)
        basis1 = BASIS_MONOMIAL
        basis2 = get_basis(basis)
        if basis1 != basis2:
            poly = poly.change_of_basis(basis1, basis2)
        return poly

    def __eq__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return self._data == other._data

    def __ne__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return self._data != other._data

    def _new(self, data, mutable=None):
        ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)
        ans._data = data
        ans._mutable = mutable if mutable is not None else self._mutable
        return ans

    def relabel_vertices(self, perm, inplace=False, mutable=None):
        r"""
        Return the polynomial with relabelled vertices.
        """
        if not isinstance(perm, (tuple, list, dict)):
            # assume we have an automorphism, ie a PermutationGroupElement
            perm = perm.domain()

        if inplace:
            if not self._mutable:
                raise ValueError('cannot relabel immutable polynomial; use a mutable copy instead')
            ans = self
        else:
            if mutable is None:
                mutable = self._mutable
            ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)

        ans._data = {exp.relabel_vertices(perm): coeff for exp, coeff in self._data.items()}
        return ans

    def relabel_legs(self, dic, inplace=False, mutable=None):
        r"""
        Return the polynomial with relabelled legs.
        """
        if inplace:
            if not self._mutable:
                raise ValueError('cannot relabel immutable polynoial; use a mutable copy instead')
            ans = self
        else:
            if mutable is None:
                mutable = self._mutable
            ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)

        ans._data = {exp.relabel_legs(dic): coeff for exp, coeff in self._data.items()}
        return ans

    def _to_decstratum(self, stgraph):
        r"""
        Return the :class:`decstratum` associated to this polynomial on the
        stable graph ``stgraph``.

        .. SEEALSO::

            :meth:`from_decstratum`

        EXAMPLES::

            sage: from admcycles.admcycles import decstratum
            sage: from admcycles.stable_graph import StableGraph
            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial

        Note that sometimes an isomorphic version is returned::

            sage: g = StableGraph([2, 2], [[1, 2, 3, 4 ,6], [5, 7]], [(2, 3), (4, 6), (5, 7)])
            sage: ds = decstratum(g, [[0,1], []], {1: 1, 2: 2, 4: 1, 5: 1, 6: 1})
            sage: p = DecoratedGraphPolynomial.from_decstratum(ds, 'm')
            sage: p._to_decstratum(g)
            Graph :      [2, 2] [[1, 2, 3, 4, 6], [5, 7]] [(2, 3), (4, 6), (5, 7)]
            Polynomial : (kappa_2)_0*psi_1*psi_2^2*psi_4*psi_6*psi_5
        """
        from .admcycles import decstratum, KappaPsiPolynomial
        from .decorated_graph import DecoratedGraph

        monomials = []
        coefficients = []
        dg, _ = DecoratedGraph._from_stable_graph(stgraph)
        for mp, coeff in self._data.items():
            monomials.append(mp._to_kappa_psi_monomial(stgraph))
            coefficients.append(coeff * mp.expand_monomial_num_terms(dg))

        poly = KappaPsiPolynomial(monomials, coefficients)
        return decstratum(stgraph, poly=poly)

    def str(self, unicode=False):
        result = ''
        for i, (m, c) in enumerate(self._data.items()):
            cs = repr(c)
            ms = m.str(unicode)
            has_add_or_sub = '+' in cs[1:] or '-' in cs[1:]
            if i:
                if cs[0] == '-':
                    if not has_add_or_sub:
                        result += ' - '
                        cs = repr(-c)
                    elif not ms:
                        result += ' - '
                        cs = cs[1:]
                    else:
                        result += ' + '
                else:
                    result += ' + '

            if not ms:
                result += cs
            elif has_add_or_sub:
                result += '(' + cs + ')*' + ms
            elif cs == '1':
                result += ms
            elif cs == '-1':
                result += '-' + ms
            else:
                result += cs + '*' + ms

        return result if result else '0'

    def _repr_(self):
        return self.str(unicode=False)

    def set_immutable(self):
        self._mutable = False

    def is_mutable(self):
        return self._mutable

    def __len__(self):
        return len(self._data)

    def __hash__(self):
        try:
            return self._hash
        except AttributeError:
            pass
        if self._mutable:
            raise ValueError('mutable polynomial; use a copy instead')
        self._hash = hash(tuple(sorted(self._data.items())))
        return self._hash

    def copy(self, mutable=None):
        r"""
        Return a copy of this polynomial.
        """
        if mutable is None:
            mutable = self._mutable
        if not mutable and not self._mutable:
            # do not copy immutable polynomial
            return self
        ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)
        ans._data = self._data.copy()
        ans._mutable = True
        if not mutable:
            ans.set_immutable()
        return ans

    def __neg__(self):
        ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)
        ans._data = {exp: -coeff for exp, coeff in self._data}
        ans._mutable = self._mutable
        return ans

    def iadd_exponent_coefficient(self, exp, coeff):
        if not self._mutable:
            raise ValueError('immutable polynomial; change for a copy instead')
        if exp in self._data:
            self._data[exp] += coeff
        else:
            self._data[exp] = coeff

    def __iadd__(self, other):
        if type(self) is not type(other):
            raise TypeError
        if not self._mutable:
            raise ValueError('immutable polynomial; change for a copy instead')
        dict_add_inplace(self._data, other._data)
        return self

    def __add__(self, other):
        r"""
        Return the addition of the polynomials ``self`` and ``other``.
        """
        if type(self) is not type(other):
            raise TypeError
        if len(self._data) < len(other._data):
            self, other = other, self
        ans = self.copy(mutable=True)
        dict_add_inplace(ans._data, other._data)
        if not (self._mutable or other._mutable):
            ans.set_immutable()
        return ans

    def __sub__(self, other):
        r"""
        Return the subtraction of the polynomials ``self`` and ``other``.
        """
        if type(self) is not type(other):
            raise TypeError
        ans = self.copy(mutable=True)
        dict_add_inplace(ans._data, other._data, -1)
        if not (self._mutable or other._mutable):
            ans.set_immutable()
        return ans

    def mul_add(self, other, coeff, inplace=False):
        r"""
        Sets self to be self + coeff * other
        """
        if inplace and not self._mutable:
            raise ValueError('mul_add: immutable polynomial; use a copy instead')
        if not inplace:
            self = self.copy()
        dict_add_inplace(self._data, other._data, coeff)
        return self

    def multiply_exponent(self, other, decorated_graph=None, moduli=MODULI_ST, base_ring=ZZ, check_vanishing=True, check=True):
        data = {}
        for exp1, coeff1 in self._data.items():
            if check_vanishing and decorated_graph is not None and exp1.sum_vanishes(other, decorated_graph=decorated_graph, moduli=moduli):
                continue

            for exp, coeff in exp1.add_monomial(other, decorated_graph, base_ring, check).items():
                if exp in data:
                    data[exp] += coeff * coeff1
                    if not data[exp]:
                        del data[exp]
                else:
                    data[exp] = coeff * coeff1

        return self._new(data, self._mutable or other._mutable)

    def multiply(self, other, decorated_graph=None, moduli=MODULI_ST, base_ring=ZZ, check_vanishing=True, check=True):
        r"""
        Return the multiplication of the polynomials ``self`` and ``other``.

        The optional input ``decorated_graph`` and ``moduli`` are used for
        capping terms beyond the socle degree.

        INPUT:

        - ``other`` - a :class:`DecoratedGraphPolynomial`

        - ``decorated_graph`` - an optional :class:`DecoratedGraph`

        - ``moduli`` - an optional moduli

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import VectorPartition, Exponent, DecoratedGraphPolynomial
            sage: e1 = Exponent(kappa={0: (1,)}, psi_leg={(2, 1): VectorPartition('(2)(1)')})
            sage: e2 = Exponent(kappa={0: (0, 1)})
            sage: p1 = DecoratedGraphPolynomial({e1: 1/3, e2: -3/5})
            sage: p2 = DecoratedGraphPolynomial({e1: 1, e2: 1})
            sage: _ = p1.multiply(p2)
        """
        data = {}
        for exp1, coeff1 in self._data.items():
            for exp2, coeff2 in other._data.items():
                if check_vanishing and decorated_graph is not None and exp1.sum_vanishes(exp2, decorated_graph=decorated_graph, moduli=moduli):
                    continue

                for exp, coeff in exp1.add_monomial(exp2, decorated_graph, base_ring, check).items():
                    if exp in data:
                        data[exp] += coeff * coeff1 * coeff2
                        if not data[exp]:
                            del data[exp]
                    else:
                        data[exp] = coeff * coeff1 * coeff2

        return self._new(data, self._mutable or other._mutable)

    # TODO: add checks that the reduced multiplication coincide with multiply then reduce
    def reduce(self, decorated_graph, moduli=MODULI_ST, inplace=False):
        r"""
        Return the polynomial obtained after removing the vanishing exponents.

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.decorated_graph_polynomial import VectorPartition, Exponent, DecoratedGraphPolynomial
            sage: e = Exponent(psi_leg={(2, 1): VectorPartition('(2)(1)')})
            sage: p = DecoratedGraphPolynomial({e: 1/3})
            sage: g = DecoratedGraph([1, 1, 1], [[], [], [1]], [(0, 1, 2), (0, 2, 2)])
            sage: p.reduce(g)
            0
        """
        if inplace and not self._mutable:
            raise ValueError('imuutable polynomial; use a copy instead')
        if inplace:
            ans = self
            keys = list(self._data)
        else:
            ans = self._new(self._data.copy(), self._mutable)
            keys = self._data
        for exp in keys:
            if exp.vanishes(decorated_graph, moduli):
                del ans._data[exp]
        return ans

    def scalar_multiplication(self, other, inplace=False):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial
            sage: p = DecoratedGraphPolynomial({}, True)
            sage: p.scalar_multiplication(2, inplace=True)
            0

        """
        if inplace and not self._mutable:
            raise ValueError('immutable polynomial; use a copy instead')
        if not self:
            return self
        if not other:
            return self._new({})
        if inplace:
            for exp, coeff in self._data.items():
                coeff = other * coeff
                if coeff:
                    self._data[exp] = coeff
                else:
                    del self._data[exp]
            return self
        else:
            data = {exp: other * coeff for exp, coeff in self._data.items()}
            return self._new(data)

    def __rmul__(self, other):
        r"""
        TESTS::

            sage: from admcycles.decorated_graph_polynomial import kappa_monomial
            sage: 2 * kappa_monomial(0, 2)
            2*(kappa_2)_0
        """
        return self.scalar_multiplication(other)

    def __mul__(self, other):
        r"""
        TESTS::

            sage: from admcycles.decorated_graph_polynomial import kappa_monomial, psi_leg_monomial, psi_edge_monomial

        Products of monomials remaining monomials::

            sage: psi_leg_monomial(0, 1) * psi_edge_monomial(0, 1)
            psi_leg(0,1)[(1)]*psi_edge(0,1)[(1,0)]
            sage: kappa_monomial(0, 1) * psi_leg_monomial(0, 1) * psi_leg_monomial(1, 1) * psi_edge_monomial(0, 1)
            (kappa_1)_0*psi_leg(0,1)[(1)]*psi_leg(1,1)[(1)]*psi_edge(0,1)[(1,0)]

        Products of monomials that get expanded::

            sage: psi_leg_monomial(0, 1) * psi_leg_monomial(0, 1)
            2*psi_leg(0,1)[(1)^2] + psi_leg(0,1)[(2)]
            sage: psi_edge_monomial(0, 1) * psi_edge_monomial(1, 0)
            psi_edge(0,1)[(1,0)(0,1)] + psi_edge(0,1)[(1,1)]
            sage: psi_edge_monomial(0, 0) * psi_edge_monomial(0, 0)
            2*psi_edge(0,0)[(1,1)] + 2*psi_edge(0,0)[(1,0)^2] + psi_edge(0,0)[(2,0)]
        """
        if type(self) is not type(other):
            return self.scalar_multiplication(other)
        return self.multiply(other)

    def __pow__(self, n):
        return generic_power(self, n)

    def pullback(self, mor, moduli=MODULI_ST, base_ring=QQ, check=True, mutable=False):
        r"""
        Return the pullback of this polynomial via the morphism ``mor``.

        This polynomial is considered as sitting on ``mor.codomain()`` and the
        result is a polynomial on ``mor.domain()``.

        INPUT:

        mor: a :class:`~admcycles.decorated_graph.DecoratedGraphMorphism`
          morphism

        mutable: optional boolean (default ``False``)
          whether the resulting polynomial should be mutable

        moduli: a moduli (default ``MODULI_ST``)
          make simplification according to the moduli

        EXAMPLES::

            sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
            sage: from admcycles.decorated_graph_polynomial import one_polynomial, kappa_monomial, psi_leg_monomial, psi_edge_monomial

        Pulling back constants::

            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: one_polynomial().pullback(m)
            1

        A simple example of kappa pullback::


            sage: g = DecoratedGraph([1, 1], [[], []], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: p = kappa_monomial(0, 1)
            sage: (2*p).pullback(m)
            2*(kappa_1)_0 + 2*(kappa_1)_1

        Simple examples of psi-leg pullbacks::

            sage: from admcycles.decorated_graph_polynomial import psi_leg_monomial

            sage: g = DecoratedGraph([1, 1], [[1, 2], [3]], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_leg_monomial(0, 1).pullback(m)
            psi_leg(0,1)[(1)]
            sage: psi_leg_monomial(0, 2).pullback(m)
            psi_leg(0,2)[(1)]
            sage: psi_leg_monomial(0, 3).pullback(m)
            psi_leg(1,3)[(1)]

            sage: g = DecoratedGraph([1, 1], [[1, 1], [1]], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: psi_leg_monomial(0, 1, [2]).pullback(m)
            psi_leg(1,1)[(2)] + psi_leg(0,1)[(2)]
            sage: psi_leg_monomial(0, 1, [3]).pullback(m)
            psi_leg(0,1)[(3)]
            sage: psi_leg_monomial(0, 1, [4]).pullback(m)
            0

        The pullback is a morphism of algebras::

            sage: g = DecoratedGraph([1, 1], [[1, 1, 2], [1, 2, 2]], [(0, 1, 1)])
            sage: m = g.edge_contraction_morphism([(0, 1, 1)])
            sage: p1 = psi_leg_monomial(0, 1, [2])
            sage: p2 = psi_leg_monomial(0, 1, [3])
            sage: p3 = psi_leg_monomial(0, 2, [2])
            sage: ans1 = (p1 * p2 * p3).pullback(m)
            sage: ans1
            psi_leg(0,1)[(2)]*psi_leg(1,1)[(3)]*psi_leg(0,2)[(2)] + psi_leg(0,1)[(3)]*psi_leg(1,1)[(2)]*psi_leg(1,2)[(2)]
            sage: q1 = p1.pullback(m)
            sage: q2 = p2.pullback(m)
            sage: q3 = p3.pullback(m)
            sage: ans2 = q1.multiply(q2, g).multiply(q3, g)
            sage: ans1 == ans2
            True
        """
        self._check(mor._codomain, moduli)

        res = DecoratedGraphPolynomial({}, True)
        for exp, coeff in self._data.items():
            res += coeff * exp.pullback(mor, moduli, base_ring, check)
        if not mutable:
            res.set_immutable()
        return res


def one_polynomial(coeff=None, base_ring=QQ, mutable=False):
    r"""
    Return the constant polynomial.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import one_polynomial
        sage: one_polynomial()
        1
    """
    return DecoratedGraphPolynomial({Exponent(): base_ring.one()}, mutable=mutable)


def kappa_monomial(v, a, base_ring=QQ, mutable=False):
    r"""
    Return the kappa polynomial of degree ``a`` at the vertex ``v``

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import kappa_monomial
        sage: kappa_monomial(1, 1)
        (kappa_1)_1
        sage: kappa_monomial(0, [2, 0, 1])
        (kappa_1^2*kappa_3)_0
    """
    return DecoratedGraphPolynomial({kappa_exponent(v, a): base_ring.one()}, mutable=mutable)


def psi_leg_monomial(v, i, vp=None, base_ring=QQ, mutable=False):
    r"""
    Return the psi polynomial for the leg labelled ``i`` at vertex ``v``.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import psi_leg_monomial
        sage: psi_leg_monomial(2, 1)
        psi_leg(2,1)[(1)]

    A third power of a psi on a half-edge

        sage: psi_leg_monomial(2, 1, [3])
        psi_leg(2,1)[(3)]

    which is different from the third power of the initial one::

        sage: psi_leg_monomial(2, 1) ** 3
        6*psi_leg(2,1)[(1)^3] + 3*psi_leg(2,1)[(2)(1)] + psi_leg(2,1)[(3)]
    """
    return DecoratedGraphPolynomial({psi_leg_exponent(v, i, vp): base_ring.one()}, mutable=mutable)


def psi_edge_monomial(u, v, vp=None, base_ring=QQ, mutable=False):
    r"""
    Return the psi class on the half edge adjacent to ``u`` between ``u`` and ``v``.

    INPUT:

    u, v: non-negative integers
      vertices that are the two endpoints of the edge

    vp: a list of pairs of non-negative integers

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import psi_edge_monomial
        sage: psi_edge_monomial(0, 1)
        psi_edge(0,1)[(1,0)]
        sage: psi_edge_monomial(0, 0)
        psi_edge(0,0)[(1,0)]

    More generally, one can construct any monomial by setting the two optional
    arguments ``du`` and ``dv``::

        sage: psi_edge_monomial(1, 0, (2, 1))
        psi_edge(0,1)[(1,2)]
    """
    return DecoratedGraphPolynomial({psi_edge_exponent(u, v, vp): base_ring.one()}, mutable=mutable)


########################
# Canonical generation #
########################
# The stabilizer chain for vertices can be upgraded automatically to a
# stabilizer chain for vertices + edges. There is no need to run another
# time ``stabilizer_chain``

def kappa_exponents(d):
    r"""
    TESTS::

        sage: from admcycles.decorated_graph_polynomial import kappa_exponents
        sage: list(kappa_exponents(0))
        [()]
        sage: list(kappa_exponents(1))
        [(1,)]
        sage: list(kappa_exponents(2))
        [(0, 1), (2,)]
        sage: list(kappa_exponents(3))
        [(0, 0, 1), (1, 1), (3,)]
    """
    for v in WeightedIntegerVectors(d, list(range(1, d + 1))):
        v = list(v)
        while v and not v[-1]:
            v.pop()
        yield tuple(v)


def psi_leg_exponents(d, multiplicity):
    r"""
    TESTS::

        sage: from admcycles.decorated_graph_polynomial import psi_leg_exponents
        sage: list(psi_leg_exponents(2, 1))
        [VectorPartition('(2)')]
        sage: list(psi_leg_exponents(3, 3))
        [VectorPartition('(3)'),  VectorPartition('(2)(1)'),  VectorPartition('(1)^3')]
    """
    for v in Partitions(d, max_length=multiplicity):
        yield VectorPartition.from_sage(v)


def psi_edge_exponents(d1, d2, multiplicity):
    r"""
    TESTS::

        sage: from admcycles.decorated_graph_polynomial import psi_edge_exponents

        sage: list(psi_edge_exponents(2, 2, 1))
        [VectorPartition('(2,2)')]
        sage: list(psi_edge_exponents(2, 2, 2))
        [VectorPartition('(2,2)'), VectorPartition('(2,1)(0,1)'), VectorPartition('(1,2)(1,0)'), VectorPartition('(2,0)(0,2)'), VectorPartition('(1,1)^2')]
        sage: list(psi_edge_exponents(3, 1, 4))
        [VectorPartition('(3,1)'),
         VectorPartition('(3,0)(0,1)'),
         VectorPartition('(2,1)(1,0)'),
         VectorPartition('(2,0)(1,1)'),
         VectorPartition('(2,0)(1,0)(0,1)'),
         VectorPartition('(1,1)(1,0)^2'),
         VectorPartition('(1,0)^3(0,1)')]
        sage: list(psi_edge_exponents(0, 0, 2))
        [VectorPartition('')]
    """
    if d1 == d2 == 0:
        yield VectorPartition()
        return

    for v in vector_partitions_v((d1, d2)):
        if len(v) <= multiplicity:
            yield v


def psi_loop_exponents(d, multiplicity):
    r"""
    TESTS::

        sage: from admcycles.decorated_graph_polynomial import psi_loop_exponents

        sage: list(psi_loop_exponents(2, 1))
        [VectorPartition('(1,1)'), VectorPartition('(2,0)')]
        sage: list(psi_loop_exponents(3, 1))
        [VectorPartition('(2,1)'), VectorPartition('(3,0)')]
        sage: list(psi_loop_exponents(3, 2))
        [VectorPartition('(2,1)'), VectorPartition('(1,1)(1,0)'), VectorPartition('(3,0)'), VectorPartition('(2,0)(1,0)')]
        sage: list(psi_loop_exponents(4, 2))
        [VectorPartition('(2,2)'),
         VectorPartition('(1,1)^2'),
         VectorPartition('(3,1)'),
         VectorPartition('(2,1)(1,0)'),
         VectorPartition('(2,0)(1,1)'),
         VectorPartition('(4,0)'),
         VectorPartition('(3,0)(1,0)'),
         VectorPartition('(2,0)^2')]
        sage: list(psi_loop_exponents(0, 2))
        [VectorPartition('')]
    """
    if d == 0:
        yield VectorPartition()
        return

    # TODO: use partition_partitions here
    for d1 in range((d + 1) // 2, d + 1):
        d2 = d - d1
        assert d1 >= d2
        for vp in vector_partitions_v((d1, d2)):
            if len(vp) <= multiplicity and vp.is_partition_partition():
                yield vp


def exponents(g, min_d, max_d, with_kappa=True, with_psi=True, moduli=MODULI_ST):
    r"""
    Iterate through exponents of degree ``d`` on the decorated graph ``g``.

    INPUT:

    - ``g`` a :class:`DecoratedGraph`
    - ``d`` a non-negative integer
    - ``with_kappa``: boolean (default ``True``)
    - ``with_psi``: boolean (default ``True``)
    - ``moduli`` a moduli (e.g. one of ``"smooth"``, ``"rational_tails"``,
      ``"compact_type"``, ``"tree_like"`, ``"stable"``)

    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.decorated_graph_polynomial import exponents, Exponent
        sage: from admcycles.moduli import MODULI_SM, MODULI_RT, MODULI_CT, MODULI_ST

        sage: g = DecoratedGraph([2], [()], [])
        sage: assert all(list(exponents(g, 0, 0, MODULI_SM)) == [Exponent()] for mod in [MODULI_SM, MODULI_RT, MODULI_CT, MODULI_ST])

        sage: [list(exponents(g, 1, 1, mod)) for mod in [MODULI_SM, MODULI_RT, MODULI_CT, MODULI_ST]]
        [[], [Exponent(kappa={0: (1,)})], [Exponent(kappa={0: (1,)})], [Exponent(kappa={0: (1,)})]]

        sage: g = DecoratedGraph([1], [[]], [(0, 0, 1)])
        sage: list(exponents(g, 2, 2))
        [Exponent(psi_edge={(0, 0): VectorPartition('(1,1)')}),
         Exponent(psi_edge={(0, 0): VectorPartition('(2,0)')}),
         Exponent(kappa={0: (1,)}, psi_edge={(0, 0): VectorPartition('(1,0)')}),
         Exponent(kappa={0: (0, 1)}),
         Exponent(kappa={0: (2,)})]
        sage: list(exponents(g, 3, 3))
        []

        sage: g = DecoratedGraph([0], [[4, 3, 2, 1]], [])
        sage: list(exponents(g, 1, 1, moduli=MODULI_RT))
        [Exponent(psi_leg={(0, 1): VectorPartition('(1)')}),
         Exponent(psi_leg={(0, 2): VectorPartition('(1)')}),
         Exponent(psi_leg={(0, 3): VectorPartition('(1)')}),
         Exponent(psi_leg={(0, 4): VectorPartition('(1)')}),
         Exponent(kappa={0: (1,)})]

        sage: g = DecoratedGraph([0, 0], [[4, 3, 2], [5, 1]], [(0, 1, 1)])
        sage: list(exponents(g, 1, 1))
        [Exponent(psi_edge={(0, 1): VectorPartition('(1,0)')}),
         Exponent(psi_leg={(0, 2): VectorPartition('(1)')}),
         Exponent(psi_leg={(0, 3): VectorPartition('(1)')}),
         Exponent(psi_leg={(0, 4): VectorPartition('(1)')}),
         Exponent(kappa={0: (1,)})]

        sage: g = DecoratedGraph([1, 0, 1], [[], [], []], [(0, 1, 1), (1, 2, 1), (1, 1, 1)])
        sage: list(exponents(g, 1, 1))
        [Exponent(psi_edge={(1, 2): VectorPartition('(0,1)')}),
         Exponent(kappa={2: (1,)}),
         Exponent(psi_edge={(1, 2): VectorPartition('(1,0)')}),
         Exponent(psi_edge={(0, 1): VectorPartition('(0,1)')}),
         Exponent(psi_edge={(1, 1): VectorPartition('(1,0)')}),
         Exponent(kappa={1: (1,)}),
         Exponent(psi_edge={(0, 1): VectorPartition('(1,0)')}),
         Exponent(kappa={0: (1,)})]
    """
    VERBOSE = False

    if VERBOSE:
        print("exponents(g={}, min_d={}, max_d={}, moduli={})".format(g, min_d, max_d, moduli))

    moduli = get_moduli(moduli)
    if min_d > max_d or g.moduli() > moduli or (g.num_edges() + min_d) > socle_degree(g.genus(), g.num_markings(), moduli):
        # should we raise an error instead?
        return

    if with_psi and (not any(g._markings)) and (not any(g._loops)) and g._graph.num_edges() == 0:
        with_psi = False

    if not (with_kappa or with_psi) and min_d > 0:
        return

    if max_d < 0:
        raise ValueError
    if max_d == 0:
        yield Exponent()
        return

    nv = len(g._genera)
    half_edge_positions = {}
    edges = g._graph.edges(labels=False, sort=True)
    for u in range(nv):
        for i, v in enumerate(sorted(g._graph.neighbor_iterator(u))):
            half_edge_positions[u, v] = i
    markings = [to_exp_list(m) for m in g._markings]
    num_markings = [len(markings[v][0]) for v in g.vertices()]

    degree_bounds = [socle_degree(g._genera[v], g.degree(v), moduli) for v in range(nv)]
    if VERBOSE:
        print('markings =', markings)

    # 1. split the degree among vertices
    for local_degrees in integer_lists_lex(min_d, max_d, [0] * nv, degree_bounds):
        if VERBOSE:
            print(' local_degrees =', local_degrees)

        # 2. for each vertex split into kappa, psi_leg (if any leg), psi_edge
        splittings = []
        for v in range(nv):
            ceiling = [local_degrees[v] if with_kappa else 0,  # kappa
                       local_degrees[v] if (with_psi and g._loops[v]) else 0]  # psi_loop

            # psi_leg (as many as markings classes)
            # psi_edge (as many as half edges at v)
            if with_psi:
                ceiling.extend([local_degrees[v]] * (num_markings[v] + g._graph.degree(v)))
            else:
                ceiling.extend([0] * (num_markings[v] + g._graph.degree(v)))

            splittings.append(integer_lists_lex(local_degrees[v], local_degrees[v], [0] * len(ceiling), ceiling))

        for split_local_degrees in itertools.product(*splittings):
            if VERBOSE:
                print('-' * 30)
                print('  split_local_degrees =', split_local_degrees)
                print('    kappa parts    =', [split_local_degrees[v][0] for v in g.vertices()])
                print('    psi loop parts =', [split_local_degrees[v][1:2] for v in g.vertices()])
                print('    psi leg parts =', [split_local_degrees[v][2:2 + num_markings[v]] for v in g.vertices()])
                print('    psi edge parts =', [split_local_degrees[v][2 + num_markings[v]:] for v in g.vertices()])

            # 3. iterate through the exponents for each part
            kappa_list = itertools.product(*[kappa_exponents(split_local_degrees[v][0]) for v in range(nv)])
            if any(g._loops):
                psi_loop_list = itertools.product(*[psi_loop_exponents(split_local_degrees[v][1], g._loops[v]) for v in range(nv)])
            else:
                psi_loop_list = [()]

            psi_leg_data = []
            for v in range(nv):
                data = [psi_leg_exponents(split_local_degrees[v][2 + i], m)
                        for i, (l, m) in enumerate(zip(*markings[v]))]
                psi_leg_data.append(itertools.product(*data))
            psi_leg_list = itertools.product(*psi_leg_data)

            if VERBOSE:
                print(' degree on edges: ')
                for u, v in edges:
                    print(' (u={}, v={}) -> {}'.format(u, v, (split_local_degrees[u][2 + num_markings[u] + half_edge_positions[u, v]], split_local_degrees[v][2 + num_markings[v] + half_edge_positions[v, u]])))

            psi_edge_data = [psi_edge_exponents(split_local_degrees[u][2 + num_markings[u] + half_edge_positions[u, v]],
                                                split_local_degrees[v][2 + num_markings[v] + half_edge_positions[v, u]],
                                                g._graph.edge_label(u, v))
                             for u, v in edges]
            # TODO: remove
            psi_edge_list = itertools.product(*psi_edge_data)

            # TODO: remove
            psi_loop_list = list(psi_loop_list)
            psi_leg_list = list(psi_leg_list)
            kappa_list = list(kappa_list)
            psi_edge_list = list(psi_edge_list)
            if VERBOSE:
                print('  psi_loop_list =', psi_loop_list)
                print('  psi_leg_list =', psi_leg_list)
                print('  kappa_list =', kappa_list)
                print('  psi_edge_list =', psi_edge_list)

            for kappas, psi_loops, psi_legs, psi_edges in itertools.product(kappa_list, psi_loop_list, psi_leg_list, psi_edge_list):
                e = Exponent.__new__(Exponent)
                e.kappa = {}
                e.psi_leg = {}
                e.psi_edge = {}
                for v, exp in enumerate(kappas):
                    if exp:
                        e.kappa[v] = exp
                for v, exp in enumerate(psi_loops):
                    if exp:
                        e.psi_edge[v, v] = exp
                for v, exps in enumerate(psi_legs):
                    assert num_markings[v] == len(exps), (markings[v], exps)
                    for l, exp in zip(markings[v][0], exps):
                        if exp:
                            e.psi_leg[v, l] = exp
                for (u, v), exp in zip(edges, psi_edges):
                    if exp:
                        e.psi_edge[u, v] = exp
                if VERBOSE:
                    print('  NEW EXPONENT: e =', e)
                assert [e.degree(v) for v in g.vertices()] == local_degrees, (e, local_degrees)
                assert min_d <= e.degree() <= max_d
                yield e


def exponents_mod_automorphism(g, min_d, max_d, with_kappa=True, with_psi=True, moduli=MODULI_ST):
    r"""
    EXAMPLES::

        sage: from admcycles.decorated_graph import DecoratedGraph
        sage: from admcycles.decorated_graph_polynomial import exponents_mod_automorphism

        sage: g = DecoratedGraph([1, 1], [(), ()], [(0, 1, 2)])
        sage: len(list(exponents_mod_automorphism(g, 1, 1)))
        2
        sage: len(list(exponents_mod_automorphism(g, 2, 2)))
        9

        sage: g = DecoratedGraph([1, 0, 1], [[], [], []], [(0, 1, 1), (1, 2, 1), (1, 1, 1)])
        sage: len(list(exponents_mod_automorphism(g, 1, 1)))
        5
    """
    def action(x, g):
        return x.relabel_vertices(g)
    return orbit_representatives(g.automorphism_group(),
                                 exponents(g, min_d, max_d, with_kappa, with_psi, moduli),
                                 action)


def exponent_canonical_representative(e, group, sgs=None, flag=0):
    r"""
    Return a max lex element in the orbit of ``e`` under ``group``.
    """
    raise NotImplementedError


def polynomial_canonical_representative(p, group, sgs=None, flag=0):
    r"""
    Return a max lex element in the orbit of ``p`` under ``group``.

    Note that group is acting on vertices, we do not record action on
    edges.

    With the default ``flag=0`` option, it returns the max lex element.  If
    ``flag=1`` then return whether ``v`` is max lex (output is a boolean).
    This mode is usually faster. If ``flag=2`` then return a pair ``(vmax, p)``
    such that the action of ``p`` on ``v`` gives ``vmax``.
    """
    raise NotImplementedError
