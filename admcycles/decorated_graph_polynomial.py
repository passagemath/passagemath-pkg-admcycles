r"""
DecoratedGraphPolynomials to decorate pre-stable graphs

The :class:`Exponent` and :class:`DecoratedGraphPolynomial` below are intended to replace the
:class:`~admcycles.admcycles.KappaPsiPolynomial` class. It uses the
:class:`~admcycles.decorated_graph.DecoratedGraph`.
"""

import itertools
import numbers
from collections import defaultdict

from sage.structure.sage_object import SageObject
from sage.structure.element import ModuleElement
from sage.libs.gap.libgap import libgap
from sage.combinat.integer_lists.invlex import IntegerListsLex

from sage.rings.integer_ring import ZZ
from sage.rings.polynomial.polydict import ETuple

from sage.groups.perm_gps.permgroup import PermutationGroup
from sage.groups.perm_gps.permgroup_named import SymmetricGroup

from .moduli import get_moduli, MODULI_SM, MODULI_RT, MODULI_CT, MODULI_TL, MODULI_ST
from .decorated_graph import DecoratedGraph
from .integer_list import ordered_set_partitions
from .symmetric_functions import VectorPartition, get_basis, BASIS_MONOMIAL, BASIS_POWERSUM, BASIS_ELEMENTARY, BASIS_HOMOGENEOUS, _basis_to_str





def tuple_add(t1, t2):
    t = [x + y for x, y in zip(t1, t2)]
    t.extend(t1[len(t):])
    t.extend(t2[len(t):])
    return tuple(t)


class Exponent:
    r"""
    Exponent corresponding to a monomial in a polynomial decoration of a stable
    graph.

    This exponent class holds 4 dictionary attributes: ``kappa``, ``psi_leg``,
    ``psi_edge`` and ``psi_loop``
    - ``kappa`` encodes kappa classes at vertices. Keys are vertices
      (non-negative integers), values are ``ETuple``.
    - ``psi_leg`` encodes psi classes on legs. Keys are pairs ``(v, l)``
      where ``v`` is a vertex and ``l`` a leg class. Values are
      non-empty ``VectorPartition`` of degree one (aka partition).
    - ``psi_edge`` encodes psi classes on edges. Keys are edges ``(u, v)``
      (with ``u < v``). Values are non-empty ``VectorPartition``.
    - ``psi_loop`` encodes psi classes on self-loops. Keys are vertices
      and values are strict ``VectorPartition``.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, VectorPartition
        sage: e = Exponent(kappa={0: ETuple([1])},
        ....:              psi_leg={(2, 1): VectorPartition('(3)^2(1)')},
        ....:              psi_edge={(0, 1): VectorPartition('(2,0)(1,1)^2(0,1)')},
        ....:              psi_loop={1: VectorPartition('(2,0)(1,1)')})
        sage: e
        Exponent(kappa={0: (1,)},
                 psi_leg={(2, 1): VectorPartition('(3)^2(1)^1')},
                 psi_edge={(0, 1): VectorPartition('(2,0)^1(1,1)^2(0,1)^1')},
                 psi_loop={1: VectorPartition('(2,0)^1(1,1)^1')})
    """
    __slots__ = ['kappa', 'psi_leg', 'psi_edge', 'psi_loop', '_hash']

    def __init__(self, kappa=None, psi_leg=None,
                 psi_edge=None, psi_loop=None, check=True):

        self.kappa = kappa if kappa is not None else {}

        self.psi_leg = psi_leg if psi_leg is not None else {}
        self.psi_edge = psi_edge if psi_edge is not None else {}
        self.psi_loop = psi_loop if psi_loop is not None else {}

        if check:
            self._check()

    @staticmethod
    def from_kappa_psi_monomial(stgraph, monomial):
        r"""
        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, VectorPartition
            sage: from admcycles.stable_graph import StableGraph
            sage: stgraph = StableGraph([2, 2], [[1, 2, 3, 4, 5, 6, 8], [7, 9]],
            ....:                       [(2, 3), (4, 5), (6, 7), (8, 9)])

            sage: monom = ([[0,1], []], {})
            sage: Exponent.from_kappa_psi_monomial(stgraph, monom)
            Exponent(kappa={0: (0, 1, 0, 0, 0, 0, 0, 0, 0, 0)})

            sage: monom = ([[], []], {1: 1})
            sage: Exponent.from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_leg={(0, 1): VectorPartition('(1)^1')})

            sage: monom = ([[], []], {2: 1})
            sage: Exponent.from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_loop={0: VectorPartition('(1,0)^1')})

            sage: monom = ([[], []], {6: 1, 8:1})
            sage: Exponent.from_kappa_psi_monomial(stgraph, monom)
            Exponent(psi_edge={(0, 1): VectorPartition('(1,0)^2')})

        TESTS::

            sage: from admcycles.decorated_graph_polynomial import Exponent
            sage: from admcycles.DR import all_strata
            sage: from admcycles.admcycles import Graphtodecstratum
            sage: for (g, n, r) in [(0, 5, 2), (1, 1, 1), (1, 2, 3), (2, 0, 3)]:
            ....:     for l in all_strata(g, r, tuple(range(1, n + 1))):
            ....:         ds = Graphtodecstratum(l)
            ....:         if not ds.poly.monom:
            ....:             continue
            ....:         stgraph = ds.gamma
            ....:         exp = Exponent.from_kappa_psi_monomial(ds.gamma, ds.poly.monom[0])
        """
        dg, edge_to_legs = stgraph._decorated_graph()

        mkappa, mpsi = monomial

        kappa = {}
        for v, kappav in enumerate(mkappa):
            if kappav:
                gv = dg._genera[v]
                nv = dg.degree(v)
                dimv = int(3 * gv - 3 + nv)
                kappa[v] = ETuple({int(i): int(j) for i, j in enumerate(kappav) if j}, length=dimv)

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
                psi_edge[u, v] = VectorPartition(exp)

        psi_loop = {}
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
                psi_loop[v] = VectorPartition(exp)

        # TODO: set check=False below
        return Exponent(kappa, psi_leg, psi_edge, psi_loop, check=True)

    def _check(self, decorated_graph=None):
        if not isinstance(self.kappa, dict) or not isinstance(self.psi_leg, dict) or not isinstance(self.psi_edge, dict) or not isinstance(self.psi_loop, dict):
            raise ValueError('non dictionary attribute')

        for v, e in self.kappa.items():
            if decorated_graph is not None:
                decorated_graph._check_vertex(v)
            elif not isinstance(v, numbers.Integral) or v < 0:
                raise ValueError("invalid vertex {!r} in kappa".format(v))

            if not isinstance(e, ETuple) or not all(x >= 0 for x in e) or not e:
                raise TypeError("invalid exponent {!r} in kappa".format(e))

        for (v, l), e in self.psi_leg.items():
            if decorated_graph is not None:
                decorated_graph._check_vertex(v)
            elif not isinstance(v, numbers.Integral) or v < 0:
                raise ValueError("invalid vertex {!r} in psi_leg".format(v))

            if not isinstance(l, numbers.Integral) or l < 0 or (decorated_graph is not None and l not in decorated_graph._markings(v)):
                raise TypeError("invalid leg {!r} in at v={!r} in psi_leg".format(l, v))

            if not isinstance(e, VectorPartition) or e.degree() != 1:
                raise ValueError("invalid exponent {!r} in psi_leg".format(e))

        for (u, v), e in self.psi_edge.items():
            if decorated_graph is not None:
                decorated_graph._check_edge(u, v)
            if not isinstance(u, numbers.Integral) or not isinstance(v, numbers.Integral) or u < 0 or v <= u:
                raise TypeError("invalid edge ({!r}, {!r}) in psi_edge".format(u, v))
            if not isinstance(e, VectorPartition) or e.degree() != 2:
                raise ValueError("invalid exponent {!r} in psi_edge".format(e))

        for v, e in self.psi_loop.items():
            if decorated_graph is not None:
                decorated_graph._check_vertex(v)
            elif not isinstance(v, numbers.Integral) or v < 0:
                raise ValueError("invalid vertex {!r} in psi_loop".format(v))

            if not isinstance(e, VectorPartition) or e.degree() != 2:
                raise TypeError("invalid exponent {!r} in psi_loop".format(e))

    def __repr__(self):
        s = []
        if self.kappa:
            s.append('kappa={}'.format(self.kappa))
        if self.psi_leg:
            s.append('psi_leg={}'.format(self.psi_leg))
        if self.psi_edge:
            s.append('psi_edge={}'.format(self.psi_edge))
        if self.psi_loop:
            s.append('psi_loop={}'.format(self.psi_loop))
        return 'Exponent(' + ', '.join(s) + ')'

    def __bool__(self):
        r"""
        Return whether this exponent is non-zero.
        """
        return bool(self.kappa or self.psi_leg or self.psi_edge or self.psi_loop)

    # TODO: figure out whether we want len(...)
    def __len__(self):
        return len(self.kappa) + len(self.psi_leg) + len(self.psi_edge) + len(self.psi_loop)

    def __eq__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return (self.kappa == other.kappa and
                self.psi_leg == other.psi_leg and
                self.psi_edge == other.psi_edge and
                self.psi_loop == other.psi_loop)

    def __ne__(self, other):
        if type(self) is not type(other):
            raise TypeError
        return (self.kappa != other.kappa or
                self.psi_leg != other.psi_leg or
                self.psi_edge != other.psi_edge or
                self.psi_loop != other.psi_loop)

    def __add__(self, other):
        r"""
        Adding exponent (corresponding to monomial multiplication)

        TESTS::

            sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, VectorPartition
            sage: exp1 = Exponent(kappa={0: ETuple([1, 2, 1])},
            ....:                 psi_leg={(0, 1): VectorPartition('(4)'), (1, 2): VectorPartition('(2)(1)')},
            ....:                 psi_edge={(0, 1): VectorPartition('(1,1)(1,0)'), (0, 2): VectorPartition('(0,1)')},
            ....:                 psi_loop={0: VectorPartition('(2,0)')})
            sage: exp2 = Exponent(kappa={0: ETuple([1, 1, 0]), 1: ETuple([0, 1, 0])},
            ....:                 psi_leg={(0, 1): VectorPartition('(2)(1)'), (1, 1): VectorPartition('(1)')},
            ....:                 psi_edge={(0, 1): VectorPartition('(1,1)'), (0, 2): VectorPartition('(1, 0)'), (1, 2): VectorPartition('(1, 1)')},
            ....:                 psi_loop={0: VectorPartition('(1,0)'), 1: VectorPartition('(1,1)')})
            sage: exp1 + exp2
            Exponent(kappa={0: (2, 3, 1), 1: (0, 1, 0)},
                     psi_leg={(0, 1): VectorPartition('(4)^1(2)^1(1)^1'), (1, 2): VectorPartition('(2)^1(1)^1'), (1, 1): VectorPartition('(1)^1')},
                     psi_edge={(0, 1): VectorPartition('(1,1)^2(1,0)^1'), (0, 2): VectorPartition('(1,0)^1(0,1)^1'), (1, 2): VectorPartition('(1,1)^1')},
                     psi_loop={0: VectorPartition('(2,0)^1(1,0)^1'), 1: VectorPartition('(1,1)^1')})
        """
        if type(self) is not type(other):
            raise TypeError

        ans = Exponent.__new__(Exponent)

        ans.kappa = self.kappa.copy()
        for vertex, value in other.kappa.items():
            if vertex not in ans.kappa:
                ans.kappa[vertex] = value
            else:
                ans.kappa[vertex] = ans.kappa[vertex].eadd(value)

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

        ans.psi_loop = self.psi_loop.copy()
        for key, value in other.psi_loop.items():
            if key in ans.psi_loop:
                ans.psi_loop[key] = self.psi_loop[key] + value
            else:
                ans.psi_loop[key] = value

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

    def __hash__(self):
        try:
            return self._hash
        except AttributeError:
            pass
        kappa = tuple(sorted(self.kappa.items()))
        legs = tuple(sorted(self.psi_leg.items()))
        edges = tuple(sorted(self.psi_edge.items()))
        loops = tuple(sorted(self.psi_loop.items()))
        self._hash = hash((kappa, legs, edges, loops))
        return self._hash

    def expand_monomial_num_terms(self, decorated_graph):
        mult = ZZ.one()
        for (u, v), mp in self.psi_edge.items():
            mult *= mp.expand_monomial_num_terms(decorated_graph.edge_multiplicity(u, v, check=False))
        for v, mp in self.psi_loop.items():
            mult *= mp.expand_monomial_num_terms(decorated_graph._loops[v])
            if not mp.is_symmetric():
                mult <<= 1
        return mult

    def kappa_psi_monomial(self, stgraph):
        r"""
        Return the ``(kappa, psi)`` corresponding to this exponent.

        This is used to reconstruct the old fashioned
        :class:`~admcycles.admcycles.KappaPsiPolynomial`. Be careful that this
        method ignores multiplicities.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, VectorPartition
            sage: from admcycles.stable_graph import StableGraph

            sage: stg = StableGraph([0], [[1, 2, 3, 4, 5, 6]], [(1, 2), (3, 4), (5, 6)])
            sage: exp = Exponent(kappa={0: ETuple([1])})
            sage: exp.kappa_psi_monomial(stg)
            ([[1]], {})
            sage: exp = Exponent(psi_loop={0: VectorPartition('(1,0)^3')})
            sage: exp.kappa_psi_monomial(stg)
            ([[]], {1: 1, 3: 1, 5: 1})
            sage: exp = Exponent(psi_loop={0: VectorPartition('(2,0)(1,1)(1,0)')})
            sage: exp.kappa_psi_monomial(stg)
            ([[]], {1: 1, 3: 1, 4: 1, 5: 2})
            sage: exp = Exponent(psi_loop={0: VectorPartition('(2,0)(1,1)')})
            sage: exp.kappa_psi_monomial(stg)
            ([[]], {1: 1, 2: 1, 3: 2})
        """
        dg, edge_to_legs = stgraph._decorated_graph()

        kappa = []
        for v in range(len(stgraph._genera)):
            if v in self.kappa:
                kappav = list(self.kappa[v])
                while not kappav[-1]:
                    kappav.pop()
            else:
                kappav = []
            kappa.append(kappav)

        coeff = 1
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
        for v, e in self.psi_loop.items():
            for (l0, l1), (e0, e1) in zip(edge_to_legs[v, v], e.flat()):
                if e0:
                    psi[l0] = e0
                if e1:
                    psi[l1] = e1

        return (kappa, psi)

    def change_of_basis(self, basis1, basis2):
        r"""
        Return the dictionary corresponding to the a change of basis.
        """
        ans = {}

        if not (self.psi_leg or self.psi_edge or self.psi_loop):
            return self

        psi_legs = {key: mp.change_of_basis(basis1, basis2) for key, mp in self.psi_leg.items()}
        psi_edges = {key: mp.change_of_basis(basis1, basis2) for key, mp in self.psi_edge.items()}
        psi_loops = {key: mp.change_of_basis(basis1, basis2) for key, mp in self.psi_loop.items()}

        for (psi_leg, psi_edge, psi_loop) in itertools.product(psi_legs, psi_edges, psi_loops):
            pass


class DecoratedGraphPolynomial(SageObject):
    r"""
    Polynomial for decorated graphs.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial, Exponent, ETuple, VectorPartition
        sage: exp1 = Exponent(kappa={0: ETuple([0, 0, 1])})
        sage: exp2 = Exponent(psi_loop={0: VectorPartition('(1,1)(1,0)')})
        sage: data = {exp1: 1/3, exp2: -3/5}
        sage: DecoratedGraphPolynomial(data)
        1/3*(kappa_3)_0 - 3/5*mpsi_loop(0)[(1,1)^1(1,0)^1]
    """
    # record the basis we use to implement the multiplication correctly
    # (either monomial or multiplicative)
    __slots__ = ['_data', '_mutable', '_basis', '_hash']

    def __init__(self, data, basis=BASIS_MONOMIAL, mutable=False):
        self._data = data
        self._mutable = mutable
        self._basis = basis

    @staticmethod
    def from_decstratum(ds):
        r"""
        EXAMPLES::

            sage: from admcycles.admcycles import decstratum
            sage: from admcycles.stable_graph import StableGraph
            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial, Exponent, ETuple, VectorPartition
            sage: g = StableGraph([2, 2], [[1, 2, 3, 4, 5, 6, 8], [7, 9]],
            ....:                 [(2, 3), (4, 5), (6, 7), (8, 9)])

            sage: ds = decstratum(g, psi={1: 1})
            sage: DecoratedGraphPolynomial.from_decstratum(ds)
            mpsi_leg(0,1)[(1)^1]

        In the following example we get a factor `1/4` and `1/2` because the
        psi loop monomials `(2,1)` and `(1, 1)` expand respectively as `psi_1^2
        psi_2 + psi_1  psi_2^2 + psi_3^2 psi_4 + psi_3 psi_4^2` and `psi_1
        psi_2 + psi_3 psi_4`::

            sage: ds1 = decstratum(g, psi={2: 1, 3: 2})
            sage: ds2 = decstratum(g, psi={2: 2, 3: 1})
            sage: exp = Exponent(psi_loop={0: VectorPartition('(2,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1) == DecoratedGraphPolynomial.from_decstratum(ds2) == DecoratedGraphPolynomial({exp: 1/4})
            True

            sage: ds1 = decstratum(g, psi={2: 1, 3: 1})
            sage: exp = Exponent(psi_loop={0: VectorPartition('(1,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1) == DecoratedGraphPolynomial({exp: 1/2})
            True

        In the following example we get a factor `1/2` and `1` because the psi
        edge monomials `(2,1)(1,1)` and `(1,1)^2` expands respectively as
        `psi_6 psi_7 psi_8^2 psi_9 + psi_6^1 psi_7 psi_8 psi_9` and `psi_6
        psi_7 psi_8 psi_9`::

            sage: ds1 = decstratum(g, psi={6: 1, 7: 1, 8: 2, 9: 1})
            sage: ds2 = decstratum(g, psi={6: 2, 7: 1, 8: 1, 9: 1})
            sage: exp = Exponent(psi_edge={(0, 1): VectorPartition('(2,1)(1,1)')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1) == DecoratedGraphPolynomial.from_decstratum(ds2) == DecoratedGraphPolynomial({exp: 1/2})
            True

            sage: ds1 = decstratum(g, psi={6: 1, 7: 1, 8: 1, 9: 1})
            sage: exp = Exponent(psi_edge={(0, 1): VectorPartition('(1,1)^2')})
            sage: DecoratedGraphPolynomial.from_decstratum(ds1) == DecoratedGraphPolynomial({exp: 1})
            True
        """
        data = {}
        dg, edge_to_legs = ds.gamma._decorated_graph()
        poly = ds.poly
        for monom, coeff in zip(ds.poly.monom, ds.poly.coeff):
            exp = Exponent.from_kappa_psi_monomial(ds.gamma, monom)
            data[exp] = coeff / exp.expand_monomial_num_terms(dg)

        return DecoratedGraphPolynomial(data)

    def __eq__(self, other):
        if type(self) is not type(other):
            raise TypeError
        if self._basis == other._basis:
            return self._data == other._data
        else:
            raise ValueError('polynomials in different bases')

    def __ne__(self, other):
        if type(self) is not type(other):
            raise TypeError
        if self._basis == other._basis:
            return self._data != other._data
        else:
            raise ValueError('polynomials in different bases')

    def _new(self, data, basis=None, mutable=None):
        ans = DecoratedGraphPolynomial.__new__(DecoratedGraphPolynomial)
        ans._data = data
        ans._data = basis if basis is not None else self._basis
        ans._mutable = mutable if mutable is not None else self._mutable
        return ans

    def change_of_basis(self, basis, inplace=True):
        basis = get_basis(basis)
        if self._basis == basis:
            return self.copy() if self._mutable else self
        if inplace and not self._mutable:
            raise ValueError('immutable polynomial; use a copy instead')
        new_data = dict_sum((exp.change_of_basis(self._basis, basis), coeff) for exp, coeff in self._data.items())
        if inplace:
            self._data = new_data
            self._basis = basis
            return self
        else:
            return self._new(data, basis)

    def decstratum(self, stgraph):
        r"""
        Return the :class:`decstratum` associated to this polynomial on the
        stable graph ``stgraph``.

        EXAMPLES::

            sage: from admcycles.admcycles import decstratum
            sage: from admcycles.stable_graph import StableGraph
            sage: from admcycles.decorated_graph_polynomial import DecoratedGraphPolynomial
            sage: g = StableGraph([2, 2], [[1, 2, 3, 4 ,6], [5, 7]], [(2, 3), (4, 6), (5, 7)])
            sage: ds = decstratum(g, [[0,1], []], {1: 1, 2:2, 4:1, 5:1, 6:1})
        """
        from .admcycles import decstratum, KappaPsiPolynomial
        monomials = []
        coefficients = []
        dg, _ = stgraph._decorated_graph()
        for mp, coeff in self._data.items():
            monomials.append(mp.kappa_psi_monomial(stgraph))
            coefficients.append(coeff * mp.expand_monomial_num_terms(dg))

        poly = KappaPsiPolynomial(monomials, coefficients)
        return decstratum(stgraph, poly=poly)

    @staticmethod
    def _monomial_str(exp, basis, unicode=False):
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

        basis_letter = _basis_to_str[basis]

        result = []
        kappa_str = []
        for v, e in exp.kappa.items():
            for deg, power in e.sparse_iter():
                deg += 1
                kappa_str.append(kappa_name + index_prefix + num_str(deg, indices) + (exponent_prefix + num_str(power, exponents) if power != 1 else ''))
            result.append(('({})' + index_prefix + '{}').format('*'.join(kappa_str), num_str(v, indices)))

        for (v, l), mp in exp.psi_leg.items():
            result.append(basis_letter + psi_name + index_prefix + 'leg({},{})[{}]'.format(v, l, mp.str()))

        for (u, v), mp in exp.psi_edge.items():
            result.append(basis_letter + psi_name + index_prefix + 'edge({},{})[{}]'.format(u, v, mp.str()))

        for v, mp in exp.psi_loop.items():
            result.append(basis_letter + psi_name + index_prefix + 'loop({})[{}]'.format(v, mp.str()))

        return '*'.join(result)

    def str(self, unicode=False):
        result = ''
        for i, (m, c) in enumerate(self._data.items()):
            cs = repr(c)
            ms = self._monomial_str(m, self._basis, unicode)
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

    def __add__(self, other):
        r"""
        Return the addition of the polynomials ``self`` and ``other``.
        """
        if type(self) is not type(other):
            raise TypeError
        if len(self._data) < len(other._data):
            self, other = other, self
        ans = self.copy(mutable=True)
        for exp, coeff in other._data.items():
            if exp in ans._data:
                ans._data[exp] += coeff
                if not ans._data[exp]:
                    del ans._data[exp]
            else:
                ans._data[exp] = coeff
        if not (self._mutable or other._mutable):
            ans.set_immutable()
        return ans

    def mul(self, other, decorated_graph=None):
        r"""
        Return the multiplication of the polynomials ``self`` and ``other``.
        """
        data = {}
        n = None
        for exp1, coeff1 in self._data.items():
            for exp2, coeff2 in self._data.items():
                psi_leg = {}
                for key, mp1 in exp1.psi_leg.items():
                    if key in exp2.psi_leg:
                        if decorated_graph is not None:
                            v, l = key
                            n = decorated_graph.markings(v).count(l)
                        mp2 = exp2.psi_leg[key]
                        psi_loop[key] = mp1.monomial_product(mp2, n)
                    else:
                        psi_loop[key] = [{mp1: 1}]

                psi_edge = {}
                for key, mp1 in exp1.psi_edge.items():
                    if key in exp2.psi_edge:
                        if decorated_graph is not None:
                            u, v = key
                            n = decorated_graph.multiplicity(u, v)
                        mp2 = exp2.psi_edge[key]
                        psi_edge[key] = mp1.monomial_product(mp2, n)
                    else:
                        psi_edge[key] = [{mp1: 1}]

                psi_loop = {}
                for key, mp1 in exp1.psi_loop.items():
                    if key in exp2.psi_loop:
                        if decorated_graph is not None:
                            v = key
                            n = decorated_graph._loops[v]
                        mp2 = exp2.psi_loop[key]
                        psi_loop[key] = mp1.monomial_product(mp2, n)
                    else:
                        psi_loop[key] = [{mp1: 1}]


                exp1.psi_edge
                exp2.psi_edge

    def __mul__(self, other):
        return self.mul(other)


class TautologicalClass(ModuleElement):
    __slots__ = ['_terms', '_hash', '_mutable']
    def __init__(self, parent, terms=None, mutable=False):
        # keys are indices in the underlying StableGraphPoset
        # values are DecoratedGraphPolynomial
        self._terms = terms if terms is not None else {}
        self._mutable = mutable
        ModuleElement.__init__(self, parent)

    def _new(self, terms):
        parent = self.parent()
        cls = parent.__make_element_class__(TautologicalClass)
        return cls(parent, terms)

    def _repr_(self):
        R = self.parent()
        if not self._terms:
            return '0'
        lines = ['Graph (id={}): {}\nDecoratedGraphPolynomial: {}'.format(t, R._poset._graphs[t], poly) for t, poly in self._terms.items()]
        return '\n\n'.join(lines)

    def _add_(self, other):
        if not other._terms:
            return self.copy() if self.is_mutable() else self
        if not self._terms:
            return other.copy() if other.is_mutable() else other
        if len(self._terms) < len(other._terms):
            self, other = other, self
        new_terms = {g: poly.copy() for g, poly in self._terms.items()}
        for g, term in other._terms.items():
            if g in new_terms:
                new_terms[g] += term
            else:
                new_terms[g] = term
        return self._new(new_terms)


def kappa(g, n, a):
    r"""
    Return the kappa class.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import kappa
        sage: kappa(2, 1, 1)
        Graph (id=0): DecoratedGraph([2], [[1]], [])
        DecoratedGraphPolynomial: (kappa_1)_0
    """
    from admcycles.tautological_ring import TautologicalRing
    R = TautologicalRing(g, n)
    t = 0 # index of the trivial graph in the poset
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    exp = Exponent(kappa={0: ETuple({int(a)-1: 1}, length=3*int(g)-3+int(n))})
    elt._terms[t] = DecoratedGraphPolynomial({exp: R.base_ring().one()})
    return elt

def psi(g, n, i):
    r"""
    Return the psi class.

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import psi
        sage: psi(2, 1, 1)
        Graph (id=0): DecoratedGraph([2], [[1]], [])
        DecoratedGraphPolynomial: mpsi_leg(0,1)[(1)^1]
    """
    from admcycles.tautological_ring import TautologicalRing
    R = TautologicalRing(g, n)
    t = 0 # index of the trivial graph in the poset
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    exp = Exponent(psi_leg={(0, i): VectorPartition('(1)')})
    elt._terms[t] = DecoratedGraphPolynomial({exp: R.base_ring().one()})
    return elt

def irreducible_boundary_divisor(g, n):
    r"""
    Return the irreducible boundary divisor.

    EXAMPLES::

         sage: from admcycles.decorated_graph_polynomial import irreducible_boundary_divisor
         sage: irreducible_boundary_divisor(2, 1)
         Graph (id=2): DecoratedGraph([1], [[1]], [(0, 0, 1)])
         DecoratedGraphPolynomial: 1
    """
    from admcycles.tautological_ring import TautologicalRing
    if g == 0:
        raise ValueError
    R = TautologicalRing(g, n)
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    dg = DecoratedGraph([g-1], [list(range(n, 0, -1))], [(0, 0, 1)])
    t, _ = R._poset.identify(dg)
    exp = Exponent()
    elt._terms[t] = DecoratedGraphPolynomial({exp: R.base_ring().one()})
    return elt

def separable_boundary_divisor(g1, markings1, g2, markings2):
    from admcycles.tautological_ring import TautologicalRing
    markings = markings1 + markings2
    markings.sort(reverse=True)
    R = TautologicalRing(g1 + g2, tuple(markings))
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    dg = DecoratedGraph([g1, g2], [markings1, markings2], [(0, 1, 1)])
    t, _ = R._poset.identify(dg)
    exp = Exponent()
    elt._terms[t] = DecoratedGraphPolynomial({exp: R.base_ring().one()})
    return elt
