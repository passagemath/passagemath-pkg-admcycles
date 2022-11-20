r"""
Polynomials to decorate pre-stable graphs

The :class:`Exponent` and :class:`Polynomial` below are intended to replace the
:class:`~admcycles.admcycles.KappaPsiPolynomial` class. It uses the
:class:`~admcycles.decorated_graph.DecoratedGraph`.
"""

import itertools
import numbers
from collections import defaultdict

from sage.structure.sage_object import SageObject
from sage.structure.element import ModuleElement
from sage.rings.polynomial.polydict import ETuple
from sage.libs.gap.libgap import libgap
from sage.combinat.integer_lists.invlex import IntegerListsLex

from sage.rings.integer_ring import ZZ

from sage.groups.perm_gps.permgroup import PermutationGroup
from sage.groups.perm_gps.permgroup_named import SymmetricGroup

from .moduli import get_moduli, MODULI_SM, MODULI_RT, MODULI_CT, MODULI_TL, MODULI_ST
from .decorated_graph import DecoratedGraph
from .integer_list import ordered_set_partitions
from .symmetric_functions import Multipartition


class Exponent:
    r"""
    Exponent corresponding to a monomial in a polynomial decoration of a stable
    graph.

    An exponent holds 4 dictionary attributes: ``kappa``, ``psi_leg``,
    ``psi_edge`` and ``psi_loop``.
    - in the dictionary ``kappa`` keys are vertices (non-negative integers),
      values are ``ETuple``
    - ``psi_leg`` encodes psi classes on legs. Keys are pair of integers
      ``(vertex, leg_class)`` and values are ``Multipartition`` encoding the
      symmetric monomial in the elementary symmetric function basis
      e_1 = m_{1} = X1 + X2 + X3 + ...
      e_2 = m_{1,1} = X1 X2 + X1 X3 + X2 X3 + ...
      ...
    - ``psi_edge`` encodes psi classes on edges. Keys are edges ``(u, v)``
      (with ``u < v``) and values are ``Multipartition`` encoding the
      symmetric monomial in the elementary symmetric function basis
      e_(1,0) = X1 + X2 + X3 + ...
      e_(0,1) = Y1 + Y2 + Y3 + ...
      e_(1,1) = X1 Y1 + X2 Y2 + X3 Y3 + ...
      ...
    - ``psi_loop`` encodes psi classes on loops. Keys are verteces (non-negative integers),
      values are ``Multipartition`` (here they are strict as we have the additional symmetry
      Xi <-> Yi)

    EXAMPLES::

        sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, Multipartition
        sage: e = Exponent(kappa={0: ETuple([1])},
        ....:              psi_leg={(2, 1): Multipartition('(2)^1(1)^2')},
        ....:              psi_edge={(0, 1): Multipartition('(2,0)^1(1,1)^1(0,2)^1')},
        ....:              psi_loop={1: Multipartition('(2,0)^1(1,1)^1')})
        sage: e
    """
    __slots__ = ['kappa', 'psi_leg', 'psi_edge',
                 'psi_loop', '_hash']
    def __init__(self, kappa=None, psi_leg=None,
                 psi_edge=None, psi_loop=None, check=True):

        self.kappa = kappa if kappa is not None else {}

        self.psi_leg = psi_leg if psi_leg is not None else {}
        self.psi_edge = psi_edge if psi_edge is not None else {}
        self.psi_loop = psi_loop if psi_loop is not None else {}

        if check:
            self._check()

    def _check(self):
        for v, e in self.kappa.items():
            if not isinstance(v, numbers.Integral) or not isinstance(e, ETuple):
                raise TypeError("invalid kappa")
            if v < 0:
                raise ValueError("invalid vertex in kappa")

        for (v, l), e in self.psi_leg.items():
            if not isinstance(v, numbers.Integral) or not isinstance(l, numbers.Integral) or not isinstance(e, Multipartition):
                raise TypeError("invalid psi_leg")
            if v < 0 or l < 0:
                raise ValueError("invalid vertex or leg class in psi_leg")
            if not e:
                raise ValueError("empty multipartition in psi_leg")
            if e.degree() != 1:
                raise ValueError("invalid partition in psi_leg")

        for (u, v), e in self.psi_edge.items():
            if not isinstance(u, numbers.Integral) or not isinstance(v, numbers.Integral) or not isinstance(e, Multipartition):
                raise TypeError("invalid psi_edge")
            if u < 0 or v < u:
                raise ValueError("invalid edge in psi_edge")
            if not e:
                raise ValueError("empty multipartition in psi_edge")
            if e.degree() != 2:
                raise ValueError("invalid multipartition in psi_edge")

        for v, e in self.psi_loop.items():
            if not isinstance(v, numbers.Integral) or not isinstance(e, Multipartition):
                raise TypeError("invalid psi_loop")
            if v < 0:
                raise ValueError("invalid vertex in psi_loop")
            if not e:
                raise ValueError("empty multipartition in psi_loop")
            if e.degree() != 2 or not e.is_strict():
                raise ValueError("invalid strict multipartition in psi_loop")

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

            sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, Multipartition
            sage: e1 = Exponent(kappa={0: ETuple([1, 0])},
            ....:              psi_leg={(2, 1): Multipartition([(2, 2, 1), (1, 1, 2)])},
            ....:              psi_edge={(0, 1): Multipartition([(2, 2, 0, 1), (2, 1, 1, 1)])},
            ....:              psi_loop={1: Multipartition([(2, 2, 0, 1), (2, 1, 1, 1)])})
            sage: e2 = Exponent(kappa={0: ETuple([1, 2]), 1: ETuple([1])},
            ....:               psi_leg={(2, 2): Multipartition([(1, 1, 1)]), (2, 1): Multipartition([(1, 1, 1)])},
            ....:               psi_edge={(0, 2): Multipartition([(2, 1, 1, 1)])},
            ....:               psi_loop={1: Multipartition([(2, 1, 1, 1)])})
            sage: e1 + e2
            Exponent(kappa={0: (2, 2), 1: (1,)},
                     psi_leg={(2, 1): Multipartition([(2, 2, 1), (1, 1, 3)]), (2, 2): Multipartition([(1, 1, 1)])},
                     psi_edge={(0, 1): Multipartition([(2, 2, 0, 1), (2, 1, 1, 1)]), (0, 2): Multipartition([(2, 1, 1, 1)])},
                     psi_loop={1: Multipartition([(2, 2, 0, 2), (2, 1, 1, 2)])})
        """
        if type(self) is not type(other):
            raise TypeError

        ans = Exponent.__new__(Exponent)

        ans.kappa = self.kappa.copy()
        for vertex, value in other.kappa.items():
            if vertex not in ans.kappa:
                ans.kappa[vertex] = value
            else:
                ans.kappa[vertex] = value.eadd(ans.kappa[vertex])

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
        for key, value in self.psi_loop.items():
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

    def kappa_psi_polynomial(self, stgraph):
        r"""
        Return the :class:`KappaPsiPolynomial` corresponding to this monomial.

        EXAMPLES::

            sage: from admcycles.decorated_graph_polynomial import Exponent, ETuple, Multipartition
            sage: from admcycles.stable_graph import StableGraph
        """
        from .admcycles import KappaPsiPolynomial

        dg, edge_to_legs = stgraph._decorated_graph()

        kappa = [[] for _ in dg.vertices()]
        for v, exp in self.kappa.items():
            kappa[v] = [0] + list(exp)
            while kappa[v][-1] == 0:
                kappa[v].pop()
        p_kappa = KappaPsiPolynomial([(kappa, {})], [1])

        psi = {}
        for (vertex, marking), exp in self.psi_leg.items():
            if marking in psi:
                raise ValueError("repeated marking")
            if exp.degree() != 1 or len(exp) != 1:
                raise ValueError("marking with multiplicity")
            s, _, mult = exp._data[0]
            if s != 1:
                raise ValueError("marking with multiplicity")
            psi[marking] = mult
        p_psi_leg = KappaPsiPolynomial([([[] for _ in dg.vertices()], psi)], [1])

        p_psi_edge = KappaPsiPolynomial([([[] for _ in dg.vertices()], {})], [1])
        for edge, exp in self.psi_edge.items():
            edges = edge_to_legs[edge]
            assert len(exp) <= len(edges)
            for mp, coeff in exp.powersum_to_monomial_dict().items():
                for (value1, value2), (leg1, leg2) in zip(mp.flat_iterator(), edges):
                    psi[leg1] = value1
                    psi[leg2] = value2
                p_psi_edge *= KappaPsiPolynomial([([[] for _ in dg.vertices()], psi)],
                                                 [coeff * mp.expand_monomial_num_terms()])

        p_psi_loop = KappaPsiPolynomial([([[] for _ in dg.vertices()], {})], [1])
        for vertex, value in self.psi_loop.items():
            edges = edge_to_legs[vertex, vertex]
            assert len(value) <= len(edges)
            for mp, coeff in exp.powersum_to_monomial_dict().items():
                for (value1, value2), (leg1, leg2) in zip(mp.flat_iterator(), edges):
                    psi[leg1] = value1
                    psi[leg2] = value2
                p_psi_loop *= KappaPsiPolynomial([([[] for _ in dg.vertices()], psi)],
                                                 [coeff * mp.expand_monomial_num_terms()])

        return p_kappa * p_psi_leg * p_psi_edge * p_psi_loop


class Polynomial:
    __slots__ = ['_data', '_mutable', '_hash']

    def __init__(self, data, mutable=False):
        self._data = data
        self._mutable = mutable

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
        ans = Polynomial.__new__(Polynomial)
        ans._data = self._data.copy()
        ans._mutable = True
        if not mutable:
            ans.set_immutable()
        return ans

    def __neg__(self):
        ans = Polynomial.__new__(Polynomial)
        ans._data = {exp: -coeff for exp, coeff in self._data}
        ans._mutable = self._mutable
        return ans

    def __add__(self, other):
        if type(self) is not type(other):
            raise TypeError
        if len(self._data) < len(other._data):
            self, other = other, self
        ans = self.copy(mutable=True)
        for exp, coeff in self._data.items():
            if exp in ans._data:
                ans._data[exp] += coeff
            else:
                ans._data[exp] = coeff
        if not (self._mutable or other._mutable):
            ans.set_immutable()
        return ans

#####################################################################
# Tautological class                                                #
#                                                                   #
# The TautologicalClass below is a replacement of the current       #
# admcycles.tautological_ring.TautologicalClass. It uses the new    #
# DecoratedGraph, Exponent, Polynomial implemented in this file.    #
#####################################################################

class TautologicalClass(ModuleElement):
    __slots__ = ['_terms', '_hash', '_mutable']
    def __init__(self, parent, terms=None, mutable=False):
        # keys are indices in the underlying StableGraphPoset
        # values are Polynomial
        self._terms = terms if terms is not None else {}
        self._mutable = mutable
        ModuleElement.__init__(self, parent)

    def _new(self, terms):
        parent = self.parent()
        cls = parent.__make_element_class__(TautologicalClass)
        return cls(parent, terms)

    def _repr_(self):
        return repr(self.monomial_representative())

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

    def decstratum_symmetric_representative(self):
        pass

    def decstratum_monomial_representative(self):
        from admcycles.admcycles import decstratum
        P = self.parent()
        ans = P.zero()
        for i, poly in self._terms.items():
            dg = self.parent()._poset._graphs[i]
            stgraph = dg.to_labelled()
            # get populated with one, we removed it by hand afterwards
            ds = decstratum(stgraph)
            ds.poly.monom.pop()
            ds.poly.coeff.pop()
            for exp, coeff in poly._data.items():
                ds.poly.monom.append(exp.kappa_psi_monomial(stgraph))
                ds.poly.coeff.append(coeff)
            ans._terms[ds.gamma] = ds
        return ans

#####################################################################
# Auxilliary functions for testing                                  #
#####################################################################

def kappa(g, n, a):
    from admcycles.tautological_ring import TautologicalRing
    R = TautologicalRing(g, n)
    t = 0 # index of the trivial graph in the poset
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    elt._terms[t] = Polynomial({Exponent(kappa={0: ETuple([0]*(a-1) + [1])}): R.base_ring().one()})
    return elt

def psi(g, n, i):
    from admcycles.tautological_ring import TautologicalRing
    R = TautologicalRing(g, n)
    t = 0 # index of the trivial graph in the poset
    cls = R.__make_element_class__(TautologicalClass)
    elt = cls(R)
    elt._terms[t] = Polynomial({Exponent(psi_leg={i: Multipartition([(1, 1, 1)])}): R.base_ring().one()})
    return elt
