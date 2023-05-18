# -*- coding: utf-8 -*-
r"""
The strata algebra.

The strata algebra as defined by Pixton (TODO: reference). Its linear basis is
indexed by certain multigraphs decorated by genus information, markings
together with kappa and psi decorations. Our graphs always have labeled
vertices by the integers `0`, `1`, ... An oriented edge is a pair of vertices
`(u, v)` in the graph.  When we consider an edge, we always consider the pair
with `u \le v`.

The kappa decoration at each vertex is a polynomial in the variables
`\kappa_1, \kappa_2, \ldots`.

The psi decorations could appear on edges and markings. They are also
encoded by polynomials but naturally indexed by edges which do not
have labels. We use the monomial basis which is symmetric under relabelling
and makes it unambiguous. More precisely, if we have a multiedge of
degree 3 between the vertices 0 and 1 the psi-decoration on this
multi-edge can be considered as elements in `\QQ[x_1, y_1, x_2, y_2, x_3, y_3]`
invariant under the symmetric group `Sym(3)` acting on the indices (where
each pair `(x_i, y_i)` corresponds to the decoration on the i-th edge). We
use the monomial basis on this space indexed by vector partitions
of dimension 2. Namely

- `vp = [(0,0)]` : `1`
- `vp = [(1,0)]` : `x_1 + x_2 + x_3`
- `vp = [(0,1)]` : `y_1 + y_2 + y_3`
- `vp = [(2,0)]` : `x_1^2 + x_2^2 + x_3^2`
- `vp = [(1,0)^2]`: `x_1 x_2 + x_1 x_3 + x_2 x_3`
- `vp = [(1,0),(0,1)]`: `x_1 y_2 + x_1 y_3 + x_2 y_1 + x_2 y_3 + x_3 y_1 + x_3 y_2`
- \ldots

We use the notation ``psi_edge(u,v)[vp]` to denote the psi decoration on the
edge `(u,v)` in this monomial basis where `vp` is a vector partition.

For markings, we have the same problem in the presence of repeated markings.
This time we use monomial basis on univariate polynomial and the monomial basis
is indexed by standard integer partitions. We use the notation
``psi_leg(v,i)[p]`` to denote the psi decoration at the legs with label ``i``
at the vertex ``v``.
"""

import itertools
import numbers

from sage.misc.misc_c import prod
from sage.misc.cachefunc import cached_method

from sage.arith.misc import factorial, multinomial

from sage.categories.functor import Functor
from sage.categories.pushout import ConstructionFunctor
from sage.categories.algebras import Algebras

from sage.structure.unique_representation import UniqueRepresentation
from sage.structure.element import ModuleElement
from sage.structure.sage_object import SageObject

from sage.categories.rings import Rings

from sage.rings.ring import Algebra
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ

from .integer_list import is_trivial_group
from .moduli import get_moduli, _moduli_to_str, num_edges_bound, socle_degree, MODULI_ST
from .decorated_graph import DecoratedGraph, DecoratedGraphMorphism
from .decorated_graph_polynomial import VectorPartition, Exponent, DecoratedGraphPolynomial, exponents_mod_automorphism, psi_leg_monomial, kappa_monomial
from .stable_graph_poset import StableGraphPoset
from .symmetric_functions import dict_add_inplace

_CommutativeRings = Rings().Commutative()


# TODO: This is currently wrong because of some issues in some "multiplicity" of the morphism
# that has to be taken into account
VERBOSITY = 1
class GenericCommonDegeneration(SageObject):
    r"""
    Generic common degeneration of two stable graphs.

    This class is the cornerstone of the multiplication in the strata algebra.

    EXAMPLES::

        sage: from admcycles.strata_algebra import StrataAlgebra
        sage: from admcycles.decorated_graph import DecoratedGraph, DecoratedGraphMorphism
        sage: from admcycles.symmetric_functions import VectorPartition
        sage: from admcycles.decorated_graph_polynomial import Exponent, DecoratedGraphPolynomial
        sage: from admcycles.strata_algebra import GenericCommonDegeneration

        sage: S = StrataAlgebra(1, 1)
        sage: g = DecoratedGraph([0], [[1]], [(0, 0, 1)])
        sage: g1 = DecoratedGraph([1], [[1]], [])
        sage: g2 = DecoratedGraph([0], [[1]], [(0, 0, 1)])
        sage: m1 = DecoratedGraphMorphism(domain=g, codomain=g1, vertex_images=(0,), edge_preimages={})
        sage: m2 = DecoratedGraphMorphism(domain=g, codomain=g2, vertex_images=(0,), edge_preimages={(0, 0): {(0, 0): 1}})
        sage: cmd = GenericCommonDegeneration(S, m1, m2)

        sage: S = StrataAlgebra(0, 5)
        sage: g = DecoratedGraph([0, 0], [[2, 1], [5, 4, 3]], [(0, 1, 1)])
        sage: cmd = GenericCommonDegeneration(S, g.identity_morphism(), g.identity_morphism())

        sage: S = StrataAlgebra(3, 0)
        sage: g = DecoratedGraph([0, 0, 0], [[], [], []], [(0, 0, 1), (0, 1, 3), (1, 2, 1)])
        sage: cmd = GenericCommonDegeneration(S, g.identity_morphism(), g.identity_morphism())
    """
    def __init__(self, strata_algebra, morphism1, morphism2, orbit_size):
        if type(morphism1) is not DecoratedGraphMorphism or type(morphism2) is not DecoratedGraphMorphism:
            raise TypeError('arguments must be decorated graph morphisms')
        if morphism1._domain is not morphism2._domain:
            raise ValueError('invalid pair of morphisms')
        self._domain = morphism1._domain
        self._mor1 = morphism1
        self._mor2 = morphism2
        self._strata_algebra = strata_algebra
        self._orbit_size = orbit_size

        # Each multiedge (u,v) of the domain get partitioned into three buckets
        # - components covered by mor1.codomain() only
        # - components covered by mor2.codomain() only
        # - components covoered by both mor1.codomain() and mor2.codomain()
        # The sizes of each of them are respectively stored in respectively
        # self._covering1[(u, v)], self._covering2[(u, v)] and self._intersection[(u, v)]
        self._intersection = {}
        self._covering1 = morphism1.covered_edges()
        self._covering2 = morphism2.covered_edges()
        mtot = 0
        for (u, v, m) in self._domain.edges():
            uv = (u, v)
            m1 = self._covering1.get(uv, 0)
            m2 = self._covering2.get(uv, 0)
            if m1 + m2 < m or m1 > m or m2 > m:
                raise ValueError('invalid pair of morphisms')
            self._intersection[uv] = m1 + m2 - m
            mtot += m1 + m2 - m

        assert sum(self._intersection.values()) == self._mor1._codomain.num_edges() + self._mor2._codomain.num_edges() - self._domain.num_edges()

        # compute the excess monomial
        # prod_{e = (h,h')} (-(psi_h + psi_{h'}))
        # where the product is over edges in the intersection
        base_ring = strata_algebra.base_ring()
        coeff = -base_ring.one() if mtot % 2 else base_ring.one()
        edges = []
        exponents = []
        for uv, m in self._intersection.items():
            if not m:
                continue
            edges.append(uv)
            if uv[0] == uv[1]:
                exponents.append([VectorPartition([(1, 0)] * m)])
            else:
                exponents.append([VectorPartition([(1, 0)] * (m - k) + [(0, 1)] * k) for k in range(m + 1)])
        data = {}
        for vps in itertools.product(*exponents):
            exp = Exponent(psi_edge={uv: vp for uv, vp in zip(edges, vps)})
            data[exp] = coeff
        self._excess = DecoratedGraphPolynomial(data, mutable=False)

        if VERBOSITY:
            print('-' * 80)
            print(self)
            print('excess = {}'.format(self._excess))

    def _repr_(self):
        return 'GenericCommonDegeneration(\n' + str(self._mor1) + ',\n' + str(self._mor2) + ')'


    def weight(self):
        r"""
        As :class:`DecoratedGraphMorphism` represents several morphisms we
        need to take some multiplicity into account.
        """
        mult = ZZ.one()
        mult *= 2 ** (self._mor1._codomain.num_loops() + self._mor2._codomain.num_loops() - self._domain.num_loops())
        G = self._domain
        G1 = self._mor1._codomain
        G2 = self._mor2._codomain

        for (u, v, m) in G.edges():
            uv = (u, v)
            m1 = self._covering1.get(uv, 0)
            m2 = self._covering2.get(uv, 0)
            m12 = m1 + m2 - m
            m1 -= m12
            m2 -= m12
            assert m1 + m2 + m12 == m
            mult /= (factorial(m12) * factorial(m1) * factorial(m2))

        for (u, v, m) in G1.edges():
            mult *= factorial(m)

        for (u, v, m) in G2.edges():
            mult *= factorial(m)

        return self._orbit_size * mult / self._domain.automorphism_group().cardinality()

    def polynomial_pullback_and_multiply(self, p1, p2, mutable=False):
        r"""
        Pullback ``p1`` and ``p2`` along respectively the first and second morphism
        and multiply them together with the excess polynomial.

        The result is a :class:`DecoratedGraphPolynomial` on the common domain of
        the two morphisms.
        """
        if VERBOSITY:
            print('polynomial_pullback_and_multiply')
        ans = DecoratedGraphPolynomial({}, mutable=True)
        for (exp1, coeff1), (exp2, coeff2) in itertools.product(p1._data.items(), p2._data.items()):
            term = self.exponent_pullback_and_multiply(exp1, exp2)
            term.scalar_multiplication(coeff1 * coeff2, inplace=True)
            ans += term
        ans.scalar_multiplication(self.weight(), inplace=True)
        if not mutable:
            ans.set_immutable()
        return ans

    def exponent_pullback_and_multiply(self, exp1, exp2):
        r"""
        Helper method for :meth:`polynomial_pullback_and_multiply`.
        """
        if VERBOSITY:
            print('exponent_pullback_and_multiply(exp1={}, exp2={}'.format(exp1, exp2))

        mor1 = self._mor1
        moduli = self._strata_algebra._moduli
        base_ring = self._strata_algebra.base_ring()

        kappa1 = exp1._kappa_pullback(mor1, moduli, base_ring)
        kappa2 = exp2._kappa_pullback(mor2, moduli, base_ring)
        psi_edge1 = exp1._psi_edge_pullback(mor1, moduli, base_ring)
        psi_edge2 = exp2._psi_edge_pullback(mor2, moduli, base_ring)
        psi_leg1 = exp1._psi_leg_pullback(mor1, moduli, base_ring)
        psi_leg2 = exp2._psi_edge_pullback(mor2, moduli, base_ring)

        psi_edge = DecoratedGraphPolynomial({}, True)
        for (exp1, coeff1), (exp2, coeff2), (exp12, coeff12) in itertools.product(psi_edge1._data.items(), psi_edge2._data.items(), self._excess._data.items()):
            if exp1.sum_vanishes(exp2, exp12, decorated_graph=self._domain, g=self._strata_algebra._g, n=self._strata_algebra._n, moduli=self._strata_algebra._moduli):
                continue
            term = self.restricted_monomial_product(exp1, exp2, exp12)
            term.scalar_multiplication(coeff1 * coeff2 * coeff12, inplace=True)
            term.set_immutable()
            psi_edge += term

        return ans

    def restricted_monomial_product(self, exp1, exp2, exp12):
        r"""
        Performs the multiplication of ``exp1`` and ``exp2`` coming from the pullbacks of
        polynomials along the two morphisms together with the excess.

        INPUT:

        - ``exp1``, ``exp2``, ``exp12`` - :class:`Exponent` with only psi edges variables
        """
        moduli = self._strata_algebra._moduli
        base_ring = self._strata_algebra.base_ring()
        if VERBOSITY:
            print('restricted_monomial_product(exp12={} exp1={}, exp2={})'.format(exp12, exp1, exp2))

        if exp1.kappa or exp1.psi_leg or exp2.kappa or exp2.psi_leg or exp12.kappa or exp12.psi_leg:
            raise ValueError('invalid exponents')

        # NOTE: we work edge by edge and make the product afterwards
        for (u, v, m) in self._domain.edges():
            uv = (u, v)
            m12 = self._intersection[uv]
            m1 = self._covering1.get(uv, 0)
            m2 = self._covering2.get(uv, 0)

            e1 = exp1.psi_edge.get(uv, None)
            e2 = exp2.psi_edge.get(uv, None)
            e12 = exp12.psi_edge.get(uv, None)

            if not m12:
                # NOTE: easy case, just have to stack e1 and e2
                raise NotImplementedError('not yet')
            else:
                raise NotImplementedError('m12 not zero')

# TODO: for mutable/immutable element, do we assume that all polynomials in the
# values of self._terms are mutable/immutable?
class StrataAlgebraElement(ModuleElement):
    r"""
    An element of a strata algebra.
    """
    __slots__ = ['_terms', '_hash', '_mutable']

    def __init__(self, parent, terms=None, mutable=False):
        # keys are indices in the underlying StableGraphPoset (ie Python integers)
        # values are DecoratedGraphPolynomial
        self._terms = terms if terms is not None else {}
        self._mutable = mutable
        ModuleElement.__init__(self, parent)

    def _new(self, terms, mutable):
        P = self.parent()
        ans = P.element_class(P, terms, mutable)
        # TODO: remove check
        ans._check()
        return ans

    def __eq__(self, other):
        if type(self) is not type(other):
            return NotImplemented
        return self._terms == other._terms

    def __ne__(self, other):
        if type(self) is not type(other):
            return NotImplemented
        return self._terms != other._terms

    def _check(self):
        for t, p in self._terms.items():
            if not isinstance(t, int):
                raise ValueError
            if t < 0 or t >= len(self.parent()._poset._graphs):
                raise ValueError
            if not isinstance(p, DecoratedGraphPolynomial):
                raise ValueError
            g = self.parent()._poset._graphs[t]
            if p._mutable:
                raise ValueError('mutable polynomial')
            p._check(g, self._moduli, self.base_ring())

    def _to_tautological_ring_element(self):
        r"""
        Return a :class:`~admcycles.tautological_ring.TautologicalClass`

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, 5)
            sage: S.separable_boundary_divisor(0, (1, 2))._to_tautological_ring_element()
            Graph :      [0, 0] [[1, 2, 6], [3, 4, 5, 7]] [(6, 7)]
            Polynomial : 1
        """
        P = self.parent()._poset
        terms = {}
        for t, poly in self._terms.items():
            stgraph = P._graphs[t]._to_stable_graph()
            terms[stgraph] = poly._to_decstratum(stgraph)
        R = self.parent()._to_tautological_ring()
        return R.element_class(R, terms, False)

    def copy(self, mutable=None):
        r"""
        Return a copy of ``self``.
        """
        if mutable is None:
            mutable = self._mutable
        if not self._mutable and not mutable:
            # avoids duplicating immutable data
            return self
        R = self.parent()
        # NOTE: all polynomials are immutable so it is safe to use identical ones here
        return R.element_class(R, self._terms.copy(), mutable)

    def _repr_(self):
        P = self.parent()
        if not self._terms:
            return '0'
        if len(self._terms) == 1 and list(self._terms.keys()) == [0]:
            return str(self._terms[0])
        lines = ['Graph :      {}\nPolynomial : {}'.format(P._poset._graphs[t], poly) for t, poly in self._terms.items()]
        return '\n\n'.join(lines)

    def _lmul_(self, other):
        r"""
        Scalar multiplication by ``other``.

        TESTS::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, 3)
            sage: 2 * S.one()
            2
        """
        P = self.parent()
        if other.is_zero():
            return P.zero()
        elif other.is_one():
            return self.copy()
        new_terms = {g: term.scalar_multiplication(other) for g, term in self._terms.items()}
        return P.element_class(P, new_terms, self._mutable)

    def _add_(self, other):
        r"""
        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, 4)
            sage: S.zero() + S.one() == S.one()
            True
            sage: S.one() + S.one() == S(2)
            True
            sage: S.psi(1) + S.one() + S.psi(2) == 1 + S.psi(2) + S.psi(1)
            True
        """
        if not other._terms:
            return self.copy()
        if not self._terms:
            return other.copy()
        if len(self._terms) < len(other._terms):
            self, other = other, self
        new_terms = {t: poly.copy(mutable=True) for t, poly in self._terms.items()}
        for t, term in other._terms.items():
            if t in new_terms:
                new_terms[t] += term
            else:
                new_terms[t] = term

        mutable = self._mutable or other._mutable
        for poly in new_terms.values():
            poly.set_immutable()
        R = self.parent()
        return R.element_class(R, new_terms, mutable)

    def _mul_(self, other):
        r"""
        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.decorated_graph_polynomial import psi_edge_monomial

            sage: S = StrataAlgebra(0, 5)
            sage: d1 = S.separable_boundary_divisor(0, [1, 2])
            sage: d1 * d1
            Graph :      DecoratedGraph([0, 0], [[2, 1], [5, 4, 3]], [(0, 1, 1)])
            Polynomial : -psi_edge(0,1)[(0,1)]
            sage: d2 = S.separable_boundary_divisor(0, [1, 2, 3])
            sage: d1 * d2
            Graph :      DecoratedGraph([0, 0, 0], [[2, 1], [3], [5, 4]], [(0, 1, 1), (1, 2, 1)])
            Polynomial : 1

            sage: S = StrataAlgebra(1, 2)
            sage: g = S.irreducible_boundary_divisor()
            sage: g * g
            Graph :      DecoratedGraph([0], [[2, 1]], [(0, 0, 1)])
            Polynomial : -2*psi_edge(0,0)[(1,0)]
            <BLANKLINE>
            Graph :      DecoratedGraph([0, 0], [[1], [2]], [(0, 1, 2)])
            Polynomial : 4

            sage: S = StrataAlgebra(2, 0)
            sage: g1 = S(DecoratedGraph([1, 1], [[], []], [(0, 1, 1)]))
            sage: g2 = S(DecoratedGraph([0], [[]], [(0, 0, 2)]))
            sage: g1 * g2
            Graph :      DecoratedGraph([0, 0], [[], []], [(0, 1, 1), (0, 0, 1), (1, 1, 1)])
            Polynomial : 2

            sage: S = StrataAlgebra(1, 4)
            sage: g =  DecoratedGraph([0], [[4, 3, 2, 1]], [(0, 0, 1)])
            sage: c = S(g, psi_edge_monomial(0, 0))
            sage: c * c
            Completely wrong!!!

        TODO in the following the pullback is completely wrong::

            sage: S = StrataAlgebra(2, 1)
            sage: g = DecoratedGraph([1], [[1]], [(0, 0, 1)])
            sage: p = psi_edge_monomial(0, 0)
            sage: S(g, p) * S(g, p)
            Graph :      DecoratedGraph([1], [[1]], [(0, 0, 1)])
            Polynomial : -6*psi_edge(0,0)[(2,1)] - 2*psi_edge(0,0)[(3,0)]
            <BLANKLINE>
            Graph :      DecoratedGraph([0], [[1]], [(0, 0, 2)])
            Polynomial : psi_edge(0,0)[(1,0)^2]
            <BLANKLINE>
            Graph :      DecoratedGraph([1, 0], [[], [1]], [(0, 1, 2)])
            Polynomial : 2*psi_edge(0,1)[(1,0)(0,1)]
        """
        if not self._terms:
            return self.copy()
        if not other._terms:
            return other.copy()

        P = self.parent()
        new_terms = {}
        mutable = self._mutable or other._mutable
        for t1, p1 in self._terms.items():
            for t2, p2 in other._terms.items():
                dict_add_inplace(new_terms, P._multiply(t1, p1, t2, p2, mutable), 1)
        return P.element_class(P, new_terms, self._mutable)


# NOTE: this is not quite the strata algebra as we set some terms to zero
# (when the stable graph vanishes in cohomology or when the degree is
#  beyond the socle degree)
# TODO: introduce a "moduli" to have an implementation of the real strata algebra
class StrataAlgebra(UniqueRepresentation, Algebra):
    r"""
    EXAMPLES::

        sage: from admcycles.strata_algebra import StrataAlgebra

    The strata algebra supports repeated markings::

        sage: S = StrataAlgebra(0, [1] * 4)
        sage: S
        StrataAlgebra(g=0, n=(1, 1, 1, 1), moduli='st') over Rational Field
        sage: len(S.gens(1))
        3

        sage: S = StrataAlgebra(0, [1] * 3 + [2] * 2)
        sage: len(S.gens(1))
        6
    """
    Element = StrataAlgebraElement

    @staticmethod
    def __classcall__(cls, *args, **kwds):
        g = kwds.pop('g', None)
        n = kwds.pop('n', None)
        moduli = kwds.pop('moduli', None)
        base_ring = kwds.pop('base_ring', None)
        if kwds:
            raise ValueError('unknown arguments {}'.format(list(kwds.keys())))
        if len(args) >= 1:
            if g is not None:
                raise ValueError('genus g specified twice')
            g = args[0]
        if len(args) >= 2:
            # g and n
            if n is not None:
                raise ValueError('number of marked points n specified twice')
            n = args[1]
        if len(args) >= 3:
            if moduli is not None:
                raise ValueError('moduli specified twice')
            moduli = args[2]
        if len(args) >= 4:
            if base_ring is not None:
                raise ValueError('base_ring specified twice')
            base_ring = args[3]
        if len(args) > 4:
            raise ValueError('too many arguments for StrataAlgebra: {}'.format(args))

        moduli = get_moduli(moduli)

        if not isinstance(g, numbers.Integral) or g < 0:
            raise ValueError('g must be a non-negative integer')
        g = ZZ(g)
        if n is None:
            n = ZZ.zero()
            markings = ()
        elif isinstance(n, (tuple, list)):
            markings = [ZZ(i) for i in sorted(n)]
            n = len(markings)
            markings.sort()
            if markings and markings[0] <= 0:
                raise ValueError('markings must be positive integers')
            markings = tuple(markings)
        elif isinstance(n, numbers.Integral):
            if n < 0:
                raise ValueError('n must be a non-negative integer')
            n = ZZ(n)
            markings = tuple(range(1, n + 1))
        else:
            raise TypeError('invalid input')

        if base_ring is None:
            base_ring = QQ
        elif base_ring not in _CommutativeRings:
            raise ValueError('base_ring (={}) must be a commutative ring'.format(base_ring))

        if (g, n) in [(0, 0), (0, 1), (0, 2), (1, 0)]:
            raise ValueError('unstable pair (g,n) = ({}, {})'.format(g, n))

        return super().__classcall__(cls, g, markings, moduli, base_ring)

    def __init__(self, g, markings, moduli, base_ring):
        r"""
        INPUT:

        g : integer
          genus
        markings : tuple of distinct positive integers
          list of markings
        moduli : integer
          code for the moduli
        base_ring : ring
          base ring
        """
        Algebra.__init__(self, base_ring, category=Algebras(base_ring).Commutative().FiniteDimensional())
        self._g = g
        self._markings = markings
        self._n = len(markings)
        self._moduli = moduli

        # TODO: we should store a poset only for standard markings
        # (there are more 1's than 2's than 3's etc)
        self._poset = StableGraphPoset(g, markings)

    def construction(self):
        return StrataAlgebraFunctor(self._g, self._markings, self._moduli), self.base_ring()

    def _to_tautological_ring(self):
        r"""
        Return a :class:`~admcycles.tautological_ring.TautologicalRing`.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, 5)
            sage: S._to_tautological_ring()
            TautologicalRing(g=0, n=5, moduli='st') over Rational Field
        """
        from .tautological_ring import TautologicalRing
        return TautologicalRing(self._g, self._markings, self._moduli, self.base_ring())

    def _an_element_(self):
        return self.one()

    def _repr_(self):
        r"""
        TESTS::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S._repr_()
            "StrataAlgebra(g=2, n=1, moduli='st') over Rational Field"
        """
        if self._markings == tuple(range(1, self._n + 1)):
            return 'StrataAlgebra(g={}, n={}, moduli={!r}) over {}'.format(self._g, self._n, _moduli_to_str[self._moduli], self.base_ring())
        else:
            return 'StrataAlgebra(g={}, n={}, moduli={!r}) over {}'.format(self._g, self._markings, _moduli_to_str[self._moduli], self.base_ring())

    # NOTE: even though the category contains the axiom Commutative(), is_commutative is reimplemented in sage.rings.ring.Ring
    # see https://gitlab.com/modulispaces/admcycles/-/issues/70
    # see https://trac.sagemath.org/ticket/32810
    def is_commutative(self):
        return True

    def _element_constructor_graph(self, graph, mutable, check=True):
        polynomial = DecoratedGraphPolynomial({Exponent(): self.base_ring().one()}, mutable=True)
        return self._element_constructor_graph_polynomial(graph, polynomial, mutable, check)

    def _element_constructor_graph_exponent(self, graph, exponent, mutable, check=True):
        polynomial = DecoratedGraphPolynomial({exponent: self.base_ring().one()}, mutable=True)
        return self._element_constructor_graph_polynomial(graph, polynomial, mutable, check)

    def _element_constructor_graph_polynomial(self, graph, polynomial, mutable, check=True):
        t, relabel = self._poset.identify(graph)
        if any(i != j for i, j in enumerate(relabel)):
            polynomial.relabel_vertices(relabel, inplace=True)
        polynomial.set_immutable()
        terms = {t: polynomial}
        return self.element_class(self, terms, mutable)

    def _element_constructor_(self, arg, polynomial=None, mutable=False, check=True):
        if not arg:
            return self.zero
        elif isinstance(arg, StrataAlgebraElement):
            if polynomial is not None:
                raise ValueError
            R = arg.parent()
            if R._g != self._g or R._markings != self._markings:
                raise ValueError('incompatible moduli spaces')
            return self.element_class(self, arg._terms.copy(), mutable)
        elif isinstance(arg, DecoratedGraph):
            if polynomial is None:
                return self._element_constructor_graph(arg, mutable, check)
            elif isinstance(polynomial, Exponent):
                return self._element_constructor_graph_exponent(arg, polynomial, mutable, check)
            elif isinstance(polynomial, DecoratedGraphPolynomial):
                return self._element_constructor_graph_polynomial(arg, polynomial, mutable, check)
        else:
            raise NotImplementedError

    def socle_degree(self):
        r"""
        Return the socle degree of this strata algebra.

        The socle degree is the maximal degree whose corresponding graded
        component is non-empty. It is currently not implemented for the
        moduli of tree like curves.

        The formulas were computed in:

        - [GrVa01]_, [GrVa05]_ and [FaPa05]_ for compact type
        - [Lo95]_, [Fa99]_ and [FaPa00]_ for rational tail
        - [Lo95]_, [Io02]_ for smooth curves

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra

        We display below the socle degree for various `(g, n)` for the moduli of
        smooth curves, rational tails, compact types and stable curves::

            sage: for (g,n) in [(0,3), (0,4), (0, 5), (1,1), (1,2), (2,0), (2, 1)]:
            ....:     dims = []
            ....:     for moduli in ['sm', 'rt', 'ct', 'st']:
            ....:         R = StrataAlgebra(g, n, moduli=moduli)
            ....:         dims.append(R.socle_degree())
            ....:     print("g={} n={}: {}".format(g, n, " ".join(map(str, dims))))
            g=0 n=3: 0 0 0 0
            g=0 n=4: 0 1 1 1
            g=0 n=5: 0 2 2 2
            g=1 n=1: 0 0 0 1
            g=1 n=2: 0 1 1 2
            g=2 n=0: 0 0 1 3
            g=2 n=1: 1 1 2 4
        """
        return socle_degree(self._g, self._n, self._moduli)

    def num_edges_bound(self):
        r"""
        Return the maximum number of edges a stable graph can have.
        """
        return num_edges_bound(self._g, self._n, self._moduli)

    def stable_graphs(self, num_edges=None):
        r"""
        Iterate through the stable graphs in the support of this strata algebra.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, [1, 1, 2, 2])
            sage: list(S.stable_graphs(0))
            [DecoratedGraph([0], [[2, 2, 1, 1]], [])]
            sage: list(S.stable_graphs(1))
            [DecoratedGraph([0, 0], [[2, 1], [2, 1]], [(0, 1, 1)]),
             DecoratedGraph([0, 0], [[1, 1], [2, 2]], [(0, 1, 1)])]
            sage: list(S.stable_graphs(2))
            []
        """
        if num_edges is None:
            for num_edges in range(self.num_edges_bound() + 1):
                yield from self._poset[num_edges, self._moduli]
        else:
            if num_edges < 0 or num_edges > self.num_edges_bound():
                return
            yield from self._poset[num_edges, self._moduli]

    @cached_method
    def zero(self):
        r"""
        Return the zero element.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.zero()
            0
        """
        return self.element_class(self, {}, False)

    @cached_method
    def one(self):
        r"""
        Return the unit.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.one()
            1
        """
        exp = Exponent()
        terms = {0: DecoratedGraphPolynomial({exp: self.base_ring().one()})}
        return self.element_class(self, terms, False)

    def kappa(self, a, mutable=False):
        r"""
        Return the kappa class.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.kappa(1)
            (kappa_1)_0
        """
        terms = {0: kappa_monomial(0, a, self.base_ring())}
        return self.element_class(self, terms, mutable)

    def psi(self, i, mutable=False):
        r"""
        Return the psi class.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.psi(1)
            psi_leg(0,1)[(1)]
        """
        if not isinstance(i, numbers.Integral) or i not in self._markings:
            raise ValueError('invalid marking i={}'.format(i))
        i = int(i)
        terms = {0: psi_leg_monomial(0, i, base_ring=self.base_ring())}
        return self.element_class(self, terms, mutable)

    def kappa_monomials(self, d):
        r"""
        Return the tuple of kappa monomials of degree ``d``.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.kappa_monomials(0)
            (1,)
            sage: S.kappa_monomials(1)
            ((kappa_1)_0,)
            sage: S.kappa_monomials(2)
            ((kappa_2)_0, (kappa_1^2)_0)
            sage: S.kappa_monomials(3)
            ((kappa_3)_0, (kappa_1*kappa_2)_0, (kappa_1^3)_0)
        """
        return tuple(self._monomials(0, d, True, False))

    def psi_monomials(self, d):
        r"""
        Return the tuple of psi monomials of degree ``d``.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.psi_monomials(0)
            (1,)
            sage: S.psi_monomials(1)
            (psi_leg(0,1)[(1)],)
            sage: S.psi_monomials(2)
            (psi_leg(0,1)[(2)],)
            sage: S.psi_monomials(3)
            (psi_leg(0,1)[(3)],)
        """
        return tuple(self._monomials(0, d, False, True))

    def kappa_psi_monomials(self, d):
        r"""
        Iterator through kappa-psi monomials of degree ``d``.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.kappa_psi_monomials(0)
            (1,)
            sage: S.kappa_psi_monomials(1)
            (psi_leg(0,1)[(1)], (kappa_1)_0)
            sage: S.kappa_psi_monomials(2)
            (psi_leg(0,1)[(2)],
             (kappa_1)_0*psi_leg(0,1)[(1)],
             (kappa_2)_0, (kappa_1^2)_0)
            sage: S.kappa_psi_monomials(3)
            (psi_leg(0,1)[(3)],
             (kappa_1)_0*psi_leg(0,1)[(2)],
            (kappa_2)_0*psi_leg(0,1)[(1)],
            (kappa_1^2)_0*psi_leg(0,1)[(1)],
            (kappa_3)_0,
            (kappa_1*kappa_2)_0,
            (kappa_1^3)_0)
        """
        return tuple(self._monomials(0, d, True, True))

    def _monomials(self, t, d, with_kappa, with_psi):
        r"""
        Iterate through the decoration of the graph with index ``t`` in the
        poset with given degree ``d``.
        """
        one = self.base_ring().one()
        g = self._poset._graphs[t]
        for exp in exponents_mod_automorphism(g, d, d, with_kappa, with_psi, self._moduli):
            poly = DecoratedGraphPolynomial({exp: one}, mutable=False)
            terms = {t: poly}
            yield self.element_class(self, terms, False)

    def irreducible_boundary_divisor(self, mutable=False):
        r"""
        Return the irreducible boundary divisor.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.irreducible_boundary_divisor()
            Graph :      DecoratedGraph([1], [[1]], [(0, 0, 1)])
            Polynomial : 1
        """
        if self._g == 0:
            raise ValueError
        irr_bdry_graph = DecoratedGraph([self._g - 1], [self._markings], [(0, 0, 1)])
        return self._element_constructor_graph(irr_bdry_graph, mutable, False)

    def separable_boundary_divisor(self, g1, markings1, mutable=False):
        r"""
        Return a separable boundary divisor.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 3)
            sage: S.separable_boundary_divisor(1, (1,2))
            Graph :      DecoratedGraph([1, 1], [[2, 1], [3]], [(0, 1, 1)])
            Polynomial : 1
        """
        g2 = self._g - g1
        markings2 = list(self._markings)
        for i in markings1:
            markings2.remove(i)
        dg = DecoratedGraph([g1, g2], [markings1, markings2], [(0, 1, 1)])
        return self._element_constructor_graph(dg, mutable, False)

    @cached_method
    def gens(self, d=None):
        r"""
        Return the tuple of module free generators.

        INPUT:

        d: integer (optional)
        If provided, return generators in the given degree only.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 0)
            sage: len(S.gens(1))
            3

            sage: S = StrataAlgebra(1, [1, 1, 1])
            sage: [len(S.gens(d)) for d in range(S.socle_degree() + 1)]
            [1, 5, 20, 47]

        TESTS:

        Testing against A. Pixton code::

            sage: from admcycles.DR.graph import all_strata
            sage: from admcycles.moduli import get_moduli

            sage: test_cases = [(0, (1, 2, 3, 4), 1, 'st'),
            ....:               (0, (1, 1, 1, 2), 1, 'st'),
            ....:               (1, (1, 1), 1, 'rt'),
            ....:               (1, (1, 1), 1, 'ct'),
            ....:               (1, (1, 1), 1, 'st'),
            ....:               (1, (1, 1), 2, 'st'),
            ....:               (1, (1, 1), 3, 'st'),
            ....:               (1, (1, 1), 3, 'st'),
            ....:               (1, (1, 1, 1), 2, 'rt'),
            ....:               (1, (1, 1, 1), 2, 'ct'),
            ....:               (1, (1, 1, 1), 2, 'st'),
            ....:               (2, (1, 1, 2), 2, 'rt'),
            ....:               (2, (1, 1, 2), 2, 'ct'),
            ....:               (2, (1, 1, 2), 2, 'st'),
            ....:               (3, (), 1, 'rt'),
            ....:               (3, (), 2, 'ct'),
            ....:               (3, (), 2, 'st'),
            ....:               (3, (), 3, 'st')]
            sage: for (g, markings, d, mod) in test_cases:
            ....:     ans1 = all_strata(g, d, markings, get_moduli(mod, DRpy=True))
            ....:     ans2 = StrataAlgebra(g, markings, get_moduli(mod)).gens(d)
            ....:     assert len(ans1) == len(ans2), (g, markings, d, mod)
        """
        ans = []
        one = self.base_ring().one()
        if d is None:
            d = self.socle_degree()
        for num_edges in range(min(d, num_edges_bound(self._g, self._n, self._moduli)) + 1):
            self._poset._update(num_edges, self._moduli)
            for mod in range(self._moduli + 1):
                for t in self._poset._by_rank_and_moduli[num_edges][mod]:
                    g = self._poset._graphs[t]
                    for exp in exponents_mod_automorphism(g, d - num_edges, d - num_edges, moduli=self._moduli):
                        poly = DecoratedGraphPolynomial({exp: one}, mutable=False)
                        terms = {t: poly}
                        ans.append(self.element_class(self, terms, False))
        return tuple(ans)

    def ngens(self, d=None):
        r"""
        Return the number of generators.

        INPUT:

        d: integer (optional)
        If provided, return the number of generators in the given degree only.
        """
        return len(self.gens(d))


    def _multiply(self, i1, p1, i2, p2, mutable):
        r"""
        Return the result of multiplication of ``(t1, p1)`` with ``(t2, p2)``.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: from admcycles.decorated_graph import DecoratedGraph
            sage: from admcycles.decorated_graph_polynomial import psi_leg_exponent, psi_edge_exponent

        Test with (g, n) = (0, 5)::

            sage: S = StrataAlgebra(0, 5)

            sage: d1 = S.separable_boundary_divisor(0, (1, 2))
            sage: d1 * d1
            Graph :      DecoratedGraph([0, 0], [[2, 1], [5, 4, 3]], [(0, 1, 1)])
            Polynomial : -psi_edge(0,1)[(0,1)]

            sage: d2 = S.separable_boundary_divisor(0, (1, 2, 3))
            sage: d1 * d2
            Graph :      DecoratedGraph([0, 0, 0], [[2, 1], [3], [5, 4]], [(0, 1, 1), (1, 2, 1)])
            Polynomial : 1

            sage: S.psi(1) * S.separable_boundary_divisor(0, (1, 2))
            0

            sage: S.kappa(1) * S.separable_boundary_divisor(0, (1, 2))
            Graph :      DecoratedGraph([0, 0], [[2, 1], [5, 4, 3]], [(0, 1, 1)])
            Polynomial : (kappa_1)_1

        Test with (g, n) = (0, 6)::

            sage: S = StrataAlgebra(0, 6)
            sage: g1 = S.psi(1)
            sage: g2 = S(DecoratedGraph([0, 0], [[5, 4, 3, 1], [6, 2]], [(0, 1, 1)]), psi_leg_exponent(0, 1))
            sage: g1 * g2
            Graph :      DecoratedGraph([0, 0], [[5, 4, 3, 1], [6, 2]], [(0, 1, 1)])
            Polynomial : psi_leg(0,1)[(2)]

            sage: g1 = S(DecoratedGraph([0, 0], [[5, 4, 3, 2], [6, 1]], [(0, 1, 1)]))
            sage: g2 = S(DecoratedGraph([0, 0], [[5, 4, 3], [6, 2, 1]], [(0, 1, 1)]), psi_edge_exponent(1, 0))
            sage: g1 * g2 == g2 * g1 == 0
            True

            sage: g1 = S.separable_boundary_divisor(0, (6, 2, 1))
            sage: g2 = S.kappa([2])
            sage: g1 * g2
            Graph :      DecoratedGraph([0, 0], [[5, 4, 3], [6, 2, 1]], [(0, 1, 1)])
            Polynomial : 2*(kappa_1)_0*(kappa_1)_1
        """
        g1 = self._poset._graphs[i1]
        g2 = self._poset._graphs[i2]
        if i1 == i2 == 0:
            # just kappa-psi polynomials
            p = p1.multiply(p2, g1, self._moduli, self.base_ring())
            return {0: p} if p else {}

        # TODO: we can cut the search a lot by taking care at p1 and p2
        #       In particular, we could pre-compute a bound on the maximum
        #       number of edges
        d1 = p1.min_degree()
        d2 = p2.min_degree()
        rmax = self.socle_degree() - d1 - d2
        self._poset._update(rmax, self._moduli)
        data = {}
        for (i, g, common_degenerations) in self._poset._generic_common_degenerations(i1, i2, rmax, self._moduli, True, True):
            assert self._poset._graphs[i] is g
            q = DecoratedGraphPolynomial({}, True)
            for (m1, m2), orbit_size in common_degenerations:
                common_degeneration = GenericCommonDegeneration(self, m1, m2, orbit_size)
                q += common_degeneration.polynomial_pullback_and_multiply(p1, p2)
            if q:
                if i in data:
                    data[i] += q
                    if not data[i]:
                        del data[i]
                else:
                    data[i] = q
        return data


class StrataAlgebraFunctor(ConstructionFunctor):
    r"""
    Construction functor for the strata algebra.

    This class is the way to implement the "promotion of base ring" (see below in the examples).

    EXAMPLES::

        sage: from admcycles.strata_algebra import StrataAlgebra, StrataAlgebraFunctor
        sage: F = StrataAlgebraFunctor(1, (1,), 'st')
        sage: F(QQ)
        StrataAlgebra(g=1, n=1, moduli='st') over Rational Field

        sage: x = polygen(QQ, 'x')
        sage: (x**2 + 2) * StrataAlgebra(1, 1).gens(1)[0]
        (x^2 + 2)*psi_leg(0,1)[(1)]
    """
    rank = 10

    def __init__(self, g, markings, moduli):
        Functor.__init__(self, _CommutativeRings, _CommutativeRings)
        self.g = g
        self.markings = markings
        self.moduli = moduli

    def _repr_(self):
        return 'StrataAlgebraFunctor(g={}, n={}, moduli={!r})'.format(
            self.g, self.markings, _moduli_to_str[self.moduli])

    def _apply_functor(self, R):
        return StrataAlgebra(self.g, self.markings, self.moduli, base_ring=R)

    def merge(self, other):
        r"""
        Return the merge of two strata algebra functors.
        """
        if isinstance(other, StrataAlgebraFunctor) and \
                self.g == other.g and \
                self.markings == other.markings:
            return StrataAlgebraFunctor(self.g, self.markings, min(self.moduli, other.moduli))

    def __eq__(self, other):
        return isinstance(other, StrataAlgebraFunctor) and \
            self.g == other.g and \
            self.markings == other.markings and \
            self.moduli == other.moduli

    def __ne__(self, other):
        return not (self == other)

    __hash__ = ConstructionFunctor.__hash__
