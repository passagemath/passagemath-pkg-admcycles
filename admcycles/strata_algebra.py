# -*- coding: utf-8 -*-
r"""
The strata algebra.
"""

import numbers

from sage.misc.cachefunc import cached_method

from sage.categories.functor import Functor
from sage.categories.pushout import ConstructionFunctor
from sage.categories.algebras import Algebras

from sage.structure.unique_representation import UniqueRepresentation
from sage.structure.element import ModuleElement

from sage.categories.rings import Rings

from sage.rings.ring import Algebra
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ

from .moduli import get_moduli, _moduli_to_str, num_edges_bound, socle_degree
from .decorated_graph import DecoratedGraph
from .decorated_graph_polynomial import VectorPartition, Exponent, DecoratedGraphPolynomial, exponents_mod_automorphism, psi_leg_monomial, kappa_monomial
from .stable_graph_poset import StableGraphPoset
from .symmetric_functions import dict_add_inplace

_CommutativeRings = Rings().Commutative()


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

    def copy(self, mutable=None):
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
        lines = ['Graph (id={}): {}\nDecoratedGraphPolynomial: {}'.format(t, P._poset._graphs[t], poly) for t, poly in self._terms.items()]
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
        new_terms = {t: poly.copy() for t, poly in self._terms.items()}
        for t, term in other._terms.items():
            if t in new_terms:
                new_terms[t] += term
            else:
                new_terms[t] = term

        mutable = self._mutable or other._mutable
        R = self.parent()
        return R.element_class(R, new_terms, mutable)

    def _mul_(self, other):
        r"""
        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(0, 5)
            sage: gens1 = S.gens(1)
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
            raise ValueError('too many arguments for TautologicalRing: {}'.format(args))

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

    def _element_constructor_graph_exponent(self, graph, exponent, mutable, check=True):
        if exponent is None:
            exponent = Exponent()
        polynomial = DecoratedGraphPolynomial({exponent: self.base_ring().one()}, mutable=True)
        t, relabel = self._poset.identify(graph)
        if any(i != j for i, j in enumerate(relabel)):
            polynomial.relabel_vertices(relabel, inplace=True)
        polynomial.set_immutable()
        terms = {t: polynomial}
        return self.element_class(self, terms, mutable)

    def _element_constructor_(self, arg, exponent=None, mutable=False, check=True):
        if not arg:
            return self.zero
        elif isinstance(arg, StrataAlgebraElement):
            if exponent is not None:
                raise ValueError
            R = arg.parent()
            if R._g != self._g or R._markings != self._markings:
                raise ValueError('incompatible moduli spaces')
            return self.element_class(self, arg._terms.copy(), mutable)
        elif isinstance(arg, DecoratedGraph):
            if exponent is None:
                exponent = Exponent()
            elif not isinstance(exponent, Exponent):
                raise ValueError
            return self._element_constructor_graph_exponent(arg, exponent, mutable, check)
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
        t = 0  # index of the trivial graph in the poset
        exp = Exponent()
        terms = {t: DecoratedGraphPolynomial({exp: self.base_ring().one()})}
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
            psi_leg(0,1)[(1)^1]
        """
        terms = {0: self.psi_leg_monomial(0, i, base_ring=self.base_ring())}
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
            (psi_leg(0,1)[(1)^1],)
            sage: S.psi_monomials(2)
            (psi_leg(0,1)[(2)^1],)
            sage: S.psi_monomials(3)
            (psi_leg(0,1)[(3)^1],)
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
            (psi_leg(0,1)[(1)^1], (kappa_1)_0)
            sage: S.kappa_psi_monomials(2)
            (psi_leg(0,1)[(2)^1],
             (kappa_1)_0*psi_leg(0,1)[(1)^1],
             (kappa_2)_0,
             (kappa_1^2)_0)
            sage: S.kappa_psi_monomials(3)
            (psi_leg(0,1)[(3)^1],
             (kappa_1)_0*psi_leg(0,1)[(2)^1],
             (kappa_2)_0*psi_leg(0,1)[(1)^1],
             (kappa_1^2)_0*psi_leg(0,1)[(1)^1],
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
            Graph (id=2): DecoratedGraph([1], [[1]], [(0, 0, 1)])
            DecoratedGraphPolynomial: 1
        """
        if self._g == 0:
            raise ValueError
        irr_bdry_graph = DecoratedGraph([self._g - 1], [self._markings], [(0, 0, 1)])
        return self._element_constructor_graph_exponent(irr_bdry_graph, None, mutable, False)

    def separable_boundary_divisor(self, g1, markings1, g2, markings2, mutable=False):
        r"""
        Return a separable boundary divisor.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 3)
            sage: S.separable_boundary_divisor(1, (1,2), 1, (3,))
            Graph (id=5): DecoratedGraph([1, 1], [[2, 1], [3]], [(0, 1, 1)])
            DecoratedGraphPolynomial: 1
        """
        if g1 + g2 != self._g:
            raise ValueError
        dg = DecoratedGraph([g1, g2], [markings1, markings2], [(0, 1, 1)])
        return self._element_constructor_graph_exponent(dg, None, mutable, False)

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
        """
        print('_multiply')
        g1 = self._poset._graphs[i1]
        g2 = self._poset._graphs[i2]
        print('  i1={} g1={}'.format(i1, g1))
        print('  p1={}'.format(p1))
        print('  i2={} g2={}'.format(i2, g2))
        print('  p2={}'.format(p2))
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
        for (i, g, pairs) in self._poset._generic_common_degenerations(i1, i2, rmax, self._moduli, True):
            print('    common degeneration i={} g={}'.format(i, g))
            q = DecoratedGraphPolynomial({}, True)
            for m1, m2 in pairs:
                # the multiplication is happening on the common intersection
                # while on the parts covered by either g1 or g2 alone we
                # just have q1 or q2
                # the result is something like
                # (q1' * q2') + (q1'' * 1) + (1 * q2'')
                # where q1 = q1' + q1''
                # where q2 = q2' + q2''
                g12 = generic_image_intersection(m1, m2)
                q1 = p1.pullback(m1, self._moduli)
                q2 = p2.pullback(m2, self._moduli)

                q1.multiply(q2, g12, self._moduli, self.base_ring())
                q = monomial_restricted_product()
                print('m1')
                print('q1 = {}'.format(q1))
                print(m1)
                print('m2')
                print('q2 = {}'.format(q2))
                print(m2)
                q = q.multiply(q, excess_polynomial(m1, m2, self.base_ring()), self._moduli, self.base_ring())

            q.set_immutable()
            print('    got q={}'.format(q))
            if q:
                data[i] = q
        return data


# WARNING: empty products give 1
def generic_image_intersection(mor1, mor2):
    r"""
    Build the subgraph of the domain obtained by intersecting the preimage
    of g1 and g2 in the common graph g.
    """
    g = mor1.domain()
    if mor2.domain() != g:
        raise ValueError('distinct domains')
    mult1 = mor1.covered_edges()
    mult2 = mor2.covered_edges()
    edges = []
    for (u, v, m) in g.edges():
        uv = (u, v)
        m1 = mult1.get(uv, 0)
        m2 = mult2.get(uv, 0)
        mult = m1 + m2 - m
        assert mult >= 0
        if mult:
            edges.append((u, v, mult))
    return DecoratedGraph(g._genera, g._markings, edges)

def excess_polynomial(mor1, mor2, base_ring):
    r"""
    Return the excess polynomial of the pair of morphisms ``(mor1, mor2)``.
    """
    poly = one_polynomial(base_ring)

    # compute the excess polynomial (determined by edges that are covered by both self and other)
    if mor1.domain() != mor2.domain():
        raise ValueError
    covered_edges1 = mor1.covered_edges()
    covered_edges2 = mor2.covered_edges()
    for uv1, m1 in covered_edges1.items():
        if uv1 not in covered_edges2:
            continue
        m2 = covered_edges2[uv1]
        # this is wrong!!
        poly *= (- (psi_edge_monomial(uv1[0], uv1[1]) + psi_edge_monomial(uv1[1], uv1[0]))) ** min(m1, m2)

    return excesspoly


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
        (x^2 + 2)*psi_leg(0,1)[(1)^1]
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
