# -*- coding: utf-8 -*-
r"""
The strata algebra.
"""

import numbers

from sage.misc.cachefunc import cached_method

from sage.categories.algebras import Algebras

from sage.structure.unique_representation import UniqueRepresentation
from sage.structure.element import ModuleElement

from sage.categories.rings import Rings

from sage.rings.ring import Algebra
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ

from .moduli import get_moduli, _moduli_to_str
from .decorated_graph import DecoratedGraph
from .decorated_graph_polynomial import ETuple, VectorPartition, Exponent, DecoratedGraphPolynomial, exponents_mod_automorphism
from .stable_graph_poset import StableGraphPoset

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

    def _check(self):
        for t, p in self._terms.items():
            if not isinstance(t, int):
                raise ValueError
            if not isinstance(p, DecoratedGraphPolynomial):
                raise ValueError
            if p._mutable:
                raise ValueError('mutable polynomial')

            # TODO:
            # - test that keys are indeed in the corresponding poset
            # - test that polynomials fits on the graph and do not vanish
            #   (in particular the kappa ETuple should be set to the correct length)
            # - test base ring
            # - test vanishing wrt parent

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
        R = self.parent()
        if not self._terms:
            return '0'
        if len(self._terms) == 1 and list(self._terms.keys()) == [0]:
            return str(self._terms[0])
        lines = ['Graph (id={}): {}\nDecoratedGraphPolynomial: {}'.format(t, R._poset._graphs[t], poly) for t, poly in self._terms.items()]
        return '\n\n'.join(lines)

    def _add_(self, other):
        if not other._terms:
            return self.copy()
        if not self._terms:
            return other.copy()
        if len(self._terms) < len(other._terms):
            self, other = other, self
        new_terms = {g: poly.copy() for g, poly in self._terms.items()}
        for g, term in other._terms.items():
            if g in new_terms:
                new_terms[g] += term
            else:
                new_terms[g] = term

        mutable = self._mutable or other._mutable
        R = self.parent()
        return R.element_class(R, new_terms, mutable)


# NOTE: this is not quite the strata algebra as we set some terms to zero
# (when the degree is beyond the socle degree)
class StrataAlgebra(UniqueRepresentation, Algebra):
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
            if any(markings[i] == markings[i + 1] for i in range(n - 1)):
                raise ValueError('repeated marking')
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

        # TODO: we should store a single poset for all possible moduli
        self._poset = StableGraphPoset(g, markings)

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
        Return the unit element.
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
        t = 0  # index of the trivial graph in the poset
        exp = Exponent(kappa={0: ETuple({int(a) - 1: 1},
                                        length=3 * int(self._g) - 3 + int(self._n))})
        terms = {t: DecoratedGraphPolynomial({exp: self.base_ring().one()})}
        return self.element_class(self, terms, mutable)

    def psi(self, i, mutable=False):
        r"""
        Return the psi class.

        EXAMPLES::

            sage: from admcycles.strata_algebra import StrataAlgebra
            sage: S = StrataAlgebra(2, 1)
            sage: S.psi(1)
            mpsi_leg(0,1)[(1)^1]
        """
        t = 0  # index of the trivial graph in the poset
        exp = Exponent(psi_leg={(0, i): VectorPartition('(1)')})
        terms = {t: DecoratedGraphPolynomial({exp: self.base_ring().one()})}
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
            (mpsi_leg(0,1)[(1)^1],)
            sage: S.psi_monomials(2)
            (mpsi_leg(0,1)[(2)^1],)
            sage: S.psi_monomials(3)
            (mpsi_leg(0,1)[(3)^1],)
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
            (mpsi_leg(0,1)[(1)^1], (kappa_1)_0)
            sage: S.kappa_psi_monomials(2)
            (mpsi_leg(0,1)[(2)^1],
             (kappa_1)_0*mpsi_leg(0,1)[(1)^1],
             (kappa_2)_0,
             (kappa_1^2)_0)
            sage: S.kappa_psi_monomials(3)
            (mpsi_leg(0,1)[(3)^1],
             (kappa_1)_0*mpsi_leg(0,1)[(2)^1],
             (kappa_2)_0*mpsi_leg(0,1)[(1)^1],
             (kappa_1^2)_0*mpsi_leg(0,1)[(1)^1],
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
            5
        """
        ans = []
        one = self.base_ring().one()
        for num_edges in range(d + 1):
            self._poset._update(num_edges, self._moduli)
            for mod in range(self._moduli + 1):
                for t in self._poset._by_rank_and_moduli[num_edges][mod]:
                    g = self._poset._graphs[t]
                    for exp in exponents_mod_automorphism(g, d, d, moduli=self._moduli):
                        poly = DecoratedGraphPolynomial({exp: one}, mutable=False)
                        terms = {t: poly}
                        ans.append(self.element_class(self, terms, False))
        return tuple(ans)

    def ngens(self, d=None):
        r"""
        Return the number of generators.
        """
        return len(self.gens(d))
