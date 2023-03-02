r"""
Shifted Witten Frobenius algebras

This module contains three shifts of the Witten r-spin Frobenius algebra (where
`r` is the dimension parameter).

- :class:`Witten0FrobeniusAlgebra` [PPZ15]_ (page 6)
- :class:`Witten1FrobeniusAlgebra` shifted along Witten r-spin along `(0,..,0,r)` [PPZ15]_ (pages 24-25)
- :class:`Witten2FrobeniusAlgebra` shifted along `(0,r,0,...,0)` [PPZ15]_ (page 46)

EXAMPLES::

    sage: from admcycles import frobenius_algebras
    sage: frobenius_algebras.Witten0(4)
    Witten algebra of dimension 3
    sage: frobenius_algebras.Witten1(4)
    Witten algebra shifted along v_{1} of dimension 3
    sage: frobenius_algebras.Witten2(4)
    Witten algebra shifted along v_{r-1} of dimension 3
"""
from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod


class Witten0FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Witten Frobenius algebra

    See [PPZ15]_ page 6 for its definition. The chosen basis is the flat
    one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: W0 = frobenius_algebras.Witten0(4)
        sage: W0
        Witten algebra of dimension 3
        sage: W0.is_semisimple()
        False

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: W0 = frobenius_algebras.Witten0(4)
        sage: TestSuite(W0).run()
    """

    def __init__(self, r, prefix='W0'):
        if r <= 1:
            raise ValueError('r must be greater than one')
        R = tuple(range(r - 1))
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Witten algebra of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        R = self.base_ring()
        if a == self.dimension() - 1:
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        if a + b < self.dimension():
            return B[a + b]
        else:
            return self.zero()

    def one(self):
        r"""
        Return the unit in this algebra.
        """
        return self.basis()[0]


class Witten1FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Witten (shift along v1) Frobenius algebra [[PPZ]](https://arxiv.org/pdf/1607.00978.pdf) p.46.
    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: W1 = frobenius_algebras.Witten1(4)
        sage: W1
        Witten algebra shifted along v_{1} of dimension 3

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: W1 = frobenius_algebras.Witten1(4)
        sage: TestSuite(W1).run()
    """

    def __init__(self, r, prefix='W1'):
        if r <= 1:
            raise ValueError('r must be greater than one')
        R = Zmod(r - 1)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Witten algebra shifted along v_{{1}} of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        """
        Return the trace on the element of the basis indexed by ``a``.
        """
        R = self.base_ring()
        if a == self.dimension() - 1:
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        return B[a + b]

    def one(self):
        r"""
        Return the unit in this algebra.
        """
        return self.basis().list()[0]


class Witten2FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Witten (shift along v_{r-1}) Frobenius algebra [[PPZ]](https://arxiv.org/pdf/1607.00978.pdf) p.24.
    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: W2 = frobenius_algebras.Witten2(4)
        sage: W2
        Witten algebra shifted along v_{r-1} of dimension 3

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: W2 = frobenius_algebras.Witten2(4)
        sage: TestSuite(W2).run()
    """

    def __init__(self, r, prefix='W2'):
        if r <= 1:
            raise ValueError('r must be greater than one')
        R = tuple(range(r - 1))
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Witten algebra shifted along v_{{r-1}} of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        R = self.base_ring()
        if a == self.dimension() - 1:
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        if a + b <= self.dimension() - 1:
            return B[a + b]
        else:
            return sum(B[a + b - 2 * k] for k in srange(max(0, a + b - self.dimension() + 1), min(a, b) + 1))

    def one(self):
        r"""
        Return the unit in this algebra.
        """
        return self.basis().list()[0]
