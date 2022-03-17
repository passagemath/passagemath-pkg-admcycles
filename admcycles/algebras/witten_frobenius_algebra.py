r"""
Shifted Witten Frobenius algebras
"""
from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod

class Witten1FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Witten (shift along v1) Frobenius algebra [[PPZ]](https://arxiv.org/pdf/1607.00978.pdf) p.46.
    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: W = frobenius_algebras.Witten1(4)
        sage: W
        Witten shifted along v_{1} of dimension 3

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: W = frobenius_algebras.Witten1(4)
        sage: TestSuite(W).run()
    """
    def __init__(self, r, prefix='W1'):
        R = Zmod(r-1)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Witten shifted along v_{{1}} of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        """
        eta(u,v) = trace(u * v)

        trace(u) = eta(u,1) = eta(1,u)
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
        return self.basis().list()[0]


class Witten2FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Witten (shift along v_{r-1}) Frobenius algebra [[PPZ]](https://arxiv.org/pdf/1607.00978.pdf) p.24.
    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles.algebras.witten_frobenius_algebra import Witten2FrobeniusAlgebra
        sage: W = Witten2FrobeniusAlgebra(4)
        sage: W
        Witten shifted along v_{r-1} of dimension 3

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: W = frobenius_algebras.Witten2(4)
        sage: TestSuite(W).run()
    """
    def __init__(self, r, prefix='W2'):
        R = Zmod(r-1)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Witten shifted along v_{{r-1}} of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        R = self.base_ring()
        if a == (self.dimension() - 1):
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        if a+b <= (self.dimension() - 1):
            return B[(a + b)]
        else:
            return sum(B[(a + b - 2*k)] for k in srange(max(0,a+b - self.dimension() + 1), min(a,b)+1))

    def one(self):
        return self.basis().list()[0]