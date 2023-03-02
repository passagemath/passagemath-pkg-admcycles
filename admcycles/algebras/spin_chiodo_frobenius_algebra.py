r"""
This module implements the spin Chiodo Frobenius algebra.

See [GKL]_.
"""

from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod


class SpinChiodoFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    Spin Chiodo for even r.

    See [GKL]_ (page 38)
    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: SC = frobenius_algebras.SpinChiodo(4)
        sage: SC
        Spin Chiodo of dimension 1, the dimension must be even

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: TestSuite(frobenius_algebras.SpinChiodo(4)).run()
    """

    def __init__(self, r, base_ring=QQ, prefix='SC'):
        if r % 2 == 1 or r <= 0:
            raise ValueError('r must be positive and even')
        s = (r / 2)
        R = Zmod(s - 1)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Spin Chiodo of dimension {}, the dimension must be even'.format(self.dimension())

    def trace_on_basis(self, a):
        R = self.base_ring()
        if a == (self.dimension() - 1):
            return R.one() / (4 * self.dimension())
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        if a + b <= (self.dimension() - 1):
            return B[(a + b)]
        else:
            return B[(a + b - self.dimension())]

    def one(self):
        return self.basis()[0]
