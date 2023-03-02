from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod


class ThetadeformedFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Theta deformed Frobenius algebra [[CGG]] p. ... 
    The chosen basis is the flat one wrt the bilinear form eta.
    """

    def __init__(self, r, epsilon, prefix='Theta_epsilon'):
        if r <= 1:
            raise ValueError('r must be greater than one')
        R = tuple(range(1, r))
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)
        self._epsilon = epsilon

    def _repr_(self):
        return 'Theta deformed of dimension {}'.format(self.dimension())

    def trace_on_basis(self, a):
        R = self.base_ring()
        if r == 2:
            return epsilon**(-4) * R.one()
        elif a == 2:
            return epsilon**(-(r + 2) / (r - 1)) * R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        if r == 2:
            return B[(1)]
        else:
            if a + b < self.dimension():
                return B[(a + b + 1)]
            if a + b < 2 * self.dimension() and a + b >= self.dimension():
                return B[(a + b + 1 - self.dimension())]
            else:
                return B[(1)]

    def one(self):
        if r == 2:
            return self.basis()[1]
        else:
            return self.basis()[self.dimension() - 1]
