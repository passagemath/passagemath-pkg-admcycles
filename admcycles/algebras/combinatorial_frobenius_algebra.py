r"""
Frobenius algebra built from a basis.

This file is intended to move to sage source code.
"""

class CombinatorialFrobeniusAlgebra(CombinatorialFreeModule):
    def __init__(self, base_ring, dim):
        self._dim = dim
        Parent.__init__(self, base=base_ring, category=Algebras(QQ).Commutative())

    def _repr_(self):
        return 'Combinatorial Frobenius algebra of dimension {}'.format(self._dim)

    def vector_space(self):
        return QQ**self._r

    def eta_on_basis(self, a, b):
        # non-degenerate symmetric bilinear form
        return ((a + b) % self._r == 0) / self._r

    def product_on_basis(self, a, b):
        V = self.vector_space()
        v = [0] * self._r
        v[(a + b) % self._r] = 1
        return self.vector_space()(v)

    def eta(self, u, v):
        u = self.vector_space()(u)
        v = self.vector_space()(v)
        return sum(self.eta_on_basis(a, b) * u[a] * v[b] for a in range(self._r) for b in range(self._r))

    def unit(self):
        return self.vector_space()([1] * self._r)
