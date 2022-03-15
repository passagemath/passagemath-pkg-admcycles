from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra

class ChiodoFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    def trace_on_basis(self, a):
        R = self.base_ring()
        if a == 0:
            return R.one() / self._dim
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        return B[(a + b)]

    def counit_on_basis(self, a):
        pass

    def coproduct_on_basis(self, a):
        pass

    def unit(self):
        return self.vector_space()([1] * self._r)


