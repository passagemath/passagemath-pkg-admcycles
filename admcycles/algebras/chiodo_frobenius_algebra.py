r"""
Chiodo Frobenius algebras

The Chiodo Frobenius algebra is determined by two parameters : the dimension
``r`` and a shift ``s``. See [LPSZ]_ page 7.
"""
from sage.structure.unique_representation import UniqueRepresentation
from sage.rings.rational_field import QQ
from sage.rings.finite_rings.integer_mod_ring import Zmod

from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra

class ChiodoFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Chiodo Frobenius algebra.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras
        sage: V = frobenius_algebras.Chiodo(4)
        sage: V
        Chiodo Frobenius Algebra r=4 s=0
        sage: v0, v1, v2, v3 = V.basis()
        sage: (v0 + 2 * v1 - 3 * v2) * (v2 - v1)
        -3*V[0] - V[1] - V[2] + 5*V[3]

    TESTS::

        sage: from admcycles import frobenius_algebras
        sage: TestSuite(frobenius_algebras.Chiodo(1)).run()
        sage: TestSuite(frobenius_algebras.Chiodo(2, 0)).run()
        sage: TestSuite(frobenius_algebras.Chiodo(2, 1)).run()
        sage: TestSuite(frobenius_algebras.Chiodo(3, 0)).run()
        sage: TestSuite(frobenius_algebras.Chiodo(3, 1)).run()
        sage: TestSuite(frobenius_algebras.Chiodo(3, 2)).run()
    """
    def __init__(self, r, s=0, base_ring=QQ, prefix='V'):
        R = Zmod(r)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=base_ring,
                                               basis_keys=R,
                                               prefix=prefix)
        self._s = R(s)

    def change_ring(self, base_ring):
        return ChiodoFrobeniusAlgebra(self.dimension(), self._s, base_ring, self.prefix())

    def _repr_(self):
        return 'Chiodo Frobenius Algebra r={} s={}'.format(self.dimension(), self._s)

    def trace_on_basis(self, a):
        r"""
        The value of the trace on basis indices.

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: V = frobenius_algebras.Chiodo(3, 2)
            sage: a, b, c = V._indices
            sage: V.trace_on_basis(a)
            1/3
            sage: V.trace_on_basis(b)
            0
            sage: V.trace_on_basis(c)
            0
        """
        R = self.base_ring()
        if a == 0:
            return R.one() / self.dimension()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        B = self.basis()
        return B[(a + b - self._s)]

    def one(self):
        r"""
        Returns the unit

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: V = frobenius_algebras.Chiodo(4)
            sage: V.one()
            V[0]
            sage: v0, v1, v2, v3 = V.basis()
            sage: v = (v0 - 2*v1 + v3)
            sage: V.one() * v == v * V.one() == v
            True
        """
        return list(self.basis())[self._s]
