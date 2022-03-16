from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.rings.finite_rings.integer_mod_ring import Zmod


class TrivialFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The trivial Frobenius Algebra

    EXAMPLES::

        sage: from admcycles.algebras.trivial_frobenius_algebra import TrivialFrobeniusAlgebra
        sage: A1 = TrivialFrobeniusAlgebra()
        sage: A1
        Trivial Frobenius Algebra of dimension 1

    TESTS::

        sage: from admcycles.algebras.trivial_frobenius_algebra import TrivialFrobeniusAlgebra
        sage: TestSuite(TrivialFrobeniusAlgebra()).run()
    """
    def __init__(self, prefix='A1'):
        R = Zmod(1)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
                                               prefix=prefix)

    def _repr_(self):
        return 'Trivial Frobenius Algebra of dimension 1'

    def trace_on_basis(self, a):
        return self.base_ring().one()

    def product_on_basis(self, a, b):
        return self.basis()[0]

    def one(self):
        return self.basis()[0]