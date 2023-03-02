r"""
Quantum cohomology related Frobenius algebras

See [DuZh98]_ for the definition.

The below is work in progress, and does not work as of yet.
"""
from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod


class QuantumCohomologyP12FrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The (orbifold) Quantum Cohomology of the projective line with 2 orbifold points of weights 1 and 2.

    The chosen basis is the flat one wrt the bilinear form eta.

    EXAMPLES::

        sage: from admcycles import frobenius_algebras # not tested
        sage: A = frobenius_algebras.QuantumCohomologyP12() # not tested
        sage: A.trace(A.an_element() * A.an_element()) # not tested
        14 # not tested

    TESTS::

        sage: from admcycles import frobenius_algebras # not tested
        sage: TestSuite(frobenius_algebras.QuantumCohomologyP12()).run() # not tested
    """

    def __init__(self, prefix='QCohP12'):
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=(0, 1, 2),
                                               prefix=prefix)

    def _repr_(self):
        return 'Quantum Cohomology of the projective line orbifold P1(1,2)'

    def trace_on_basis(self, a):
        r"""
        The value of the trace on basis indices.
        """
        R = self.base_ring()
        if a == 2:
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        r"""
        Return the quantum product on the basis.
        """
        B = self.basis()
        if a == b == 1:
            return B[2] / 2
        elif a == b == 2:
            return 2 * B[1]
        else:
            return B[a + b]

    def one(self):
        r"""
        Return the unit.
        """
        return self.basis()[0]
