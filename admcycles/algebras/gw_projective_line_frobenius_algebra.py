r"""
Frobenius algebra fr the Gromov-Witten theory of the projective line
"""
from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod


class GWProjectiveLineFrobeniusAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Gromov-Witten theory of the projective line P1 Frobenius algebra

    The chosen basis is the flat one wrt the bilinear form eta. See also [DOSS14]_.

    TESTS::

        sage: from admcycles import frobenius_algebras
    """

    def __init__(self, prefix='GW_P1'):
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=(0, 1),
                                               prefix=prefix)

    def _repr_(self):
        return 'Gromov-Witten theory of the projective line P1'

    def trace_on_basis(self, a):
        r"""
        The value of the trace on basis indices.
        """
        R = self.base_ring()
        if a == 1:
            return R.one()
        else:
            return R.zero()

    def product_on_basis(self, a, b):
        r"""
        Returns the quantum product on the basis.
        """
        B = self.basis()
        if a + b < 2:
            return B[(a + b) % 2]
        else:
            return B[0]

    def one(self):
        r"""
        Returns the unit.
        """
        return self.basis()[0]
