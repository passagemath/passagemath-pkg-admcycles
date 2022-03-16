from .combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra
from sage.rings.rational_field import QQ
from sage.arith.srange import srange
from sage.rings.finite_rings.integer_mod_ring import Zmod

class GwProjectiveLineAlgebra(CombinatorialFrobeniusAlgebra):
    r"""
    The Gromov-Witten theory of the projective line P1 Frobenius algebra 
    The chosen basis is the flat one wrt the bilinear form eta.
    """
    def __init__(self,  prefix='GW_P1'):
        R = Zmod(2)
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=R,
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
        else
            return R.zero()

    def product_on_basis(self, a, b):
         r"""
        Returns the product on the basis elements.
        """
        B = self.basis()
        if a+b < 2:
            return B[(a + b)]
        else:
            return B[0]

    def one(self):
         r"""
        Returns the unit.
        """
        return self.basis()[0]