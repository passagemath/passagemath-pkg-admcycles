r"""
Frobenius algebra built from a basis.

This file is intended to move to sage source code.
"""

from admcycles.categories.frobenius_algebras import FrobeniusAlgebras
from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.abstract_method import abstract_method


class CombinatorialFrobeniusAlgebra(CombinatorialFreeModule):
    def __init__(self, base_ring, basis_keys=None, category=None, **kwds):
        if category is None:
            category = FrobeniusAlgebras(base_ring).Commutative().WithBasis()
        else:
            raise NotImplementedError
        CombinatorialFreeModule.__init__(self, 
                                         base_ring,
                                         basis_keys=basis_keys,
                                         category=category,
                                         **kwds)

    def _repr_(self):
        return 'Combinatorial Frobenius algebra of dimension {}'.format(self._dim)

    @abstract_method
    def product_on_basis(self, a, b):
        raise NotImplementedError

    @abstract_method
    def trace_on_basis(self, a):
        raise NotImplementedError

    def coproduct_on_basis(self, a):
        r"""
        Return the Frobenius form evaluated at ``(a,b)``.
        """
        pass

    def frobenius_form_on_basis(self, a, b):
        r"""
        Return the Frobenius form evaluated at ``(a,b)``.
        """
        return self.trace(self.product_on_basis(a, b))

    def trace(self, x):
        r"""
        Return the trace of ``x``.
        """
        x = self.coerce(x)
        return sum(coeff * self.trace_on_basis(key) for (key, coeff) in x.monomial_coefficients(copy=False).items())
