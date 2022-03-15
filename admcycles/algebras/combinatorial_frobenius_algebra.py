r"""
Frobenius algebra built from a basis.

This file is intended to move to sage source code.
"""

from admcycles.categories.frobenius_algebras import CommutativeFrobeniusAlgebras
from sage.categories.algebras_with_basis import AlgebrasWithBasis
from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.abstract_method import abstract_method

class CombinatorialFrobeniusAlgebra(CombinatorialFreeModule):
    def __init__(self, base_ring, basis_keys=None, category=None, prefix=None, names=None, **keywords):
        category = Bialgebras(base_ring).or_subcategry(categry)
        CombinatorialFreeModule.__init__(self, base_ring, basis_keys, category, prefix, names, **keywords)

    def _repr_(self):
        return 'Combinatorial Frobenius algebra of dimension {}'.format(self._dim)

    @abstract_method
    def product_on_basis(self, a, b):
        raise NotImplementedError

    @abstract_method
    def trace_on_basis(self, a):
        raise NotImplementedError

    def trace(self, x):
        r"""
        Return the trace of ``x``.
        """
        return sum(coeff * self.trace_on_basis(key) for key, coeff in self.monomial_coefficients(copy=False))

    def frobenius_form(self, x, y):
        r"""
        Return the Frobenius form of ``x`` and ``y``.
        """
        return self.trace(x * y)

