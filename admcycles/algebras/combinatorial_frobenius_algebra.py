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

    # NOTE: what is the purpose of this function?
    # NOTE: Why is it called product_tensor and not tensor_product?
    def product_tensor_on_basis(self, a, b, c):
        r"""
        Return the coefficent of the basis vector ``v_c`` of the Frobenius form evaluated at ``(v_a,v_b)``.
        """
        prod = self.product_on_basis(a,b).monomial_coefficients()
        if (prod.get(c) == None):
            return 0
        else:
            return prod.get(c)

    def coproduct_on_basis(self, a):
        r"""
        Return the Frobenius form evaluated at ``(a,b)``.
        """
        I = list(self._indices)
        B = self.basis()
        return sum(sum(self.product_on_basis(a, m)[b] * self.frobenius_coform_on_basis(m, c) for m in I) * B[b].tensor(B[c]) for b in I for c in I)

    def frobenius_form_on_basis(self, a, b):
        r"""
        Return the Frobenius form evaluated at ``(a,b)``.
        """
        return self.trace(self.product_on_basis(a, b))

    def frobenius_coform_on_basis(self, a, b):
        r"""
        Return the coefficent of the bivector ``v_a x v_b`` of the Frobenius coform

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: C = frobenius_algebras.Chiodo(3)
            sage: C0, C1, C2 = C.basis()
            sage: C.frobenius_coform_on_basis(0, 0)
            3
            sage: C.frobenius_coform_on_basis(0, 1)
            0
        """
        try:
            i = self._indices.unrank(a)
            j = self._indices.unrank(b)
        except AttributeError:
            L = list(self._indices)
            i = L.index(a)
            j = L.index(b)
        return self.frobenius_comatrix()[i, j]

    def trace(self, x):
        r"""
        Return the trace of ``x``.

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: C = frobenius_algebras.Chiodo(3)
            sage: C.trace(C.an_element())
            2/3
        """
        x = self.coerce(x)
        return sum(coeff * self.trace_on_basis(key) for (key, coeff) in x.monomial_coefficients(copy=False).items())
