r"""
Frobenius algebra built from a basis.
"""

from admcycles.categories.frobenius_algebras import FrobeniusAlgebras
from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.abstract_method import abstract_method
from sage.misc.cachefunc import cached_method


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
        Return the coproduct evaluated at ``(a)``.
        """
        I = self._indices
        B = self.basis()
        return sum(sum(self.product_on_basis(a, m)[b] * self.frobenius_coform_on_basis(m, c) for m in I) * B[b].tensor(B[c]) for b in I for c in I)

    def coproduct_tensor_on_basis(self, a, b, c):
        r"""
        Return the coefficient of ``v_b x v_a`` of the coproduct evaluated at ``v_a``.
        """
        I = self._indices
        return sum(self.product_on_basis(a, m)[b] * self.frobenius_coform_on_basis(m, c) for m in I)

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

    @cached_method
    def _h_matrix(self):
        r"""
        Matrix to compute the topological field theory in higher genera.
        """
        from sage.matrix.constructor import matrix
        I = self._indices
        h = matrix(self.dimension(), [sum(self.product_on_basis(c, d)[b]
                   * self.coproduct_tensor_on_basis(a, c, d) for c in I for d in I) for b in I for a in I])
        h.set_immutable()
        return h

    @cached_method
    def _omega_g_1(self, g):
        r"""
        Return the dictionary ``{a: omega_g_1(v_a)}``.
        """
        h_pow_g = self._h_matrix() ** g
        return {a: self.trace(self.from_vector(h_pow_g.column(i))) for i, a in enumerate(self._indices)}

    def topological_field_theory_on_basis(self, g, a):
        r"""
        Return the value of the topological field theory.

        INPUT:

        V: Frobenius algebra
        g: genus
        a: is a list of indices

        OUTPUT:

        omega_{g,n}(v_{a1} x ... x v_{an})

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: import itertools

        Testing Chiodo TFT::

            sage: def tft_chiodo(g, a, r):
            ....:     return r**(2*g - 1) if sum(a, 0) % r == 0 else 0
            sage: for r in range(1, 6):
            ....:     C = frobenius_algebras.Chiodo(r)
            ....:     for g in range(4):
            ....:         for n in range(6):
            ....:             for a in itertools.product(C.indices(), repeat=n):
            ....:                 lhs = C.tft_on_basis(g, a)
            ....:                 rhs = tft_chiodo(g, a, r)
            ....:                 assert lhs == rhs, 'r={} g={} a={} C.tft(g,a)={} tft_chiodo(g,a,r)={}'.format(r, g, a, lhs, rhs)

        Testing Witten TFT (first shift)::

            sage: def tft_witten1(g, a, r):
            ....:    return (r-1)**g if (g-1-sum(a)) % (r-1) == 0 else 0
            sage: for r in range(2, 6):
            ....:     W1 = frobenius_algebras.Witten1(r)
            ....:     for g in range(4):
            ....:         for n in range(6):
            ....:             for a in itertools.product(W1.indices(), repeat=n):
            ....:                 lhs = W1.tft_on_basis(g, a)
            ....:                 rhs = tft_witten1(g, a, r)
            ....:                 assert lhs == rhs, 'r={} g={} a={} W1.tft(g,a)={} tft_witten1={}'.format(r, g, a, lhs, rhs)
        """
        n = len(a)
        if n == 0:
            vg = self._omega_g_1(g)
            return sum(c * vg[i] for i, c in self.one().monomial_coefficients().items())
        elif n == 1:
            if g == 0:
                return self.trace_on_basis(a[0])
            elif g > 0:
                return self._omega_g_1(g)[a[0]]
        elif n >= 2:
            result = self.base_ring().zero()
            for i, coeff in self.product_on_basis(a[n - 2], a[n - 1]).monomial_coefficients().items():
                result += coeff * self.tft_on_basis(g, a[0:n - 2] + (i,))
            return result

    tft_on_basis = topological_field_theory_on_basis

    def topological_field_theory(self):
        r"""
        Return the topological field associated to this Frobenius algebra.

        EXAMPLES::

            sage: from admcycles import frobenius_algebras
            sage: C = frobenius_algebras.Chiodo(4)
            sage: O = C.tft()
        """
        from admcycles.cohomological_field_theory import CohFT
        return CohFT(self, self.frobenius_matrix(), self.tft_on_basis)

    tft = topological_field_theory
