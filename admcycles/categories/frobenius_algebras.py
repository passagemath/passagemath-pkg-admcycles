r"""
The category of finite dimensional Frobenius algebras

NOTE: This category will end up in sage source code.
"""
#*****************************************************************************
#       Copyright (C) 2021 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 2 of the License, or
# (at your option) any later version.
#                  http://www.gnu.org/licenses/
#*****************************************************************************

from sage.misc.abstract_method import abstract_method
from sage.misc.cachefunc import cached_method
from sage.categories.category_types import Category_over_base_ring
from sage.categories.category_with_axiom import CategoryWithAxiom_over_base_ring
from sage.categories.bialgebras import Bialgebras

class FrobeniusAlgebras(Category_over_base_ring):
    r"""
    The category of Frobenius algebras

    A Frobenius algebra is an algebra endowed with a linear form called the
    trace such that the bilinear form `(x,y) \mapsto trace(x y)` is
    non-degenerate.
    """
    @cached_method
    def super_categories(self):
        return [Bialgebras(self.base_ring())]

    class ParentMethods:
        @abstract_method
        def trace(self, x):
            r"""
            Return the trace of ``x``
            """

        def frobenius_form(self, x, y):
            r"""
            Return the Frobenius form of ``x`` and ``y``.
            """
            return self.trace(x * y)

        def _test_trace_linearity(self, **options):
            r"""
            Test the linearity of the trace
            """
            for u in self.some_elements():
                for v in self.some_elements():
                    assert self.trace(u + v) == self.trace(u) + self.trace(v)
                    assert self.trace(u - v) == self.trace(u) - self.trace(v)

        def _test_non_degenerate_form(self, **options):
            r"""
            Test the non-degenerancy of the Frobenius form
            """
            from sage.matrix.constructor import matrix
            n = self.dimension()
            form_matrix = matrix(n, [self.frobenius_form(u,v) for u in self.basis() for v in self.basis()])
            assert form_matrix.determinant() != 0

        def counit(self, x):
            r"""
            Return the counit of ``x``.

            For Frobenius algebras, this is just the trace.

            EXAMPLES::

                sage: from admcycles.algebras.chiodo_frobenius_algebra import ChiodoFrobeniusAlgebra
                sage: V = ChiodoFrobeniusAlgebra(3)
                sage: V.counit(V.an_element())
                2/3
            """
            return self.trace(x)

        def bivector(self):
            r"""
            Return the bivector
            """
            from sage.matrix.constructor import matrix
            n = self.dimension()
            form_matrix = matrix(n,[self.frobenius_form(u,v) for u in self.basis() for v in self.basis()])
            return form_matrix.inverse()

        def coproduct(self, x):
            r"""
            Return the coproduct of ``x``.
            """
            n = self.dimension()
            return sum([sum([(x*(self.basis()[a])).tensor(self.basis()[b])*self.bivector()[a,b] for a in range(1,n)]) for b in range(1,n)])

        def structure_coefficients(self):
            r"""
            Return the structure coefficients of this algebra (in the canonical basis)
            """
            B = self.basis()
            gamma = []
            for u in B:
                gamma.append([])
                for v in B:
                    gamma[-1].append((u * v).dense_coefficient_list())
            return gamma

        def _semisimplicity_ideal(self):
            from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
            n = self.dimension()
            R = PolynomialRing(self.base_ring(), 'x', n)
            x = R.gens()
            gamma = self.structure_coefficients()
            I = []
            for k in range(n):
                I.append(sum(x[i] * x[j] * gamma[i][j][k] - x[k] for i in range(n) for j in range(n)))
            return R.ideal(I)

        def is_semisimple(self):
            I = self._semisimplicty_ideal()