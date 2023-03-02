r"""
The category of finite dimensional Frobenius algebras

NOTE: This category will end up in sage source code.
"""
# *****************************************************************************
#       Copyright (C) 2021 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 2 of the License, or
# (at your option) any later version.
#                  http://www.gnu.org/licenses/
# *****************************************************************************

from sage.misc.abstract_method import abstract_method
from sage.misc.cachefunc import cached_method
from sage.categories.category_types import Category_over_base_ring
from sage.categories.category_with_axiom import CategoryWithAxiom_over_base_ring
from sage.categories.bialgebras import Bialgebras
from sage.rings.qqbar import number_field_elements_from_algebraics


class FrobeniusAlgebras(Category_over_base_ring):
    r"""
    The category of Frobenius algebras

    A Frobenius algebra is an algebra endowed with a linear form called the
    trace such that the bilinear form `(x,y) \mapsto trace(x * y)` is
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

        @cached_method
        def frobenius_matrix(self, sparse=True):
            r"""
            Return the Frobenius matrix.

            This is the matrix of the Frobenius form in the basis of this algebra.

            INPUT:

            - ``sparse`` (boolean) -- whether to return a sparse matrix

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: C = frobenius_algebras.Chiodo(3)
                sage: M = C.frobenius_matrix()
                sage: x, y, z = C.basis()
                sage: u = x - 2*y
                sage: v = y + z
                sage: C.frobenius_form(u, v)
                -2/3
                sage: u.to_vector() * M * v.to_vector()
                -2/3
            """
            if type(sparse) is not bool:
                raise TypeError('sparse must be boolean')
            from sage.matrix.constructor import matrix
            B = self.basis()
            m = matrix(self.base_ring(), len(B), [self.frobenius_form(u, v) for u in B for v in B], sparse=sparse)
            m.set_immutable()
            return m

        @cached_method
        def frobenius_comatrix(self, sparse=True):
            m = self.frobenius_matrix(sparse).inverse()
            m.set_immutable()
            return m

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
            assert self.frobenius_matrix().is_unit()

        def counit(self, x):
            r"""
            Return the counit of ``x``.

            For Frobenius algebras, this is just the trace.

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: V = frobenius_algebras.Chiodo(3)
                sage: V.counit(V.an_element())
                2/3
            """
            return self.trace(x)

        def bivector(self):
            r"""
            Return the bivector
            """
            return self.frobenius_matrix().inverse()

        def structure_coefficients(self):
            r"""
            Return the structure coefficients of this algebra (in the canonical basis).

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: frobenius_algebras.Chiodo(4).structure_coefficients()
                [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
                 [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]],
                 [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
                 [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]]
            """
            B = self.basis()
            gamma = []
            for u in B:
                gamma.append([])
                for v in B:
                    gamma[-1].append((u * v).dense_coefficient_list())
            return gamma

        # TODO: this could be moved at the level of Algebras.Commutative
        def polynomial_ideal(self):
            r"""
            Return the ideal in order to represent this algebra as a quotient of a polynomial ring.

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: C = frobenius_algebras.Chiodo(3)
                sage: C.polynomial_ideal()
                Ideal (x0^2 - x0, x0*x1 - x1, x1^2 - x2, x0*x2 - x2, x1*x2 - x0, x2^2 - x1) of Multivariate Polynomial Ring in x0, x1, x2 over Rational Field
            """
            from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
            n = self.dimension()
            R = PolynomialRing(self.base_ring(), 'x', n)
            x = R.gens()
            gamma = self.structure_coefficients()
            I = self.structure_coefficients()
            I = []
            for i in range(n):
                for j in range(i + 1):
                    I.append(x[i] * x[j] - sum(gamma[i][j][k] * x[k]
                             for k in range(n)))
            return R.ideal(I)

        # TODO: this could be moved at the level of Algebras.Commutative
        # this is unlikely to work on anything else than algebras over number fields (but it is worth checking)
        def is_semisimple(self):
            r"""
            Return whether this commutative algebra is semisimple.

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: C = frobenius_algebras.Chiodo(3)
                sage: C.is_semisimple()
                True
            """
            J = self.polynomial_ideal()
            return J.radical() == J

        def _idempotents_ideal(self):
            from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
            n = self.dimension()
            R = PolynomialRing(self.base_ring(), 'x', n)
            x = R.gens()
            gamma = self.structure_coefficients()
            I = []
            for k in range(n):
                # want to solve sum(x[i] * B[i])) * sum(x[i] * B[i]) == sum(x[i] * B[i])
                I.append(sum(x[i] * x[j] * gamma[i][j][k]
                         for i in range(n) for j in range(n)) - x[k])
            return R.ideal(I)

        # TODO: this could be moved at the level of Algebras.Commutative
        # this is unlikely to work on anything else than algebras over number fields (but it is worth checking)
        @cached_method
        def minimal_orthogonal_idempotents(self):
            r"""
            Return the basis of orthogonal idempotent elements (after possibly a field extension of the base ring)

            The algebra is semisimple if and only if the minimal orthogonal idempotents form a (vector space) basis.

            EXAMPLES::

                sage: from admcycles import frobenius_algebras
                sage: C = frobenius_algebras.Chiodo(3)
                sage: e = C.minimal_orthogonal_idempotents()
                sage: print(len(e)) # Chiodo Frobenius algebra is semisimple
                3
                sage: sorted(e)
                [1/3*V[0] - 1/3*a*V[1] - (-1/3*a+1/3)*V[2],
                 1/3*V[0] - (-1/3*a+1/3)*V[1] - 1/3*a*V[2],
                 1/3*V[0] + 1/3*V[1] + 1/3*V[2]]
                sage: e[0].base_ring()
                Number Field in a with defining polynomial y^2 - y + 1
                sage: e[0] * e[0] == e[0]
                True
                sage: e[0] * e[1] == 0
                True
                sage: (e[0] + e[1] + e[2]) == 1
                True
            """
            QQ = self.base_ring()
            QQbar = QQ.algebraic_closure()
            n = self.dimension()
            I = self._idempotents_ideal()
            sols = I.variety(QQbar)
            if len(sols) != 2**n:
                raise ValueError('non semi-simple algebra')
            X = I.ring().gens()
            flat_sols = [sol[xi] for sol in sols for xi in X]
            K, flat_sols, phi = number_field_elements_from_algebraics(
                flat_sols)
            M = K**n
            elements = [M(flat_sols[i:i + n]) for i in range(0, n * 2**n, n)]
            for v in elements:
                v.set_immutable()
            elements.remove(M.zero())
            sums = [elements[i] + elements[j]
                    for i in range(1, len(elements)) for j in range(i)]
            for s in sums:
                s.set_immutable()
            elements = set(elements).difference(sums)
            if len(elements) != n:
                raise ValueError('non semi-simple algebra')
            selfK = self.change_ring(K)
            B = selfK.basis()
            return tuple(sum(c * b for c, b in zip(v, B)) for v in elements)
