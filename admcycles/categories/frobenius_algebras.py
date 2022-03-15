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

        def counit(self, x):
            r"""
            Return the counit of ``x``.
            """
            raise NotImplementedError

        def coproduct(self, x):
            r"""
            Return the coproduct of ``x``.
            """
            raise NotImplementedError
