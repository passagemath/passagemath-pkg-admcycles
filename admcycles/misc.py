# -*- coding: utf-8 -*-
# ****************************************************************************
#       Copyright (C) 2021, Vincent Delecroix <20100.delecroix@gmail.com>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
# ****************************************************************************
from sage.combinat.partition import Partition
from sage.functions.other import factorial
from sage.misc.misc_c import prod

def inverse_of_unit(elt):
    """
    Generic inversion of univariate or multivariate element of a graded algebra.

    TESTS::

        sage: Integers(1)['x'](0).inverse_of_unit()
        0
    """
    P = elt.parent()
    if not elt.is_unit():
        raise ArithmeticError("{} is not a unit in {}".format(elt, elt.parent()))

    u = elt.constant_coefficient()
    ui = u.inverse_of_unit()
    n = - ui * (elt - u)  # nilpotent
    nn = n
    res = P.one()
    while nn:
        res += nn
        nn *= n
    return ui * res

def aut_mu(P):
    r"""
    Calculate the number of automorphisms of the partition P.

    EXAMPLES::

        sage: from admcycles.misc import aut_mu
        sage: aut_mu([4,4,4,2,1,1])
        12
        sage: aut_mu([1,2,3,4,5,1,2,3,4])
        16
        sage: aut_mu([1,1,1,2,2,2])
        36
    """
    P = sorted(P, reverse=True)
    return prod(factorial(ei) for ei in Partition(P).to_exp())
