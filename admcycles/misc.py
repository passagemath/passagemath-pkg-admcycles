# -*- coding: utf-8 -*-
# ****************************************************************************
#       Copyright (C) 2021, Vincent Delecroix <20100.delecroix@gmail.com>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
# ****************************************************************************

import bisect as py_bisect
import sys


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


def bisect(a, x, key=None):
    r"""
    An analogue of bisect.bisect compatible with older python versions

    EXAMPLES::

        sage: from admcycles.misc import bisect
        sage: l = [0, 1, 3]
        sage: bisect(l, 2)
        2
        sage: bisect(l, 3)
        3
        sage: bisect(l, 4)
        3
        sage: bisect(l, 0)
        1
        sage: bisect(l, -1)
        0

        sage: from admcycles.misc import bisect
        sage: l = [3, 1, 0]
        sage: bisect(l, 2, key=lambda x: -x)
        3
        sage: bisect(l, 3, key=lambda x: -x)
        3
        sage: bisect(l, 4, key=lambda x: -x)
        3
        sage: bisect(l, 0, key=lambda x: -x)
        3
        sage: bisect(l, -1, key=lambda x: -x)
        2
    """
    if sys.version_info[0] != 3:
        raise ValueError
    if sys.version_info[1] >= 10:
        return py_bisect.bisect(a, x, key=key)
    elif key is None:
        return py_bisect.bisect(a, x)
    else:
        # TODO: bisection
        for i, j in enumerate(a):
            if key(j) > x:
                return i
        return len(a)


def insort(a, x, key=None):
    r"""
    An analgoue of bisect.insort compatible with older python versions

    EXAMPLES::

        sage: from admcycles.misc import insort
        sage: l = [0, 1, 3]
        sage: insort(l, 2)
        sage: insort(l, 3)
        sage: insort(l, 4)
        sage: insort(l, 0)
        sage: insort(l, -1)
        sage: l
        [-1, 0, 0, 1, 2, 3, 3, 4]

        sage: from admcycles.misc import bisect
        sage: l = [3, 1, 0]
        sage: insort(l, 2, key=lambda x: -x)
        sage: insort(l, 3, key=lambda x: -x)
        sage: insort(l, 4, key=lambda x: -x)
        sage: insort(l, 0, key=lambda x: -x)
        sage: insort(l, -1, key=lambda x: -x)
        sage: l
        [4, 3, 3, 2, 1, 0, 0, -1]
    """
    if sys.version_info[0] != 3:
        raise ValueError
    if sys.version_info[1] >= 10:
        py_bisect.insort(a, x, key=key)
    elif key is None:
        py_bisect.insort(a, x)
    else:
        i = bisect(a, key(x), key=key)
        if i == len(a):
            a.append(x)
        else:
            a[i + 1:] = a[i:]
            a[i] = x
