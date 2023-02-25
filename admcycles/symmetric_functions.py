r"""
Mac-Mahon symmetric functions.

TODO: there is some overlap with VectorPartition from sage.combinat. Check
out there for existing functionalities.

With 2 set of variables, Mac-Mahon symmetric functions is the (inverse limit)
of multivariate polynomials in `\QQ[x_1, y_1, x_2, y_2, \ldots, x_n, y_n]`
invariant under the diagonal actions of `S_n`.

Is there a canonical Schur basis for Mac-Mahon symmetric functions?
"""

import bisect
from collections import defaultdict
import itertools
import numbers

from sage.misc.misc_c import prod

from sage.structure.sage_object import SageObject

from sage.arith.misc import factorial, multinomial

import sage.combinat.partition
import sage.combinat.vector_partition
from sage.combinat.partitions import ZS1_iterator
from sage.combinat.fast_vector_partitions import fast_vector_partitions
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ
from sage.matrix.constructor import matrix

from .integer_list import integer_lists_lex, ordered_set_partitions

BASIS_MONOMIAL = 0
BASIS_POWERSUM = 1
BASIS_ELEMENTARY = 2
BASIS_HOMOGENEOUS = 3

_basis_to_str = {
    BASIS_MONOMIAL: 'm',
    BASIS_POWERSUM: 'p',
    BASIS_ELEMENTARY: 'e',
    BASIS_HOMOGENEOUS: 'h'
}

_basis_to_long_str = {
    BASIS_MONOMIAL: 'monomial',
    BASIS_POWERSUM: 'powersum',
    BASIS_ELEMENTARY: 'elementary',
    BASIS_HOMOGENEOUS: 'homogeneous'
}

_str_to_basis = {
    'm': BASIS_MONOMIAL,
    'M': BASIS_MONOMIAL,
    'monomial': BASIS_MONOMIAL,
    'p': BASIS_POWERSUM,
    'P': BASIS_POWERSUM,
    'powersum': BASIS_POWERSUM,
    'e': BASIS_ELEMENTARY,
    'E': BASIS_ELEMENTARY,
    'elementary': BASIS_ELEMENTARY,
    'h': BASIS_HOMOGENEOUS,
    'H': BASIS_HOMOGENEOUS,
    'homogeneous': BASIS_HOMOGENEOUS
}


def get_basis(arg, default=BASIS_MONOMIAL):
    r"""
    Return the code for a given basis.

    The available bases of MacMahon symmetric functions are

    - *monomial basis*
    - *powersum basis*
    - *elementary basis*
    - *homogeneous basis*

    The input argument ``arg`` is typically a string such as ``"monomial"`` or
    ``"m"`` and the output is the internal code used for basis identification.
    """
    if arg is None:
        return default
    elif isinstance(arg, str):
        try:
            return _str_to_basis[arg]
        except KeyError:
            raise ValueError('invalid basis {!r}'.format(arg))
    elif isinstance(arg, numbers.Integral):
        if arg < BASIS_MONOMIAL or arg > BASIS_HOMOGENEOUS:
            raise ValueError('invalid basis {!r}'.format(arg))
        else:
            return int(arg)
    else:
        raise TypeError("invalid basis; must be a string 'm', 'p', 'e' or 'h' (got {!r})".format(arg))


def to_exp_dict(l):
    d = defaultdict(int)
    for v in l:
        d[v] += 1
    return d


def to_exp_tuple(l):
    return sorted(to_exp_dict(l).items())


def tuple_basis(d, i):
    r"""
    EXAMPLES::

        sage: from admcycles.symmetric_functions import tuple_basis
        sage: tuple_basis(1, 0)
        (1,)
        sage: [tuple_basis(2, 0), tuple_basis(2, 1)]
        [(1, 0), (0, 1)]
    """
    return (0,) * i + (1,) + (0,) * (d - i - 1)


def dict_scalar_mul_inplace(d, s):
    to_remove = []
    for k in d:
        d[k] *= s
        if not d[k]:
            to_remove.append(k)
    for k in to_remove:
        del d[k]


def dict_scalar_mul(d, s):
    dd = d.copy()
    dict_scalar_mul_inplace(dd, s)
    return dd


def dict_mul(d1, d2, f=None, args=(), kwds={}):
    r"""
    Return the (not necessarily commutative) product of the dictionary ``d1``
    and ``d2`` given by the multiplication ``f`` on basis.
    """
    ans = {}
    for vp1, coeff1 in d1.items():
        for vp2, coeff2 in d2.items():
            if f is None:
                vp = vp1 + vp2
                if vp in ans:
                    ans[vp] += coeff1 * coeff2
                else:
                    ans[vp] = coeff1 * coeff2
                if not ans[vp]:
                    del ans[vp]
            else:
                for vp, coeff in f(vp1, vp2, *args, **kwds).items():
                    if vp in ans:
                        ans[vp] += coeff1 * coeff2 * coeff
                    else:
                        ans[vp] = coeff1 * coeff2 * coeff
                    if not ans[vp]:
                        del ans[vp]
    return ans


def dict_add_inplace(d1, d2, mul=None):
    r"""
    Add the content of the dictionary ``d2`` into ``d1``.

    INPUT:

    - ``d1``, ``d2`` - dictionaries

    - ``mul`` - a coefficient to add a multiple of ``d2`` in ``d1``
    """
    for vp, coeff in d2.items():
        if mul is not None:
            coeff *= mul
        if coeff:
            if vp in d1:
                d1[vp] += coeff
                if not d1[vp]:
                    del d1[vp]
            else:
                d1[vp] = coeff
    return d1


def dict_linear_combination(args):
    r"""
    Return the linear combination in ``args``.
    """
    ans = {}
    for dic, coeff in args:
        if coeff:
            dict_add_inplace(ans, dic, coeff)
    return ans


def dict_sum(args):
    r"""
    Return the sum of dictionaries in ``args``.
    """
    ans = {}
    for dic in args:
        dict_add_inplace(ans, dic)
    return ans


def dict_sub(d1, d2):
    ans = d1.copy()
    dict_add_inplace(ans, d2, -1)
    return ans


class VectorPartition(SageObject):
    r"""
    VectorPartition.

    A multipartition is a multiset of vectors in `\NN^k` where `\NN` is the set
    of non-negative integers.

    EXAMPLES::

        sage: from admcycles.symmetric_functions import VectorPartition

    Construction from a dictionary whose keys are vectors and values are
    multiplicities::

        sage: VectorPartition({(2,): 3, (1,):1})
        VectorPartition('(2)^3(1)^1')

    Construction from a list of vectors::

        sage: VectorPartition([(2, 0), (2, 0), (1, 1)])
        VectorPartition('(2,0)^2(1,1)^1')

    Construction from a string::

        sage: VectorPartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')
        VectorPartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')

    Unit exponents can be omitted::

        sage: VectorPartition('(3,1,1)(1,1,1)^2(2,0,0)')
        VectorPartition('(3,1,1)^1(1,1,1)^2(2,0,0)^1')
        sage: VectorPartition('(3,1,1)(1,1,1)^2')
        VectorPartition('(3,1,1)^1(1,1,1)^2')
        sage: VectorPartition('(3,1,1)^2(1,1,1)')
        VectorPartition('(3,1,1)^2(1,1,1)^1')
    """
    # VectorPartition._data holds a list of tuples
    # (sum, value1, value2, ..., valuek, multiplicity)
    # where sum = value1 + value2 + ... + valuek
    # sum is redundant but is convenient for ordering and addition
    __slots__ = ['_data', '_hash']

    def __init__(self, data=None, check=True):
        if not data:
            data = []
        elif isinstance(data, (tuple, list)):
            new_data = defaultdict(int)
            for x in data:
                new_data[tuple(x)] += 1
            data = new_data
        elif isinstance(data, str):
            if not data:
                data = {}
            else:
                if not data.startswith('('):
                    raise ValueError('invalid input string')
                if data.endswith(')'):
                    data += '^1'
                data = data[1:].replace(')(', ')^1(').split('(')
                if not all(x.count(')^') for x in data):
                    raise ValueError('invalid input string')
                data = [x.split(')^') for x in data]
                data = {tuple(map(int, x[0].split(','))): int(x[1]) for x in data}
        elif not isinstance(data, dict):
            raise TypeError('invalid input')

        self._data = [(int(sum(v)),) + tuple(map(int, v)) + (int(data[v]),) for v in data]
        self._data.sort()
        self._data = tuple(self._data)
        if check:
            self._check()

    @staticmethod
    def from_sage(partition):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition.from_sage(Partition([3,3,2,1,1,1]))
            VectorPartition('(3)^2(2)^1(1)^3')

            sage: import sage.combinat.vector_partition as sage_vp
            sage: VectorPartition.from_sage(sage_vp.VectorPartition([(0,1),(1,0),(1,0)]))
            VectorPartition('(1,0)^2(0,1)^1')
        """
        if isinstance(partition, sage.combinat.partition.Partition):
            data = []
            for value, multiplicity in partition.to_exp_dict().items():
                data.append((value, value, multiplicity))
            data.sort()
            return VectorPartition._new(tuple(data))
        elif isinstance(partition, sage.combinat.vector_partition.VectorPartition):
            return VectorPartition(partition._list)
        else:
            raise TypeError('invalid input; must either be a Partition or VectorPartition')

    @staticmethod
    def _new(data):
        ans = VectorPartition.__new__(VectorPartition)
        ans._data = data
        return ans

    def _check(self):
        if not isinstance(self._data, tuple):
            raise ValueError
        if not self._data:
            return
        d = len(self._data[0])
        if any(len(x) != d for x in self._data):
            raise ValueError('inconsistent degree')
        for x in self._data:
            if not all(isinstance(v, int) for v in x):
                raise ValueError('non integral values')
            if x[0] <= 0 or x[-1] <= 0 or any(v < 0 for v in x[1:-1]):
                raise ValueError('invalid positivity or non-negativity')
            if sum(x[1:-1]) != x[0]:
                raise ValueError('invalid sum')
        for i in range(len(self._data) - 1):
            if self._data[i][:-1] >= self._data[i + 1][:-1]:
                raise ValueError('invalid order')

    def __bool__(self):
        return bool(self._data)

    def str(self):
        parts = []
        for x in reversed(self._data):
            parts.append('(' + ','.join(map(str, x[1:-1])) + ')^' + str(x[-1]))
        return ''.join(parts)

    def _repr_(self):
        return 'VectorPartition(\'{}\')'.format(self.str())

    def __hash__(self):
        try:
            return self._hash
        except AttributeError:
            self._hash = hash(self._data)
            return self._hash

    def __eq__(self, other):
        if type(self) is not type(other):
            return NotImplemented
        return self._data == other._data

    def __ne__(self, other):
        if type(self) is not type(other):
            return NotImplemented
        return self._data != other._data

    def __lt__(self, other):
        return self._cmp_(other) < 0

    def __le__(self, other):
        return self._cmp_(other) <= 0

    def __gt__(self, other):
        return self._cmp_(other) > 0

    def __ge__(self, other):
        return self._cmp_(other) >= 0

    def _cmp_(self, other):
        r"""
        Return the lexicographic comparison between ``self`` and ``other``.

        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vps = [VectorPartition('(0,1)^5'),
            ....:        VectorPartition('(4,0)'),
            ....:        VectorPartition('(3,0)(1,0)'),
            ....:        VectorPartition('(2,0)^2'),
            ....:        VectorPartition('(2,0)(1,0)^2'),
            ....:        VectorPartition('')]
            sage: all(vps[i] < vps[j] and vps[j] > vps[i] and vps[i] != vps[j] for i in range(1, len(vps)) for j in range(i))
            True
            sage: all(vps[i] <= vps[j] and vps[j] >= vps[i] for i in range(len(vps)) for j in range(i + 1))
            True
            sage: all(vps[i] == vps[i] for i in range(len(vps)))
            True
            sage: for i in range(len(vps)):
            ....:     for j in range(len(vps)):
            ....:         assert (vps[i] <= vps[j]) == (vps[i] < vps[j] or vps[i] == vps[j]), (vps[i], vps[j])
            ....:         assert (vps[i] >= vps[j]) == (vps[i] > vps[j] or vps[i] == vps[j]), (vps[i], vps[j])
        """
        if type(self) is not type(other):
            return NotImplemented

        if not self._data and not other._data:
            return 0
        elif not self._data:
            return -1
        elif not other._data:
            return 1

        if len(self._data[0]) != len(other._data[0]):
            raise ValueError('incomparable vector partition with different dimensions')

        s_self = sum(x[0] * x[-1] for x in self._data)
        s_other = sum(x[0] * x[-1] for x in other._data)
        if s_self < s_other:
            return -1
        if s_self > s_other:
            return 1

        for x, y in zip(self.flat(reverse=True), other.flat(reverse=True)):
            if sum(x) < sum(y):
                return -1
            if sum(x) > sum(y):
                return 1

        for x, y in zip(self.flat(reverse=True), other.flat(reverse=True)):
            if x < y:
                return -1
            if x > y:
                return 1

        if len(self._data) < len(other._data):
            return -1
        if len(self._data) > len(other._data):
            return 1

        return 0

    def __getitem__(self, i):
        return self._data[i]

    def multiplicity(self, v, with_sum=False):
        r"""
        Return the multiplicity of the vector ``v`` in this multipartition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,1,0)^3(1,2,0)^2(0,2,1)^1')
            sage: vp.multiplicity((2,1,0))
            3
            sage: vp.multiplicity((1,2,0))
            2
            sage: vp.multiplicity((0,2,1))
            1
            sage: vp.multiplicity((3,0,0))
            0
            sage: vp.multiplicity((2,0,1))
            0
            sage: vp.multiplicity((1,0,2))
            0
            sage: vp.multiplicity((0,1,2))
            0
        """
        if not self._data:
            return 0
        if not with_sum:
            v = (sum(v),) + tuple(v)
        else:
            v = tuple(v)
        if len(v) != len(self._data[0]) - 1:
            raise ValueError('invalid input')
        i = bisect.bisect_left(self._data, v)
        if i == len(self._data):
            return 0
        return self._data[i][-1] if self._data[i][:-1] == v else 0

    def degree(self):
        if not self._data:
            return 0
        return len(self._data[0]) - 2

    def __len__(self):
        return sum(x[-1] for x in self._data)

    def sum(self):
        r"""
        Return the sum of this vector partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(2,1)^2(0,1)').sum()
            (4, 3)
        """
        if not self._data:
            raise ValueError
        k = len(self._data[0]) - 2
        ans = [0] * k
        for x in self:
            for i in range(k):
                ans[i] += x[-1] * x[i + 1]
        return tuple(ans)

    def sum_sum(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(2,1)^2(0,1)').sum_sum()
            7
        """
        if not self._data:
            return 0
        k = len(self._data[0]) - 2
        ans = 0
        for x in self:
            for i in range(k):
                ans += x[-1] * x[i + 1]
        return ans

    def is_partition_partition(self):
        r"""
        Return whether this is a partition of partitions.

        In other words, test whether all vectors in this vector partition are
        weakly decreasing.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition([(2, 0), (1, 1)]).is_strict()
            True
            sage: VectorPartition([(2, 0), (0, 2)]).is_strict()
            False
        """
        if not self._data or len(self._data[0]) <= 3:
            return True
        for x in self._data:
            if any(x[i] < x[i + 1] for i in range(1, len(x) - 2)):
                return False
        return True

    def is_symmetric(self):
        r"""
        Return whether this multipartition is symmetric.

        A multipartition is *symmetric* if it is invariant
        under the symmetric group.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(2,0)^2(0,2)^2').is_symmetric()
            True
            sage: VectorPartition('(2,0)^3(0,2)^2').is_symmetric()
            False
            sage: VectorPartition('(2,2)^2').is_symmetric()
            True

            sage: VectorPartition('(3,1,1)(1,3,1)(1,1,3)').is_symmetric()
            True
            sage: VectorPartition('(3,1,1)(1,3,1)').is_symmetric()
            False
        """
        if not self._data or len(self._data[0]) <= 3:
            return True
        for x in self._data:
            x1 = (x[0], x[2], x[1]) + x[3:-1]
            if self.multiplicity(x1, True) != x[-1]:
                return False
            x2 = (x[0],) + x[2:-1] + (x[1],)
            if self.multiplicity(x2, True) != x[-1]:
                return False
        return True

    def flat(self, reverse=False):
        r"""
        Iterator through ``vector`` that this vector partition is made of.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,2)^2(1,0)')
            sage: list(vp.flat())
            [(1, 0), (2, 2), (2, 2)]
            sage: list(vp.flat(reverse=True))
            [(2, 2), (2, 2), (1, 0)]
            sage: list(VectorPartition().flat())
            []
        """
        for v in (reversed(self._data) if reverse else self._data):
            for _ in range(v[-1]):
                yield v[1:-1]

    def factored(self, reverse=False):
        r"""
        Iterator through pairs ``(vector, multiplicity)`` that this vector partition
        is made of.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: list(VectorPartition('(2,0)^2(1,0)').factored())
            [((1, 0), 1), ((2, 0), 2)]
            sage: list(VectorPartition('(2,0)^2(1,0)').factored(reverse=True))
            [((2, 0), 2), ((1, 0), 1)]
        """
        for v in (reversed(self._data) if reverse else self._data):
            yield v[1:-1], v[-1]

    def flat_flat(self, reverse=False):
        r"""
        Iterator through the elements as a standard permutation.

        If the dimension is not one an error is raised.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(3)^2(2)^3')
            sage: list(vp.flat_flat())
            [2, 2, 2, 3, 3]
            sage: list(vp.flat_flat(reverse=True))
            [3, 3, 2, 2, 2]
        """
        if not self._data:
            return
        if len(self._data[0]) != 3:
            raise ValueError('can not flatten')
        for v, _, m in (reversed(self._data) if reverse else self._data):
            for _ in range(m):
                yield v

    def sage_partition(self):
        r"""
        Return the associated sage partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: p = VectorPartition('(2)^3(1)^1').sage_partition()
            sage: p
            [2, 2, 2, 1]
            sage: p.centralizer_size()
            48
        """
        from sage.combinat.partition import Partition
        return Partition(self.flat_flat(reverse=True))

    def sage_vector_partition(self):
        r"""
        Return the associated sage vector partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(2,1)^2(1,0)(0,1)^3').sage_vector_partition()
            [(0, 1), (0, 1), (0, 1), (1, 0), (2, 1), (2, 1)]
        """
        import sage.combinat.vector_partition as sage_vector_partition
        return sage_vector_partition.VectorPartition(list(self.flat()))

    def linear_combination(self, other, a=1, b=1):
        r"""
        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition

            sage: VectorPartition('(0,1)') + VectorPartition('(1,0)')
            VectorPartition('(1,0)^1(0,1)^1')

            sage: VectorPartition('(1)(2)^2(3)^3') + VectorPartition('(1)(2)(3)(4)')
            VectorPartition('(4)^1(3)^4(2)^3(1)^2')

            sage: VectorPartition('(1)^1(1)^1') + VectorPartition('(2)^1(1)^1')
            VectorPartition('(2)^1(1)^2')
            sage: VectorPartition('(2)^1(1)^1') + VectorPartition('(1)^1')
            VectorPartition('(2)^1(1)^2')
            sage: VectorPartition('') + VectorPartition('(1)^1')
            VectorPartition('(1)^1')
            sage: VectorPartition('(1)^1') + VectorPartition('')
            VectorPartition('(1)^1')
            sage: VectorPartition('') + VectorPartition('(1)^1')
            VectorPartition('(1)^1')
        """
        if type(self) is not type(other):
            raise TypeError
        sd = self._data
        od = other._data
        if (not sd or not a) and b == 1:
            return other
        if (not od or not b) and a == 1:
            return self

        p = VectorPartition.__new__(VectorPartition)
        if not sd:
            p._data = [x[:-1] + (b * x[-1],) for x in od]
            p._data = tuple(p._data)
            return p
        if not od:
            p._data = [x[:-1] + (a * x[-1],) for x in sd]
            p._data = tuple(p._data)
            return p

        if len(sd[0]) != len(od[0]):
            raise ValueError('vector partitions of different order')

        new_data = []
        i = 0
        j = 0
        while i < len(sd) and j < len(od):
            sv = sd[i][:-1]
            ov = od[j][:-1]
            if sv == ov:
                m = a * sd[i][-1] + b * od[j][-1]
                new_data.append(sv + (m,))
                i += 1
                j += 1
            elif sv < ov:
                if a == 1:
                    new_data.append(sd[i])
                else:
                    new_data.append(sv + (a * sd[i][-1],))
                i += 1
            else:
                if b == 1:
                    new_data.append(od[j])
                else:
                    new_data.append(ov + (b * od[j][-1],))
                j += 1

        while i < len(sd):
            if a == 1:
                new_data.append(sd[i])
            else:
                new_data.append(sd[i][:-1] + (a * sd[i],))
            i += 1

        while j < len(od):
            if b == 1:
                new_data.append(od[j])
            else:
                new_data.append(od[i][:-1] + (b * od[j],))
            j += 1

        p = VectorPartition.__new__(VectorPartition)
        p._data = tuple(new_data)
        return p

    def __add__(self, other):
        return self.linear_combination(other, 1, 1)

    def __sub__(self, other):
        return self.linear_combination(other, 1, -1)

    def _check_polynomial_ring(self, R):
        r"""
        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(1,0,0)(0,1,0)^2(0,0,3)')
            sage: R = QQ['x1,y1,z1,x2,y2,z2,x3,y3,z3,x4,y4,z4,x5,y5,z5']
            sage: vp._check_polynomial_ring(R)
            ([(x1, x2, x3, x4, x5), (y1, y2, y3, y4, y5), (z1, z2, z3, z4, z5)], 5)
        """
        if not self:
            return
        k = len(self._data[0]) - 2
        gens = R.gens()
        if len(gens) % k != 0:
            raise ValueError('invalid polynomial ring')
        n = len(gens) // k
        gens = [gens[i::k] for i in range(k)]
        return gens, n

    def expand(self, R, basis=BASIS_MONOMIAL):
        r"""
        Return the expansion in the polynomial ring ``R`` of the corresponding Mac-Mahon monomial.

        INPUT:

        - ``R`` -- a multivariate polynomial ring

        - ``basis`` -- a string among ``"monomial"``, ``"powersum"``,
          ``"elementary"`  or ``"homogeneous"`` (or shortcut ``"m"``, ``"p"``,
          ``"e"`` or ``"h"``)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(1,1)^2(1,0)')
            sage: R = QQ['x0,y0,x1,y1,x2,y2']
            sage: vp.expand(R)
            x0*y0*x1*y1*x2 + x0*y0*x1*x2*y2 + x0*x1*y1*x2*y2
            sage: vp.expand(R, 'p')
            x0^3*y0^2 + x0^2*y0^2*x1 + 2*x0^2*y0*x1*y1 + ... + x0*x2^2*y2^2 + x1*x2^2*y2^2 + x2^3*y2^2
            sage: vp.expand(R, 'e')
            x0*y0^2*x1^2 + y0^2*x1^3 + 2*x0^2*y0*x1*y1 + ... + 2*x0*x1*x2*y2^2 + x1^2*x2*y2^2
            sage: vp.expand(R, 'h')
            4*x0^3*y0^2 + 8*x0^2*y0^2*x1 + 5*x0*y0^2*x1^2 + ... + 8*x1*x2^2*y2^2 + 4*x2^3*y2^2
        """
        basis = get_basis(basis)
        method_name = 'expand_{}'.format(_basis_to_long_str[basis])
        method = getattr(VectorPartition, method_name)
        return method(self, R)

    def expand_monomial_num_terms(self, n):
        if n < len(self):
            return 0
        multiplicities = [x[-1] for x in self._data]
        multiplicities.append(n - sum(multiplicities))
        return multinomial(*multiplicities)

    def expand_monomial(self, R):
        r"""
        Return the monomial polynomial associated to this multipartition in the
        polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,1,0)^1(1,1,1)^1')
            sage: R = PolynomialRing(QQ, 'x1,y1,z1,x2,y2,z2,x3,y3,z3')
            sage: poly = vp.expand_monomial(R)
            sage: poly
            x1*y1*z1*x2^2*y2 + x1^2*y1*x2*y2*z2 + x1*y1*z1*x3^2*y3 + x2*y2*z2*x3^2*y3 + x1^2*y1*x3*y3*z3 + x2^2*y2*x3*y3*z3
            sage: poly.subs(x1=1, y1=1, z1=1, x2=1, y2=1, z2=1, x3=1, y3=1, z3=1)
            6
            sage: vp.expand_monomial_num_terms(3)
            6

            sage: VectorPartition('(1,1)^3').expand_monomial(QQ['x,y'])
            0
            sage: VectorPartition('(1,1)^3').expand_monomial(QQ['x1,y1,x2,y2,x3,y3'])
            x1*y1*x2*y2*x3*y3
        """
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        multiplicities = [x[-1] for x in self._data]
        ans = []
        if sum(x[-1] for x in self._data) > n:
            return R.zero()
        for indices in ordered_set_partitions(multiplicities + [n - sum(multiplicities)]):
            ans.append(prod(gens[i][j]**x[i + 1]
                       for x, x_indices in zip(self._data, indices)
                       for j in x_indices
                       for i in range(k)))
        return R.sum(ans)

    def expand_powersum(self, R):
        r"""
        Return the powersum associated to this multipartition in the polynomial
        ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

        Standard powersums::

            sage: R = QQ['x1, x2, x3']
            sage: VectorPartition('(1)^1').expand_powersum(R)
            x1 + x2 + x3
            sage: VectorPartition('(2)^1').expand_powersum(R)
            x1^2 + x2^2 + x3^2
            sage: VectorPartition('(3)^1').expand_powersum(R)
            x1^3 + x2^3 + x3^3

        MacMahon powersums (several sets of variables)::

            sage: R1 = QQ['x1, y1, z1']
            sage: R2 = QQ['x1, y1, z1, x2, y2, z2']
            sage: R3 = QQ['x1, y1, z1, x2, y2, z2, x3, y3, z3']
            sage: VectorPartition('(0,1,0)^1').expand_powersum(R3)
            y1 + y2 + y3
            sage: VectorPartition('(1,3,2)^1').expand_powersum(R3)
            x1*y1^3*z1^2 + x2*y2^3*z2^2 + x3*y3^3*z3^2

        The powersum is a multiplicative basis::

            sage: vp1 = VectorPartition('(2,1,0)^1')
            sage: vp2 = VectorPartition('(1,1,1)^1')
            sage: vp1.expand_powersum(R1) * vp2.expand_powersum(R1) == (vp1 + vp2).expand_powersum(R1)
            True
            sage: vp1.expand_powersum(R2) * vp2.expand_powersum(R2) == (vp1 + vp2).expand_powersum(R2)
            True
            sage: vp1.expand_powersum(R3) * vp2.expand_powersum(R3) == (vp1 + vp2).expand_powersum(R3)
            True
        """
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        ans = []
        for x in self._data:
            ans.append(R.sum(R.prod(gens[i][j]**x[i + 1] for i in range(k)) for j in range(n)) ** x[-1])
        return R.prod(ans)

    def expand_elementary(self, R):
        r"""
        Return the elementary polynomial associated to this multipartition in
        the polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(1,0)').expand_elementary(QQ['x1,y1,x2,y2'])
            x1 + x2
            sage: VectorPartition('(0,1)').expand_elementary(QQ['x1,y1,x2,y2'])
            y1 + y2
            sage: VectorPartition('(2,1)').expand_elementary(QQ['x1,y1,x2,y2'])
            0
            sage: VectorPartition('(2,1)').expand_elementary(QQ['x1,y1,x2,y2,x3,y3'])
            y1*x2*x3 + x1*y2*x3 + x1*x2*y3
            sage: VectorPartition('(2,1)').expand_elementary(QQ['x1,y1,x2,y2,x3,y3,x4,y4'])
            y1*x2*x3 + x1*y2*x3 + x1*x2*y3 + y1*x2*x4 + x1*y2*x4 + y1*x3*x4 + y2*x3*x4 + x1*y3*x4 + x2*y3*x4 + x1*x2*y4 + x1*x3*y4 + x2*x3*y4

            sage: VectorPartition('(1,0)^2').expand_elementary(QQ['x1,y1,x2,y2'])
            x1^2 + 2*x1*x2 + x2^2
            sage: VectorPartition('(1,0)(0,1)').expand_elementary(QQ['x1,y1,x2,y2'])
            x1*y1 + y1*x2 + x1*y2 + x2*y2
        """
        if not self:
            return R.one()
        gens, n = self._check_polynomial_ring(R)
        if any(x[0] > n for x in self._data):
            return R.zero()
        ans = []
        for x in self._data:
            multiplicities = x[1:-1]
            ans.append(R.sum(R.prod(gens[i][j] for i, iindices in enumerate(indices[:-1])
                             for j in iindices)
                             for indices in ordered_set_partitions(multiplicities + (n - x[0],)))**x[-1])
        return R.prod(ans)

    def expand_homogeneous(self, R):
        r"""
        Return the complete homogeneous polynomial associated to this multipartition
        in the polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

            sage: VectorPartition('(1)').expand_homogeneous(QQ['x0,x1,x2'])
            x0 + x1 + x2

            sage: VectorPartition('(2, 1)').expand_homogeneous(QQ['x1,y1,x2,y2,x3,y3,x4,y4'])
            3*x1^2*y1 + 2*x1*y1*x2 + y1*x2^2 + ... + 2*x2*x4*y4 + 2*x3*x4*y4 + 3*x4^2*y4

        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: Sh = SymmetricFunctions(QQ).homogeneous()
            sage: R4 = QQ['x0,x1,x2,x3']
            sage: vp = VectorPartition('(4)')
            sage: vp.expand_homogeneous(R4) == Sh(vp.sage_partition()).expand(4)
            True
        """
        if not self:
            return R.one()
        return R.sum(coeff * vp.expand_monomial(R) for vp, coeff in self.homogeneous_to_monomial().items())

    ###################
    # Change of bases #
    ###################

    @staticmethod
    def _base_change(basis1, basis2):
        method_name = '{}_to_{}'.format(_basis_to_long_str[basis1],
                                        _basis_to_long_str[basis2])
        try:
            return getattr(VectorPartition, method_name)
        except AttributeError:
            raise NotImplementedError('conversion from {} to {} not implemented'.format(_basis_to_long_str[basis1], _basis_to_long_str[basis2]))

    def change_of_basis(self, basis1, basis2):
        r"""
        Return the expression of this vector partition interpreted as an
        element of ``basis1`` in the basis ``basis2``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,0)(0,1)^2')
            sage: _ = vp.change_of_basis('m', 'p')
            sage: _ = vp.change_of_basis('p', 'm')
            sage: _ = vp.change_of_basis('e', 'm')
            sage: _ = vp.change_of_basis('e', 'p')
        """
        basis1 = get_basis(basis1)
        basis2 = get_basis(basis2)
        if basis1 == basis2:
            return {self: ZZ.one()}
        return self._base_change(basis1, basis2)(self)

    def wreath_change_of_basis(self, basis1, basis2):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,0)(1,0)^2')
            sage: vp.wreath_change_of_basis('m', 'p')
            sage: vp.wreath_change_of_basis('p', 'm')
            sage: vp.wreath_change_of_basis('e', 'm')
            sage: vp.wreath_change_of_basis('e', 'p')
        """
        ans = self.change_of_basis(basis1, basis2)
        ans_sym = {}
        for vp, coeff in ans.items():
            data = [(x[0],) + tuple(sorted(x[1:-1], reverse=True)) + (x[-1],) for x in vp._data]
            data.sort()
            clean_data = []
            i = 0
            x = y = data[0][1:-1]
            while i < len(data):
                mult = data[i][-1]
                j = i + 1
                while j < len(data):
                    y = data[j][1:-1]
                    if x != y:
                        break
                    mult += data[j][-1]
                    j += 1
                clean_data.append(data[i][:-1] + (mult,))
                i = j
                x = y
            vp_sym = VectorPartition._new(tuple(clean_data))
            assert vp_sym.is_partition_partition()
            if vp_sym in ans_sym:
                if ans_sym[vp_sym] == -coeff:
                    del ans_sym[vp_sym]
                else:
                    ans_sym[vp_sym] += coeff
            else:
                ans_sym[vp_sym] = coeff
        return ans_sym

    def powersum_to_monomial(self):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a powersum in the monomial basis.

        We simply expand the product of monomials given that `p_{(a_1, a_2,
        \ldots, a_k)} = m_{(a_1, a_2, \ldots, a_k)}`

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(3,1,2)').powersum_to_monomial()
            {VectorPartition('(3,1,2)^1'): 1}

            sage: vp = VectorPartition('(2,0)^1(0,2)^1(1,1)^2')
            sage: ans = vp.powersum_to_monomial()
            sage: R1 = QQ['x1,y1']
            sage: R2 = QQ['x1,y1,x2,y2']
            sage: R3 = QQ['x1,y1,x2,y2,x3,y3']
            sage: R4 = QQ['x1,y1,x2,y2,x3,y3,x4,y4']
            sage: R5 = QQ['x1,y1,x2,y2,x3,y3,x4,y4,x5,y5']
            sage: all(vp.expand_powersum(R) == sum(coeff * vp2.expand_monomial(R) for vp2, coeff in ans.items()) for R in [R1, R2, R3, R4, R5])
            True
        """
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            powersum = {VectorPartition._new((x[:-1] + (1,),)): ZZ.one()}
            for _ in range(x[-1]):
                ans = dict_mul(ans, powersum, VectorPartition.monomial_product)
        return ans

    def elementary_to_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a powersum in the monomial basis.

        We simply expand the product of monomials given that `e_{(a_1, a_2,
        \ldots, a_k)} = m_{(1,0,0,\ldots,0)^{a_1}), (0,1,0,\ldots,0)^{a_2}, \ldots, (0,0,0,\ldots,1)^{a_k})}`

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(3,1,2)').elementary_to_monomial()
            {VectorPartition('(1,0,0)^3(0,1,0)^1(0,0,1)^2'): 1}
            sage: VectorPartition('(0,0,1)').elementary_to_monomial()
            {VectorPartition('(0,0,1)^1'): 1}

            sage: vp = VectorPartition('(1,0)^1(0,1)^1(1,1)^2')
            sage: ans = vp.elementary_to_monomial()
            sage: R = QQ['x1,y1,x2,y2,x3,y3,x4,y4,x5,y5,x6,y6']
            sage: vp.expand_elementary(R) == sum(coeff * vp2.expand_monomial(R) for vp2, coeff in ans.items())
            True
        """
        if not self:
            return {self: ZZ.one()}

        deg = self.degree()
        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            elementary = {VectorPartition._new(tuple((1,) + tuple_basis(deg, i) + (x[i + 1],) for i in range(deg - 1, -1, -1) if x[i + 1])): ZZ.one()}
            for _ in range(x[-1]):
                ans = dict_mul(ans, elementary, VectorPartition.monomial_product, args=(n,))
        return ans

    def homogeneous_to_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a homogeneous in the monomial basis.

        For a vector partition `[v]` of length one we use the formula

        .. MATH::

            h_v := \sum_{\lambda \mapsto v} \left( \prod_{i=1}^{\ell(\lambda)} \binom{|\lambda_i|}{\lambda_i} \right) m_\lambda

        For a vector partition of length larger than 1, the function takes a
        multiplication of the `h_v` where `v` are the parts.

        INPUT:

        - ``n`` -- positive integer
          the number of variables (ie ignore monomials with more than n parts)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

            sage: VectorPartition('(3)').homogeneous_to_monomial() == {
            ....:     VectorPartition('(3)^1'): 1,
            ....:     VectorPartition('(2)^1(1)^1'): 1,
            ....:     VectorPartition('(1)^3'): 1}
            True

            sage: VectorPartition('(1,1)').homogeneous_to_monomial() == {
            ....:     VectorPartition('(1,1)^1'): 2,
            ....:     VectorPartition('(1,0)^1(0,1)^1'): 1}
            True
            sage: VectorPartition('(1,1)').homogeneous_to_monomial(1) == {
            ....:     VectorPartition('(1,1)^1'): 2}
            True
        """
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            homogeneous = {VectorPartition(v): prod(multinomial(vv) for vv in v) for v in fast_vector_partitions(x[1:-1]) if n is None or len(v) <= n}
            for _ in range(x[-1]):
                ans = dict_mul(ans, homogeneous, VectorPartition.monomial_product, args=(n,))
        return ans

    def monomial_to_powersum(self):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a monomial in the powersum basis.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(2,1)').monomial_to_powersum()
            {VectorPartition('(2,1)^1'): 1}
            sage: VectorPartition('(1,0)(0,1)').monomial_to_powersum() == {VectorPartition('(1,0)^1(0,1)^1'): 1, VectorPartition('(1,1)^1'): -1}
            True
            sage: len(VectorPartition('(2,0)(1,1)(0,2)(1,0)(0,1)').monomial_to_powersum())
            46

        TESTS::

            sage: for vp0 in [VectorPartition('(2,1)(1,1)(0,1)'),
            ....:             VectorPartition('(2,0)(1,1)(0,2)(1,0)(0,1)'),
            ....:             VectorPartition('(2,0,1)^2(0,1,1)^3')]:
            ....:     x = dict_linear_combination((vp.monomial_to_powersum(), coeff) for vp, coeff in vp0.powersum_to_monomial().items())
            ....:     assert x == {vp0: 1}
        """
        ans = {}
        remaining = {self: QQ.one()}
        while remaining:
            item = max(remaining, key=lambda vp: len(vp))
            x = item.powersum_to_monomial()
            coeff = remaining[item] / ZZ(x[item])
            if item in ans:
                ans[item] += coeff
            else:
                ans[item] = coeff
            dict_add_inplace(remaining, x, -coeff)
        return ans

    def elementary_to_powersum(self):
        r"""
        Return the expression into powersum of this vector partition
        interpreted as an elementary monomial.

        Uses the explicit base change

        .. MATH::

            1 + \sum_{a + b > 0} e_{(a, b)} s^a t^b
            =
            \exp \left(
            \sum_{k + l > 0} (-1)^{k+l-1} \frac{1}{k+l} \binom{k+l}{l} p_{(k,l)} s^k t^l
            \right)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: v = VectorPartition('(2,1)')
            sage: v.elementary_to_powersum() == {
            ....:     VectorPartition('(2,1)'): 1,
            ....:     VectorPartition('(2,0)(0,1)'): -1/2,
            ....:     VectorPartition('(1,1)(1,0)'): -1,
            ....:     VectorPartition('(1,0)^2(0,1)'): 1/2}
            True

            sage: for vp in [VectorPartition('(1,0)^2(0,1)'), VectorPartition('(1,1,1)(1,0,0)^2')]:
            ....:     expr1 = vp.elementary_to_powersum()
            ....:     expr2 = dict_linear_combination((u.monomial_to_powersum(), coeff) for u, coeff in vp.elementary_to_monomial().items())
            ....:     assert expr1 == expr2, (expr1, expr2)
        """
        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            term = {}
            s = sum(x[1:-1])
            for v in fast_vector_partitions(x[1:-1]):
                vp = VectorPartition(v)
                term[vp] = (-1)**(s - len(vp)) * prod((multinomial(v) / ZZ(sum(v)))**m / factorial(m) for v, m in vp.factored())
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)
        return ans

    def homogeneous_to_powersum(self):
        r"""
        Return the expression into powersum of this vector partition
        interpreted as an homogeneous monomial.

        Uses the explicit base change

        .. MATH::

            1 + \sum_{a + b > 0} h_{(a, b)} s^a t^b
            =
            \exp \left(
            \sum_{k + l > 0} \frac{1}{k+l} \binom{k+l}{l} p_{(k,l)} s^k t^l
            \right)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: v = VectorPartition('(2,1)')
            sage: v.homogeneous_to_powersum() == {
            ....:     VectorPartition('(2,1)'): 1,
            ....:     VectorPartition('(2,0)(0,1)'): 1/2,
            ....:     VectorPartition('(1,1)(1,0)'): 1,
            ....:     VectorPartition('(1,0)^2(0,1)'): 1/2}
            True

            sage: for vp in [VectorPartition('(1,0)^2(0,1)'), VectorPartition('(1,1,1)(1,0,0)^2')]:
            ....:     expr1 = vp.homogeneous_to_powersum()
            ....:     expr2 = dict_linear_combination((u.monomial_to_powersum(), coeff) for u, coeff in vp.homogeneous_to_monomial().items())
            ....:     assert expr1 == expr2, (expr1, expr2)
        """
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            term = {}
            for v in fast_vector_partitions(x[1:-1]):
                vp = VectorPartition(v)
                term[vp] = prod((multinomial(v) / ZZ(sum(v)))**m / factorial(m) for v, m in vp.factored())
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)

        return ans

    def monomial_to_elementary(self):
        r"""
        EXAMPLES:

        This is not implemented yet, but this is what needs to be done::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: vp = VectorPartition('(1,1)')
            sage: ans = dict_linear_combination((u.powersum_to_elementary(), coeff) for u, coeff in vp.monomial_to_powersum().items())
            sage: ans
            {VectorPartition('(1,1)^1'): -1, VectorPartition('(1,0)^1(0,1)^1'): 1}
            sage: dict_linear_combination((u.elementary_to_monomial(), coeff) for u, coeff in ans.items())
            {VectorPartition('(1,1)^1'): 1}
        """
        if not self:
            return {self: ZZ.one()}

        if all(x[0] == 1 for x in self._data):
            # elementary
            y = [0] * len(self._data[0])
            for x in self._data:
                y[0] += x[-1]
                i = 1
                while not x[i]:
                    i += 1
                y[i] += x[-1]
            return self._new((y,))

        raise NotImplementedError

    def powersum_to_elementary(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(1,0)').powersum_to_elementary()
            {VectorPartition('(1,0)^1'): 1}
            sage: VectorPartition('(2,0)').powersum_to_elementary() == {
            ....:     VectorPartition('(2,0)^1'): -2,
            ....:     VectorPartition('(1,0)^2'): 1}
            True

            sage: for vp in [VectorPartition('(2,0)'), VectorPartition('(1,1)^2'), VectorPartition('(2,1,1)'), VectorPartition('(3,1,1)')]:
            ....:     expr = dict_linear_combination((u.elementary_to_powersum(), coeff) for u, coeff in vp.powersum_to_elementary().items())
            ....:     assert expr == {vp: 1}, (vp, expr)
        """
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            s = sum(x[1:-1])
            coeff = ZZ(-1)**(s + 1) * s / multinomial(x[1:-1])
            term = {}
            for v in fast_vector_partitions(x[1:-1]):
                vp = VectorPartition(v)
                assert len(v) == len(vp)
                term[vp] = (-1)**(len(v) + 1) * coeff * factorial(len(v)) / ZZ(len(vp)) / prod(factorial(m) for _, m in vp.factored())
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)
        return ans

    def homogeneous_to_elementary(self):
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            s = sum(x[1:-1])
            term = {}
            for v in fast_vector_partitions(x[1:-1]):
                vp = VectorPartition(v)
                term[vp] = ZZ(-1)**(s + len(vp)) * multinomial(*[y[-1] for y in vp._data])
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)
        return ans


    def monomomial_to_homogeneous(self):
        if not self:
            return {self: ZZ.one()}

        raise NotImplementedError

    def powersum_to_homogeneous(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(1,0)').powersum_to_homogeneous()
            {VectorPartition('(1,0)^1'): 1}
            sage: VectorPartition('(2,0)').powersum_to_homogeneous() == {
            ....:     VectorPartition('(2,0)^1'): 2,
            ....:     VectorPartition('(1,0)^2'): -1}
            True

            sage: for vp in [VectorPartition('(2,0)'), VectorPartition('(1,1)^2'), VectorPartition('(2,1,1)'), VectorPartition('(3,1,1)')]:
            ....:     expr = dict_linear_combination((u.homogeneous_to_powersum(), coeff) for u, coeff in vp.powersum_to_homogeneous().items())
            ....:     assert expr == {vp: 1}, (vp, expr)
        """

        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            s = sum(x[1:-1])
            coeff = ZZ(s) / multinomial(x[1:-1])
            term = {}
            for v in fast_vector_partitions(x[1:-1]):
                vp = VectorPartition(v)
                assert len(v) == len(vp)
                term[vp] = ZZ(-1)**(len(v) + 1) * coeff * factorial(len(v)) / ZZ(len(vp)) / prod(factorial(m) for _, m in vp.factored())
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)
        return ans

    # NOTE: base change is exactly the same
    elementary_to_homogeneous = homogeneous_to_elementary

    #########
    # Other #
    #########

    def monomial_product(self, other, n=None):
        r"""
        Given two multi-partitions ``m1`` and ``m2`` return the product of the
        corresponding MacMahon monomials.

        INPUT:

        - ``n`` -- ``None`` or a positive integer (the number of variables)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp1 = VectorPartition('(2,1)^1')
            sage: vp2 = VectorPartition('(2,2)^1(0,1)^1')
            sage: vp1.monomial_product(vp2) == {
            ....:            VectorPartition('(2,2)^1(2,1)^1(0,1)^1'): 1,
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)^1(0,1)^1'): 1}
            True
            sage: vp1.monomial_product(vp2, 3) == {
            ....:            VectorPartition('(2,2)^1(2,1)^1(0,1)^1'): 1,
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)^1(0,1)^1'): 1}
            True
            sage: vp1.monomial_product(vp2, 2) == {
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)^1(0,1)^1'): 1}
            True
            sage: vp1.monomial_product(vp2, 1) == {}
            True

        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: import sage.libs.symmetrica.all as symmetrica
            sage: for p1, p2 in [([1], [2,1]), ([2,1], [1]), ([1, 1], [1, 1]), ([2, 1], [2, 1]), ([3, 2, 2, 1], [3, 3, 2, 1, 1, 1])]:
            ....:     p1 = Partition(p1)
            ....:     p2 = Partition(p2)
            ....:     vp1 = VectorPartition.from_sage(p1)
            ....:     vp2 = VectorPartition.from_sage(p2)
            ....:     ans1 = symmetrica.mult_monomial_monomial({p1: 1}, {p2: 1}).monomial_coefficients()
            ....:     ans2 = {k.sage_partition(): v for k, v in vp1.monomial_product(vp2).items()}
            ....:     assert ans1 == ans2, (p1, p2, ans1, ans2)
        """
        if type(other) is not VectorPartition:
            raise TypeError

        if not self:
            return {other: 1}
        if not other:
            return {self: 1}

        d = self.degree()
        if other.degree() != d:
            raise ArithmeticError

        # the vector of other multiplicities that we will distribute along
        # the parts of self
        self_mults = [x[-1] for x in self._data]
        other_mults = [x[-1] for x in other._data]
        res = [None] * len(self_mults)
        ans = defaultdict(int)
        for splitting in multiplicity_splitting_rec(self_mults, other_mults, res, 0):
            # splitting tells us how to split the parts of self among the parts of other (+ a rest)
            new_data = defaultdict(list)
            for part, split in zip(self._data, splitting):
                rem = part[-1]
                for j, mj in enumerate(split):
                    if mj:
                        x = tuple(part[k] + other._data[j][k] for k in range(1, d + 1))
                        new_data[x].append(mj)
                        rem -= mj
                if rem:
                    assert rem > 0
                    new_data[part[1:-1]].append(rem)
            for j, mj in enumerate(other_mults):
                if mj:
                    assert mj > 0
                    new_data[other._data[j][1:-1]].append(mj)

            mult = 1
            for k, v in new_data.items():
                mult *= multinomial(*v)
                new_data[k] = sum(v)
            vp = VectorPartition(new_data)
            assert sum(x[0] * x[-1] for x in vp._data) == sum(x[0] * x[-1] for x in self) + sum(x[0] * x[-1] for x in other), (self, other, vp)

            # TODO: this is not seriously efficient
            if n is None or len(vp) <= n:
                ans[vp] += mult
        return ans


def multiplicity_splitting_rec(mult1, mult2, res, i):
    r"""
    Helper for monomial products.

    TESTS::

        sage: from admcycles.symmetric_functions import multiplicity_splitting_rec
        sage: mult1 = [1, 1]
        sage: mult2 = [1]
        sage: for res in multiplicity_splitting_rec(mult1, mult2, [None, None], 0):
        ....:     print(res, mult2)
        [[0], [0]] [1]
        [[0], [1]] [0]
        [[1], [0]] [0]
        sage: assert mult1 == [1, 1] and mult2 == [1]

        sage: for res in multiplicity_splitting_rec(mult2, mult1, [None], 0):
        ....:     print(res, mult1)
        [[0, 0]] [1, 1]
        [[0, 1]] [1, 0]
        [[1, 0]] [0, 1]
        sage: assert mult1 == [1, 1] and mult2 == [1]

        sage: mult1 = [1, 1]
        sage: mult2 = [1, 1]
        sage: for res in multiplicity_splitting_rec(mult1, mult2, [None, None], 0):
        ....:     print(res, mult2)
        [[0, 0], [0, 0]] [1, 1]
        [[0, 0], [0, 1]] [1, 0]
        [[0, 0], [1, 0]] [0, 1]
        [[0, 1], [0, 0]] [1, 0]
        [[0, 1], [1, 0]] [0, 0]
        [[1, 0], [0, 0]] [0, 1]
        [[1, 0], [0, 1]] [0, 0]
        sage: assert mult1 == [1, 1] and mult2 == [1, 1]
    """
    if i == len(mult1):
        yield res
        return
    if not any(mult2):
        for j in range(i, len(mult1)):
            res[j] = [0] * len(mult2)
        yield res
        return

    for split in integer_lists_lex(0, mult1[i], [0] * len(mult2), mult2):
        for j, v in enumerate(split):
            mult2[j] -= v
        res[i] = split
        for remainder in multiplicity_splitting_rec(mult1, mult2, res, i + 1):
            yield res
        for j, v in enumerate(split):
            mult2[j] += v


def base_change_matrix(d, n, basis1, basis2):
    r"""
    INPUT:

    d - dimension

    n - sum

    EXAMPLES::

        sage: from admcycles.symmetric_functions import base_change_matrix
        sage: for (d, n) in [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]:
        ....:     PM = base_change_matrix(d, n, 'p', 'm')
        ....:     EM = base_change_matrix(d, n, 'e', 'm')
        ....:     HM = base_change_matrix(d, n, 'h', 'm')
        ....:     PE = base_change_matrix(d, n, 'p', 'e')
        ....:     HE = base_change_matrix(d, n, 'h', 'e')
        ....:     MP = base_change_matrix(d, n, 'm', 'p')
        ....:     EP = base_change_matrix(d, n, 'e', 'p')
        ....:     HP = base_change_matrix(d, n, 'h', 'p')
        ....:     EH = base_change_matrix(d, n, 'e', 'h')
        ....:     PH = base_change_matrix(d, n, 'p', 'h')
        ....:     assert EM == EP * PM
        ....:     assert HM == HP * PM
        ....:     assert (PH * HM * MP).is_one()
        ....:     assert (PE * EM * MP).is_one()
        ....:     assert ~EP == PE
        ....:     assert ~HP == PH
        ....:     assert ~PM == MP
        ....:     assert ~HE == EH
        ....:     assert HE == HM * MP * PE
        ....:     assert EH == EM * MP * PH
    """
    vps = [VectorPartition(vp) for v in integer_lists_lex(n, n, [0]*d, [n]*d) for vp in fast_vector_partitions(v)]
    vps.sort(reverse=True)
    indices = {vp: i for i, vp in enumerate(vps)}
    ans = matrix(QQ, len(vps))
    f = VectorPartition._base_change(basis1, basis2)

    for vp1 in vps:
        for vp2, coeff in f(vp1).items():
            ans[indices[vp1], indices[vp2]] = coeff

    return ans


def vector_partitions(d, n):
    r"""
    Return the list of vector partitions of degree ``d`` and sum ``n``
    """
    vps = [VectorPartition(vp) for v in integer_lists_lex(n, n, [0]*d, [n]*d) for vp in fast_vector_partitions(v)]
    vps.sort(reverse=True)
    return vps


def partition_partitions(d, n):
    r"""
    Return the list of partition partitions of degree ``d`` and sum ``n``

    EXAMPLES::

        sage: from admcycles.symmetric_functions import partition_partitions
        sage: list(partition_partitions(1, 1))
        [VectorPartition('((1,))^1')]
        sage: list(partition_partitions(2, 1))
        [VectorPartition('((1, 0))^2')]
        sage: list(partition_partitions(1, 2))
        [VectorPartition('(2)^1'), VectorPartition('(1)^2')]
        sage: list(partition_partitions(2, 2))
        [VectorPartition('(1,1)^1'),
         VectorPartition('(2,0)^1'),
         VectorPartition('(1,0)^2')]
        sage: list(partition_partitions(3, 2))
        [VectorPartition('(1,1,0)^1'),
         VectorPartition('(2,0,0)^1'),
         VectorPartition('(1,0,0)^2')]
        sage: list(partition_partitions(2, 3))
        [VectorPartition('(2,1)^1'),
         VectorPartition('(3,0)^1'),
         VectorPartition('(1,1)^1(1,0)^1'),
         VectorPartition('(2,0)^1(1,0)^1'),
         VectorPartition('(1,0)^3')]
    """
    from sage.combinat.partition import Partitions
    partitions = []
    for k in range(1, n+1):
        partitions.append([])
        for dd in range(1, d+1):
            suffix = (0,) * (d - dd)
            for p in Partitions(k, length=dd):
                partitions[-1].append(tuple(map(int, p)) + suffix)
    for sum_split in Partitions(n):
        mult = [0] * n
        for s in sum_split:
            mult[s - 1] += 1
        for v in itertools.product(*[integer_lists_lex(mult[s], mult[s], [0] * len(partitions[s]), [mult[s]] * len(partitions[s])) for s in range(n)]):
            data = []
            for s, (v, parts) in enumerate(zip(v, partitions)):
                for i, j in enumerate(v):
                    if j:
                        data.append((s+1,) + parts[i] + (j,))
            data.sort()
            yield VectorPartition._new(tuple(data))
