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
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ
from sage.matrix.constructor import matrix

from .integer_list import integer_lists_lex, ordered_set_partitions, integer_lists_lex_prev, integer_lists_lex_last, multiset_permutations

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


def dict_pow(t, k, f=None, args=(), kwds={}):
    if k == 0:
        return {}
    if k == 1:
        return t
    ans = t
    # TODO: is fast powering better?
    for i in range(k - 1):
        ans = dict_mul(ans, t, f, args, kwds)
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


def powersum_projection(dic, n, wreath=False, inplace=False):
    r"""
    Projects the expression ``dic`` in the basis of powersum with vectors of sum <= n which
    corresponds to the basis of the symmetric polynomial with n variables.

    EXAMPLES::

        sage: from admcycles.symmetric_functions import powersum_projection, VectorPartition
        sage: dic = {VectorPartition('(2,3)'): 1}
        sage: pp = powersum_projection(dic, 3)
        sage: pp[VectorPartition('(1,0)^2(0,1)^3')]
        1/6
        sage: R = QQ['x0,y0,x1,y1,x2,y2']
        sage: sum(coeff * vp.expand_powersum(R) for vp, coeff in dic.items())
        x0^2*y0^3 + x1^2*y1^3 + x2^2*y2^3
        sage: sum(coeff * vp.expand_powersum(R) for vp, coeff in pp.items())
        x0^2*y0^3 + x1^2*y1^3 + x2^2*y2^3

    TESTS::

        sage: powersum_projection({VectorPartition():1}, 0)
        {VectorPartition(''): 1}
    """
    if not inplace:
        dic = dic.copy()
    for m in range(max((x[0] for vp in dic for x in vp._data), default=0), n, -1):
        for vp, coeff in list(dic.items()):
            if all(x[0] < m for x in vp._data):
                # nothing to do
                continue
            # otherwise replace vp by a combination of smaller things
            assert max(x[0] for x in vp._data) == m
            coeff = dic[vp]
            del dic[vp]
            vp_good_parts = VectorPartition._new(tuple(x for x in vp._data if x[0] < m))
            # TODO: remove check
            vp_good_parts._check()
            vp_projection = {vp_good_parts: QQ.one()}
            # for all others we project and multiply
            for x in vp._data:
                if x[0] < m:
                    continue
                term = dict_pow(VectorPartition._powersum_projection_on_basis(x, wreath), x[-1])
                vp_projection = dict_mul(vp_projection, term)
            dict_add_inplace(dic, vp_projection, coeff)
    return dic


class VectorPartition(SageObject):
    r"""
    VectorPartition.

    A vector partition is a multiset of vectors in `\NN^k` where `\NN` is the set
    of non-negative integers.

    EXAMPLES::

        sage: from admcycles.symmetric_functions import VectorPartition

    Construction from a dictionary whose keys are vectors and values are
    multiplicities::

        sage: VectorPartition({(2,): 3, (1,):1})
        VectorPartition('(2)^3(1)')

    Construction from a list of vectors::

        sage: VectorPartition([(2, 0), (2, 0), (1, 1)])
        VectorPartition('(2,0)^2(1,1)')

    Construction from a string::

        sage: VectorPartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')
        VectorPartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')

    Unit exponents can be omitted::

        sage: VectorPartition('(3,1,1)(1,1,1)^2(2,0,0)')
        VectorPartition('(3,1,1)(1,1,1)^2(2,0,0)')
        sage: VectorPartition('(3,1,1)(1,1,1)^2')
        VectorPartition('(3,1,1)(1,1,1)^2')
        sage: VectorPartition('(3,1,1)^2(1,1,1)')
        VectorPartition('(3,1,1)^2(1,1,1)')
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
            VectorPartition('(3)^2(2)(1)^3')

            sage: import sage.combinat.vector_partition as sage_vp
            sage: VectorPartition.from_sage(sage_vp.VectorPartition([(0,1),(1,0),(1,0)]))
            VectorPartition('(1,0)^2(0,1)')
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
            parts.append('(' + ','.join(map(str, x[1:-1])) + ')' + ('^' + str(x[-1]) if x[-1] != 1 else ''))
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
        Return the multiplicity of the vector ``v`` in this vector partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,1,0)^3(1,2,0)^2(0,2,1)')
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
            sage: VectorPartition([(2, 0), (1, 1)]).is_partition_partition()
            True
            sage: VectorPartition([(2, 0), (0, 2)]).is_partition_partition()
            False
        """
        if not self._data or len(self._data[0]) <= 3:
            return True
        for x in self._data:
            if any(x[i] < x[i + 1] for i in range(1, len(x) - 2)):
                return False
        return True

    def to_partition_partition(self):
        r"""
        Return the partition partition representing this vector partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2, 0)(1,1)^2(0,2)^3(1,0)^4(0,1)^5')
            sage: vp.to_partition_partition()
            VectorPartition('(2,0)^4(1,1)^2(1,0)^9')
        """
        if not self._data:
            return self
        data = {}
        for x in self._data:
            part = tuple(sorted(x[1:-1], reverse=True))
            mult = x[-1]
            if part in data:
                data[part] += mult
            else:
                data[part] = mult
        return VectorPartition(data)

    def is_symmetric(self):
        r"""
        Return whether this vector partition is symmetric.

        A vector partition is *symmetric* if it is invariant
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
            sage: p = VectorPartition('(2)^3(1)').sage_partition()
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
            VectorPartition('(1,0)(0,1)')

            sage: VectorPartition('(1)(2)^2(3)^3') + VectorPartition('(1)(2)(3)(4)')
            VectorPartition('(4)(3)^4(2)^3(1)^2')

            sage: VectorPartition('(1)^1') + VectorPartition('(2)(1)')
            VectorPartition('(2)(1)^2')
            sage: VectorPartition('(2)(1)') + VectorPartition('(1)')
            VectorPartition('(2)(1)^2')
            sage: VectorPartition('') + VectorPartition('(1)')
            VectorPartition('(1)')
            sage: VectorPartition('(1)') + VectorPartition('')
            VectorPartition('(1)')
            sage: VectorPartition('') + VectorPartition('(1)')
            VectorPartition('(1)')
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
        Return the monomial polynomial associated to this vector partition in the
        polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(2,1,0)(1,1,1)')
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
        if sum(x[-1] for x in self._data) > n:
            return R.zero()
        multiplicities = [x[-1] for x in self._data]
        ans = []
        for indices in ordered_set_partitions(multiplicities + [n - sum(multiplicities)]):
            ans.append(prod(gens[i][j]**x[i + 1]
                       for x, x_indices in zip(self._data, indices)
                       for j in x_indices
                       for i in range(k)))
        return R.sum(ans)

    def expand_wreath_monomial(self, R):
        r"""
        Expansion of the wreath monomials in the polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, partition_partitions_d_n
            sage: R = QQ['x0,y0,x1,y1,x2,y2']
            sage: for n in range(1, 5):
            ....:     for vp in partition_partitions_d_n(2, n):
            ....:         print(vp)
            ....:         print(vp.expand_wreath_monomial(R))
            VectorPartition('(1,0)')
            x0 + y0 + x1 + y1 + x2 + y2
            VectorPartition('(1,1)')
            x0*y0 + x1*y1 + x2*y2
            VectorPartition('(2,0)')
            x0^2 + y0^2 + x1^2 + y1^2 + x2^2 + y2^2
            VectorPartition('(1,0)^2')
            x0*x1 + y0*x1 + x0*y1 + y0*y1 + ... + y1*y2
            VectorPartition('(2,1)')
            x0^2*y0 + x0*y0^2 + x1^2*y1 + x1*y1^2 + x2^2*y2 + x2*y2^2
            VectorPartition('(3,0)')
            x0^3 + y0^3 + x1^3 + y1^3 + x2^3 + y2^3
            VectorPartition('(1,1)(1,0)')
            x0*y0*x1 + x0*y0*y1 + x0*x1*y1 + y0*x1*y1 + ... + y1*x2*y2
            VectorPartition('(2,0)(1,0)')
            x0^2*x1 + y0^2*x1 + x0*x1^2 + y0*x1^2 + x0^2*y1 + y0^2*y1 + x0*y1^2 + y0*y1^2 + ... + y1*y2^2
            VectorPartition('(1,0)^3')
            x0*x1*x2 + y0*x1*x2 + x0*y1*x2 + y0*y1*x2 + x0*x1*y2 + y0*x1*y2 + x0*y1*y2 + y0*y1*y2
            VectorPartition('(2,2)')
            x0^2*y0^2 + x1^2*y1^2 + x2^2*y2^2
            VectorPartition('(3,1)')
            x0^3*y0 + x0*y0^3 + x1^3*y1 + x1*y1^3 + x2^3*y2 + x2*y2^3
            VectorPartition('(4,0)')
            x0^4 + y0^4 + x1^4 + y1^4 + x2^4 + y2^4
            VectorPartition('(2,1)(1,0)')
            x0^2*y0*x1 + x0*y0^2*x1 + x0^2*y0*y1 + x0*y0^2*y1 + x0*x1^2*y1 + y0*x1^2*y1 + ... + y1*x2*y2^2
            VectorPartition('(3,0)(1,0)')
            x0^3*x1 + y0^3*x1 + x0*x1^3 + y0*x1^3 + x0^3*y1 + y0^3*y1 + x0*y1^3 + y0*y1^3 + ... + y1*y2^3
            VectorPartition('(1,1)^2')
            x0*y0*x1*y1 + x0*y0*x2*y2 + x1*y1*x2*y2
            VectorPartition('(2,0)(1,1)')
            x0*y0*x1^2 + x0^2*x1*y1 + y0^2*x1*y1 + x0*y0*y1^2 + ... + x1*y1*y2^2
            VectorPartition('(2,0)^2')
            x0^2*x1^2 + y0^2*x1^2 + x0^2*y1^2 + y0^2*y1^2 + ... + y1^2*y2^2
            VectorPartition('(1,1)(1,0)^2')
            x0*y0*x1*x2 + ... + y0*y1*x2*y2
            VectorPartition('(2,0)(1,0)^2')
            x0^2*x1*x2 + ... + y0*y1*y2^2
            VectorPartition('(1,0)^4')
            0
        """
        if not self:
            return R.one()
        if not self.is_partition_partition():
            raise ValueError('expand_wreath_monomial: not a partition partition')
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        if len(self) > n:
            return R.zero()
        parts = [x[1:-1] for x in self._data] + [[0] * k]
        parts_indices = []
        for i, x in enumerate(self._data):
            parts_indices.extend([i] * x[-1])
        parts_indices.extend([len(self._data)] * (n - len(self)))
        assert len(parts_indices) == n
        monomials = []
        for perm_parts_indices in multiset_permutations(parts_indices):
            for perm in itertools.product(*[multiset_permutations(parts[i]) for i in perm_parts_indices]):
                monomials.append(prod(gens[j][i]**perm[i][j] for i in range(n) for j in range(k)))
        return R.sum(monomials)

    def expand_powersum(self, R):
        r"""
        Return the powersum associated to this vector partition in the polynomial
        ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

        Standard powersums::

            sage: R = QQ['x1, x2, x3']
            sage: VectorPartition('(1)').expand_powersum(R)
            x1 + x2 + x3
            sage: VectorPartition('(2)').expand_powersum(R)
            x1^2 + x2^2 + x3^2
            sage: VectorPartition('(3)').expand_powersum(R)
            x1^3 + x2^3 + x3^3

        MacMahon powersums (several sets of variables)::

            sage: R1 = QQ['x1, y1, z1']
            sage: R2 = QQ['x1, y1, z1, x2, y2, z2']
            sage: R3 = QQ['x1, y1, z1, x2, y2, z2, x3, y3, z3']
            sage: VectorPartition('(0,1,0)').expand_powersum(R3)
            y1 + y2 + y3
            sage: VectorPartition('(1,3,2)').expand_powersum(R3)
            x1*y1^3*z1^2 + x2*y2^3*z2^2 + x3*y3^3*z3^2
        """
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        return R.sum(coeff * vp.expand_monomial(R) for vp, coeff in self.powersum_to_monomial(n).items())

    def expand_wreath_powersum(self, R):
        r"""
        Return the wreath powersum associated to this partition partition in the polynomial
        ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

            sage: R = QQ['x1,y1,x2,y2']
            sage: VectorPartition('(1,0)').expand_wreath_powersum(R)
            x1 + y1 + x2 + y2
            sage: VectorPartition('(1,1)').expand_wreath_powersum(R)
            x1*y1 + x2*y2
            sage: VectorPartition('(1,0)^2').expand_wreath_powersum(R)
            x1^2 + 2*x1*y1 + y1^2 + 2*x1*x2 + 2*y1*x2 + x2^2 + 2*x1*y2 + 2*y1*y2 + 2*x2*y2 + y2^2
        """
        if not self:
            return R.one()
        if not self.is_partition_partition():
            raise ValueError('expand_wreath_powersum: not a partition partition')
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        return R.sum(coeff * vp.expand_wreath_monomial(R) for vp, coeff in self.wreath_powersum_to_wreath_monomial(n).items())

    def expand_elementary(self, R):
        r"""
        Return the elementary polynomial associated to this vector partition in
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
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        return R.sum(coeff * vp.expand_monomial(R) for vp, coeff in self.elementary_to_monomial(n).items())

    def expand_homogeneous(self, R):
        r"""
        Return the complete homogeneous polynomial associated to this vector partition
        in the polynomial ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition

            sage: VectorPartition('(1)').expand_homogeneous(QQ['x0,x1,x2'])
            x0 + x1 + x2

            sage: VectorPartition('(2, 1)').expand_homogeneous(QQ['x1,y1,x2,y2,x3,y3,x4,y4'])
            3*x1^2*y1 + 2*x1*y1*x2 + y1*x2^2 + ... + 2*x2*x4*y4 + 2*x3*x4*y4 + 3*x4^2*y4
        """
        if not self:
            return R.one()
        gens, n = self._check_polynomial_ring(R)
        return R.sum(coeff * vp.expand_monomial(R) for vp, coeff in self.homogeneous_to_monomial(n).items())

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
            sage: vp = VectorPartition('(2,0)(1,1)^2')
            sage: _ = vp.wreath_change_of_basis('m', 'p')
            sage: _ = vp.wreath_change_of_basis('p', 'm')
        """
        basis1 = get_basis(basis1)
        basis2 = get_basis(basis2)
        if basis1 not in [BASIS_MONOMIAL, BASIS_POWERSUM] or basis2 not in [BASIS_MONOMIAL, BASIS_POWERSUM]:
            raise ValueError('only monomial and powersum exist for wreath polynomials')
        if basis1 == basis2:
            return {self: ZZ.one()}
        elif basis1 == BASIS_MONOMIAL:
            return self.wreath_monomial_to_wreath_powersum()
        else:
            return self.wreath_powersum_to_wreath_monomial()

    def _multiplicative_to_monomial(self, on_basis, n=None):
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            term = dict_pow(on_basis(x, n), x[-1], VectorPartition.monomial_product, (n,))
            ans = dict_mul(ans, term, VectorPartition.monomial_product, args=(n,))
        return ans

    @staticmethod
    def _powersum_to_monomial_on_basis(x, n):
        return {VectorPartition._new((x[:-1] + (1,),)): ZZ.one()}

    def powersum_to_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this vector partition
        interpreted as a powersum in the monomial basis.

        We simply expand the product of monomials given that `p_{(a_1, a_2,
        \ldots, a_k)} = m_{(a_1, a_2, \ldots, a_k)}`

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(3,1,2)').powersum_to_monomial()
            {VectorPartition('(3,1,2)'): 1}

            sage: VectorPartition('(1,1)(1,0)^2').powersum_to_monomial() == {VectorPartition('(1,1)(1,0)^2'): 2,
            ....:                 VectorPartition('(2,1)(1,0)'): 2, VectorPartition('(2,0)(1,1)'): 1, VectorPartition('(3,1)'): 1}
            True
        """
        return self._multiplicative_to_monomial(self._powersum_to_monomial_on_basis, n)

    def wreath_powersum_to_wreath_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this partition partition
        interpreted as a wreath powersum in the wreath monomial basis.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(3,2,1)').wreath_powersum_to_wreath_monomial()
            {VectorPartition('(3,2,1)'): 1}

            sage: vp = VectorPartition('(1,1)(1,0)^2')
            sage: ans = {VectorPartition('(1,1)^2'): 4,
            ....:        VectorPartition('(2,2)'): 2,
            ....:        VectorPartition('(1,1)(1,0)^2'): 2,
            ....:        VectorPartition('(2,1)(1,0)'): 2,
            ....:        VectorPartition('(2,0)(1,1)'): 1,
            ....:        VectorPartition('(3,1)'): 1}
            sage: vp.wreath_powersum_to_wreath_monomial() == ans
            True
        """
        if not self:
            return {self: ZZ.one()}
        if not self.is_partition_partition():
            raise ValueError('wreath_powersum_to_wreath_monomial: not a partition partition')

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            term = self._powersum_to_monomial_on_basis(x, n)
            assert all(vp.is_partition_partition() for vp in term)
            for _ in range(x[-1]):
                ans = dict_mul(ans, term, VectorPartition.wreath_monomial_product, args=(n,))
        return ans

    @staticmethod
    def _elementary_to_monomial_on_basis(x, n):
        d = len(x) - 2
        return {VectorPartition._new(tuple((1,) + tuple_basis(d, i) + (x[i + 1],) for i in range(d - 1, -1, -1) if x[i + 1])): ZZ.one()}

    def elementary_to_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this vector partition
        interpreted as a powersum in the monomial basis.

        We simply expand the product of monomials given that `e_{(a_1, a_2,
        \ldots, a_k)} = m_{(1,0,0,\ldots,0)^{a_1}), (0,1,0,\ldots,0)^{a_2}, \ldots, (0,0,0,\ldots,1)^{a_k})}`

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition('(3,1,2)').elementary_to_monomial()
            {VectorPartition('(1,0,0)^3(0,1,0)(0,0,1)^2'): 1}
            sage: VectorPartition('(0,0,1)').elementary_to_monomial()
            {VectorPartition('(0,0,1)'): 1}

            sage: vp = VectorPartition('(1,0)(0,1)(1,1)^2')
            sage: ans = vp.elementary_to_monomial()
            sage: R = QQ['x1,y1,x2,y2,x3,y3,x4,y4,x5,y5,x6,y6']
            sage: vp.expand_elementary(R) == sum(coeff * vp2.expand_monomial(R) for vp2, coeff in ans.items())
            True
        """
        return self._multiplicative_to_monomial(self._elementary_to_monomial_on_basis, n)

    @staticmethod
    def _homogeneous_to_monomial_on_basis(x, n):
        return {vp: prod(multinomial(vv)**mult for vv, mult in vp.factored()) for vp in vector_partitions_v(x[1:-1]) if n is None or len(vp) <= n}

    def homogeneous_to_monomial(self, n=None):
        r"""
        Return a dictionary of the expression of this vector partition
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
            ....:     VectorPartition('(3)'): 1,
            ....:     VectorPartition('(2)(1)'): 1,
            ....:     VectorPartition('(1)^3'): 1}
            True

            sage: VectorPartition('(1,1)').homogeneous_to_monomial() == {
            ....:     VectorPartition('(1,1)'): 2,
            ....:     VectorPartition('(1,0)(0,1)'): 1}
            True
            sage: VectorPartition('(1,1)').homogeneous_to_monomial(1) == {
            ....:     VectorPartition('(1,1)'): 2}
            True
        """
        return self._multiplicative_to_monomial(self._homogeneous_to_monomial_on_basis, n)

    def monomial_to_powersum(self, wreath=False):
        r"""
        Return a dictionary of the expression of this vector partition
        interpreted as a monomial in the powersum basis.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(2,1)').monomial_to_powersum()
            {VectorPartition('(2,1)'): 1}
            sage: VectorPartition('(1,0)(0,1)').monomial_to_powersum() == {VectorPartition('(1,0)(0,1)'): 1, VectorPartition('(1,1)'): -1}
            True
            sage: len(VectorPartition('(2,0)(1,1)(0,2)(1,0)(0,1)').monomial_to_powersum())
            46

        And for wreath monomials to wreath powersums::

            sage: VectorPartition('(2,1)').monomial_to_powersum(True)
            {VectorPartition('(2,1)'): 1}
            sage: VectorPartition('(1,1)(1,0)').monomial_to_powersum(True)
            {VectorPartition('(1,1)(1,0)'): 1, VectorPartition('(2,1)'): -1}
            sage: len(VectorPartition('(2,0)(1,1)(1,0)').monomial_to_powersum(True))
            7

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
            x = item.wreath_powersum_to_wreath_monomial() if wreath else item.powersum_to_monomial()
            coeff = remaining[item] / ZZ(x[item])
            if item in ans:
                ans[item] += coeff
            else:
                ans[item] = coeff
            dict_add_inplace(remaining, x, -coeff)
        return ans

    def wreath_monomial_to_wreath_powersum(self):
        return self.monomial_to_powersum(True)

    def _multiplicative_base_change(self, on_basis):
        r"""
        Generic multiplicative base change.

        INPUT:

        - ``on_basis`` - the base change on basis element
        """
        if not self:
            return {self: ZZ.one()}

        ans = {VectorPartition._new(()): ZZ.one()}
        for x in self._data:
            term = on_basis(x)
            for _ in range(x[-1]):
                ans = dict_mul(ans, term)
        return ans

    @staticmethod
    def _elementary_to_powersum_on_basis(x):
        ans = {}
        s = sum(x[1:-1])
        for vp in vector_partitions_v(x[1:-1]):
            ans[vp] = (-1)**(s - len(vp)) * prod((multinomial(v) / ZZ(sum(v)))**m / factorial(m) for v, m in vp.factored())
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
        return self._multiplicative_base_change(self._elementary_to_powersum_on_basis)

    @staticmethod
    def _homogeneous_to_powersum_on_basis(x):
        ans = {}
        for vp in vector_partitions_v(x[1:-1]):
            ans[vp] = prod((multinomial(v) / ZZ(sum(v)))**m / factorial(m) for v, m in vp.factored())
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
        return self._multiplicative_base_change(self._homogeneous_to_powersum_on_basis)

    @staticmethod
    def _powersum_to_elementary_on_basis(x):
        s = sum(x[1:-1])
        coeff = ZZ(-1)**(s + 1) * s / multinomial(x[1:-1])
        ans = {}
        for vp in vector_partitions_v(x[1:-1]):
            ans[vp] = (-1)**(len(vp) + 1) * coeff * factorial(len(vp)) / ZZ(len(vp)) / prod(factorial(m) for _, m in vp.factored())
        return ans

    def powersum_to_elementary(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(1,0)').powersum_to_elementary()
            {VectorPartition('(1,0)'): 1}
            sage: VectorPartition('(2,0)').powersum_to_elementary() == {
            ....:     VectorPartition('(2,0)'): -2,
            ....:     VectorPartition('(1,0)^2'): 1}
            True

            sage: for vp in [VectorPartition('(2,0)'), VectorPartition('(1,1)^2'), VectorPartition('(2,1,1)'), VectorPartition('(3,1,1)')]:
            ....:     expr = dict_linear_combination((u.elementary_to_powersum(), coeff) for u, coeff in vp.powersum_to_elementary().items())
            ....:     assert expr == {vp: 1}, (vp, expr)
        """
        return self._multiplicative_base_change(self._powersum_to_elementary_on_basis)

    @staticmethod
    def _homogeneous_to_elementary_on_basis(x):
        s = sum(x[1:-1])
        ans = {}
        for vp in vector_partitions_v(x[1:-1]):
            ans[vp] = ZZ(-1)**(s + len(vp)) * multinomial(*[y[-1] for y in vp._data])
        return ans

    def homogeneous_to_elementary(self):
        return self._multiplicative_base_change(self._homogeneous_to_elementary_on_basis)

    @staticmethod
    def _powersum_to_homogeneous_on_basis(x):
        s = sum(x[1:-1])
        coeff = ZZ(s) / multinomial(x[1:-1])
        ans = {}
        for vp in vector_partitions_v(x[1:-1]):
            ans[vp] = ZZ(-1)**(len(vp) + 1) * coeff * factorial(len(vp)) / ZZ(len(vp)) / prod(factorial(m) for _, m in vp.factored())
        return ans

    def powersum_to_homogeneous(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition, dict_linear_combination
            sage: VectorPartition('(1,0)').powersum_to_homogeneous()
            {VectorPartition('(1,0)'): 1}
            sage: VectorPartition('(2,0)').powersum_to_homogeneous() == {
            ....:     VectorPartition('(2,0)'): 2,
            ....:     VectorPartition('(1,0)^2'): -1}
            True

            sage: for vp in [VectorPartition('(2,0)'), VectorPartition('(1,1)^2'), VectorPartition('(2,1,1)'), VectorPartition('(3,1,1)')]:
            ....:     expr = dict_linear_combination((u.homogeneous_to_powersum(), coeff) for u, coeff in vp.powersum_to_homogeneous().items())
            ....:     assert expr == {vp: 1}, (vp, expr)
        """
        return self._multiplicative_base_change(self._powersum_to_homogeneous_on_basis)

    # NOTE: base change is exactly the same
    elementary_to_homogeneous = homogeneous_to_elementary

    #########
    # Other #
    #########

    @staticmethod
    def _powersum_projection_on_basis(x, wreath=False):
        r"""
        TESTS::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: VectorPartition._powersum_projection_on_basis((3r, 3r, -1r))
            {VectorPartition('(1)^3'): -1/2, VectorPartition('(2)(1)'): 3/2}

            sage: VectorPartition._powersum_projection_on_basis((1r, 1r, 0r, 0r, -1r), True)
            sage: VectorPartition._powersum_projection_on_basis((5r, 2r, 2r, 1r, -1r), True)
        """
        # NOTE: this ignores the multiplicity x[-1]
        s = x[0]
        d = len(x) - 2
        data = tuple((1,) + tuple_basis(d, i) + (x[i + 1],) for i in range(d - 1, -1, -1) if x[i + 1])
        zero = VectorPartition._new(data).monomial_to_powersum(wreath)
        vp = VectorPartition._new((x[:-1] + (1,),))
        assert vp in zero, (zero, vp)
        assert s * zero[vp] == (-1) ** (s + 1) * multinomial(x[1:-1])
        del zero[vp]
        return {vp: QQ(-1)**s * QQ(s) / multinomial(list(map(ZZ, x[1:-1]))) * coeff  for vp, coeff in zero.items()}

    def monomial_product(self, other, n=None):
        r"""
        Given two vector partitions ``m1`` and ``m2`` return the product of the
        corresponding MacMahon monomials.

        INPUT:

        - ``n`` -- ``None`` or a positive integer (the number of variables)

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp1 = VectorPartition('(2,1)')
            sage: vp2 = VectorPartition('(2,2)(0,1)')
            sage: vp1.monomial_product(vp2) == {
            ....:            VectorPartition('(2,2)(2,1)(0,1)'): 1,
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)(0,1)'): 1}
            True
            sage: vp1.monomial_product(vp2, 3) == {
            ....:            VectorPartition('(2,2)(2,1)(0,1)'): 1,
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)(0,1)'): 1}
            True
            sage: vp1.monomial_product(vp2, 2) == {
            ....:            VectorPartition('(2,2)^2'): 2,
            ....:            VectorPartition('(4,3)(0,1)'): 1}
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

    def unsymmetrizations(self):
        r"""
        Iterator through the vector partition in the wreat orbit of this partition partition.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: list(VectorPartition('(1,0)').unsymmetrizations())
            [VectorPartition('(0,1)'), VectorPartition('(1,0)')]
            sage: list(VectorPartition('(1,1)^2').unsymmetrizations())
            [VectorPartition('(1,1)^2')]
            sage: list(VectorPartition('(1,0)^3').unsymmetrizations())
            [VectorPartition('(0,1)^3'),
             VectorPartition('(1,0)(0,1)^2'),
             VectorPartition('(1,0)^2(0,1)'),
             VectorPartition('(1,0)^3')]
        """
        if not self:
            yield self
            return
        if not self.is_partition_partition():
            raise ValueError('expand_wreath_monomial: not a partition partition')
        k = len(self._data[0]) - 2
        parts = [x[1:-1] for x in self._data]
        perm_parts = [list(multiset_permutations(part)) for part in parts]
        perm_parts_indices = [range(len(pp)) for pp in perm_parts]
        for selection in itertools.product(*[itertools.combinations_with_replacement(ppi, x[-1]) for x, ppi in zip(self._data, perm_parts_indices)]):
            yield VectorPartition([perm_parts[i][j] for i in range(len(parts)) for j in selection[i]])

    def wreath_monomial_product(self, other, n=None):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import VectorPartition
            sage: vp = VectorPartition('(1,0)')
            sage: ans = {VectorPartition('(1,1)'): 2, VectorPartition('(1,0)^2'): 2, VectorPartition('(2,0)'): 1}
            sage: vp.wreath_monomial_product(vp) == ans
            True
        """
        # TODO: do something less naive than filtering here!
        ans = {}
        for vp1, vp2 in itertools.product(self.unsymmetrizations(), other.unsymmetrizations()):
            dict_add_inplace(ans, {vp: coeff for vp, coeff in vp1.monomial_product(vp2, n).items() if vp.is_partition_partition()})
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


def list_add_inplace(l1, l2, coeff=1):
    assert len(l1) == len(l2)
    for i in range(len(l1)):
        l1[i] += coeff * l2[i]


def list_sub_inplace(l1, l2, coeff=1):
    assert len(l1) == len(l2)
    for i in range(len(l1)):
        l1[i] -= coeff * l2[i]


def vector_partitions_v(v):
    r"""
    Return the list of vector partitions with sum ``v``

    EXAMPLES::

        sage: from admcycles.symmetric_functions import vector_partitions_v
        sage: list(vector_partitions_v((1, 1)))
        [VectorPartition('(1,1)'), VectorPartition('(1,0)(0,1)')]
        sage: list(vector_partitions_v((2, 0)))
        [VectorPartition('(2,0)'), VectorPartition('(1,0)^2')]
        sage: list(vector_partitions_v((0, 2)))
        [VectorPartition('(0,2)'), VectorPartition('(0,1)^2')]
        sage: list(vector_partitions_v((2, 2)))
        [VectorPartition('(2,2)'),
         VectorPartition('(2,1)(0,1)'),
         VectorPartition('(1,2)(1,0)'),
         VectorPartition('(2,0)(0,2)'),
         VectorPartition('(2,0)(0,1)^2'),
         VectorPartition('(1,1)^2'),
         VectorPartition('(1,1)(1,0)(0,1)'),
         VectorPartition('(0,2)(1,0)^2'),
         VectorPartition('(1,0)^2(0,1)^2')]

    TESTS::

        sage: from admcycles.symmetric_functions import vector_partitions_v, VectorPartition
        sage: vps = list(vector_partitions_v((2, 2, 1)))
        sage: assert VectorPartition('(1,0,1)(0,2,0)(1,0,0)') in vps

    """
    if not isinstance(v, (tuple, list)) or not all(isinstance(i, numbers.Integral) and i >= 0 for i in v):
        raise ValueError

    if not any(v):
        yield VectorPartition()
        return

    v = tuple(map(int, v))
    d = len(v)
    n = sum(v)
    v0 = list(v)
    sums = [n]
    parts = [v0]
    mults = [1]
    remainder = [0] * d
    while True:
        data = [(s,) + tuple(x) + (m,) for s, x, m in zip(reversed(sums), reversed(parts), reversed(mults))]
        vp = VectorPartition._new(tuple(data))
        assert vp.sum() == v
        yield vp

        # remove all parts with sum one
        while sums and sums[-1] == 1:
            list_add_inplace(remainder, parts[-1], mults[-1])
            sums.pop()
            parts.pop()
            mults.pop()
        if not sums:
            return

        # remove the smallest part (without multiplicity)
        list_add_inplace(remainder, parts[-1])
        if mults[-1] > 1:
            s = sums[-1]
            x = parts[-1][:]
            mults[-1] -= 1
        else:
            s = sums.pop()
            x = parts.pop()
            mults.pop()

        # now add the largest possible parts smaller than x (which has sum s)
        # up to remainder
        m = sum(remainder)
        while m:
            assert sum(remainder) == m
            assert sum(x) == s
            if s > m:
                # we need to decrease the sum of next part, we can directly use remainder
                parts.append(remainder)
                sums.append(m)
                mults.append(1)
                remainder = [0] * d
                break

            i = 0
            while i < d and x[i] <= remainder[i]:
                i += 1
            if i == d:
                # have x <= remainder
                if not integer_lists_lex_prev(x, s, s, remainder):
                    assert s > 1
                    s = s - 1
                    integer_lists_lex_last(x, s, s, remainder)
            else:
                # TODO: this is really not optimal. One just need to find
                # the previous lexicographic x smaller than ceiling
                ceiling = [max(x[i], remainder[i]) for i in range(d)]
                found = False
                while integer_lists_lex_prev(x, s, s, ceiling):
                    if all(x[i] <= remainder[i] for i in range(d)):
                        found = True
                        break
                if not found:
                    s = s - 1
                    integer_lists_lex_last(x, s, s, remainder)
            mult = min(i // j for i, j in zip(remainder, x) if j)
            assert mult > 0
            parts.append(x[:])
            sums.append(s)
            mults.append(mult)
            list_sub_inplace(remainder, x, mult)
            m -= mult * s


def vector_partitions_d_n(d, n):
    r"""
    Iterator through the vector partitions with given degree ``d`` and sum sum ``n``.

    EXAMPLES::

        sage: from admcycles.symmetric_functions import vector_partitions_d_n
        sage: list(vector_partitions_d_n(1, 2))
        [VectorPartition('(2)'), VectorPartition('(1)^2')]
        sage: list(vector_partitions_d_n(2, 1))
        [VectorPartition('(1,0)'), VectorPartition('(0,1)')]
        sage: list(vector_partitions_d_n(2, 2))
        [VectorPartition('(2,0)'),
         VectorPartition('(1,1)'),
         VectorPartition('(0,2)'),
         VectorPartition('(1,0)^2'),
         VectorPartition('(1,0)(0,1)'),
         VectorPartition('(0,1)^2')]
    """
    if not isinstance(n, numbers.Integral) or not isinstance(d, numbers.Integral) or n < 0 or d < 0:
        raise ValueError('vector_partitions_d_n: d and n must be non-negative integers')
    n = int(n)
    d = int(d)
    if n == 0:
        yield VectorPartition()
        return
    if d == 0:
        return

    v0 = [n] + [0] * (d - 1)
    sums = [n]
    parts = [v0]
    mults = [1]
    while True:
        data = [(s,) + tuple(x) + (m,) for s, x, m in zip(reversed(sums), reversed(parts), reversed(mults))]
        vp = VectorPartition._new(tuple(data))
        yield vp

        m = 0  # remaining sum sum
        # remove all parts [0, 0, ..., 1]
        if sums[-1] == 1 and parts[-1][-1] == 1:
            m += mults[-1]
            sums.pop()
            parts.pop()
            mults.pop()
        if not sums:
            return

        # remove the smallest part (without multiplicity)
        if mults[-1] > 1:
            mults[-1] -= 1
            m += sums[-1]
            x = parts[-1][:]
            s = sums[-1]
        else:
            x = parts.pop()
            s = sums.pop()
            m += s
            mults.pop()

        # now add the largest possible parts smaller than x (which has sum s)
        # up to total sum m
        if not integer_lists_lex_prev(x, s, s, [s] * d):
            assert s > 1
            x = [s - 1] + [0] * (d - 1)
            s = s - 1
        parts.append(x)
        sums.append(s)
        mults.append(m // s)
        m -= s * (m // s)

        assert m < s

        if m:
            parts.append([m] + [0] *  (d - 1))
            sums.append(m)
            mults.append(1)


def partition_partitions_d_n(d, n):
    r"""
    Return the list of partition partitions of degree ``d`` and sum ``n``

    EXAMPLES::

        sage: from admcycles.symmetric_functions import partition_partitions_d_n
        sage: list(partition_partitions_d_n(1, 1))
        [VectorPartition('(1)')]
        sage: list(partition_partitions_d_n(2, 1))
        [VectorPartition('(1,0)')]
        sage: list(partition_partitions_d_n(1, 2))
        [VectorPartition('(2)'), VectorPartition('(1)^2')]
        sage: list(partition_partitions_d_n(2, 2))
        [VectorPartition('(1,1)'),
         VectorPartition('(2,0)'),
         VectorPartition('(1,0)^2')]
        sage: list(partition_partitions_d_n(3, 2))
        [VectorPartition('(1,1,0)'),
         VectorPartition('(2,0,0)'),
         VectorPartition('(1,0,0)^2')]
        sage: list(partition_partitions_d_n(2, 3))
        [VectorPartition('(2,1)'),
         VectorPartition('(3,0)'),
         VectorPartition('(1,1)(1,0)'),
         VectorPartition('(2,0)(1,0)'),
         VectorPartition('(1,0)^3')]
    """
    from sage.combinat.partition import Partitions
    partitions = []
    for k in range(1, n + 1):
        partitions.append([])
        for dd in range(1, d + 1):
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
                        data.append((s + 1,) + parts[i] + (j,))
            data.sort()
            yield VectorPartition._new(tuple(data))

def base_change_matrix(d, n, basis1, basis2):
    r"""
    INPUT:

    d - dimension

    n - sum

    EXAMPLES::

        sage: from admcycles.symmetric_functions import base_change_matrix
        sage: base_change_matrix(2, 3, 'p', 'm')
        [1 0 0 0 0 0 0 0 0 0 0 0 0 0]
        [0 1 0 0 0 0 0 0 0 0 0 0 0 0]
        [0 0 1 0 0 0 0 0 0 0 0 0 0 0]
        [0 0 0 1 0 0 0 0 0 0 0 0 0 0]
        [1 0 0 0 1 0 0 0 0 0 0 0 0 0]
        [0 1 0 0 0 1 0 0 0 0 0 0 0 0]
        [0 1 0 0 0 0 1 0 0 0 0 0 0 0]
        [0 0 1 0 0 0 0 1 0 0 0 0 0 0]
        [0 0 1 0 0 0 0 0 1 0 0 0 0 0]
        [0 0 0 1 0 0 0 0 0 1 0 0 0 0]
        [1 0 0 0 3 0 0 0 0 0 6 0 0 0]
        [0 1 0 0 0 1 2 0 0 0 0 2 0 0]
        [0 0 1 0 0 0 0 2 1 0 0 0 2 0]
        [0 0 0 1 0 0 0 0 0 3 0 0 0 6]
    """
    vps = list(vector_partitions_d_n(d, n))
    indices = {vp: i for i, vp in enumerate(vps)}
    ans = matrix(QQ, len(vps))
    for vp1 in vps:
        for vp2, coeff in vp1.change_of_basis(basis1, basis2).items():
            ans[indices[vp1], indices[vp2]] = coeff
    return ans

def wreath_base_change_matrix(d, n, basis1, basis2):
    r"""
    INPUT:

    d - dimension

    n - sum

    EXAMPLES::

        sage: from admcycles.symmetric_functions import wreath_base_change_matrix
        sage: wreath_base_change_matrix(2, 3, 'p', 'm')
        [1 0 0 0 0]
        [0 1 0 0 0]
        [1 0 1 0 0]
        [1 1 0 1 0]
        [3 1 6 3 6]
    """
    pps = list(partition_partitions_d_n(d, n))
    indices = {pp: i for i, pp in enumerate(pps)}
    ans = matrix(QQ, len(pps))
    for pp1 in pps:
        for pp2, coeff in pp1.wreath_change_of_basis(basis1, basis2).items():
            ans[indices[pp1], indices[pp2]] = coeff
    return ans
