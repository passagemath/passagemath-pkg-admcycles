from collections import defaultdict

from sage.structure.sage_object import SageObject
from sage.arith.misc import multinomial
from sage.misc.misc_c import prod
from sage.rings.polynomial.polydict import ETuple

from .integer_list import integer_lists_lex, ordered_set_partitions


def to_exp(l):
    d = defaultdict(int)
    for v in l:
        d[v] += 1
    return d


def dict_product(d1, d2, f):
    # TODO: avoid computing f(mp1,mp2) and f(mp2,mp1)
    ans = {}
    for mp1, coeff1 in d1.items():
        for mp2, coeff2 in d2.items():
            for mp, coeff in f(mp1, mp2).items():
                if mp in ans:
                    ans[mp] += coeff1 * coeff2 * coeff
                else:
                    ans[mp] = coeff1 * coeff2 * coeff
    return ans


class Multipartition(SageObject):
    r"""
    Multipartition.

    A multipartition is a multiset of vectors in `\NN^k` where `\NN` is the set
    of non-negative integers.

    EXAMPLES::

        sage: from admcycles.symmetric_functions import Multipartition

    Construction from a dictionary whose keys are vectors and values are
    multiplicities::

        sage: Multipartition({(2,): 3, (1,):1})
        Multipartition('(2)^3(1)^1')

    Construction from a list of vectors::

        sage: Multipartition([(2, 0), (2, 0), (1, 1)])
        Multipartition('(2,0)^2(1,1)^1')

    Construction from a string::

        sage: Multipartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')
        Multipartition('(3,1,1)^2(1,1,1)^3(1,0,0)^2(0,1,0)^2')
    """
    # Multipartition._data holds a list of tuples
    # (sum, value1, value2, ..., valuek, multiplicity)
    # where sum = value1 + value2 + ... + valuek
    # sum is redundant but is convenient for ordering and addition
    __slots__ = ['_data', '_hash']
    def __init__(self, data, check=True):
        if not data:
            self._data = []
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
                data = data[1:].split('(')
                if not all(x.count(')^') == 1 for x in data):
                    raise ValueError('invalid input string')
                data = [x.split(')^') for x in data]
                data = {tuple(map(int, x[0].split(','))): int(x[1]) for x in data}
        elif not isinstance(data, dict):
            raise TypeError('invalid input')

        self._data = [(int(sum(v)),) + tuple(map(int, v)) + (int(data[v]),) for v in data]
        self._data.sort(reverse=True)
        self._data = tuple(self._data)
        if check:
            self._check()

    @staticmethod
    def from_sage(partition):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition
            sage: Multipartition.from_sage(Partition([3,3,2,1,1,1]))
            Multipartition('(3)^2(2)^1(1)^3')
        """
        data = []
        for value, multiplicity in partition.to_exp_dict().items():
            data.append((value, value, multiplicity))
        data.sort(reverse=True)
        return Multipartition._new(data)

    @staticmethod
    def _new(data):
        ans = Multipartition.__new__(Multipartition)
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
            if self._data[i][:-1] <= self._data[i+1][:-1]:
                raise ValueError('invalid order')

    def __bool__(self):
        return bool(self._data)

    def _repr_(self):
        parts = []
        for x in self._data:
            parts.append('(' + ','.join(map(str, x[1:-1])) + ')^' + str(x[-1]))
        return 'Multipartition(\'{}\')'.format(''.join(parts))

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

    def __getitem__(self, i):
        return self._data[i]

    def degree(self):
        if not self._data:
            return 0
        return len(self._data[0]) - 2

    def __len__(self):
        return sum(x[-1] for x in self._data)

    def flat_iterator(self):
        for x in self._data:
            part = x[1:-1]
            for i in range(x[-1]):
                yield part

    def is_strict(self):
        r"""
        Return whether this multipartition is strict.

        A multipartition is *strict* if its parts are weakly
        decreasing vectors (e.g partitions).

        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition
            sage: Multipartition([(2, 0), (1, 1)]).is_strict()
            True
            sage: Multipartition([(2, 0), (0, 2)]).is_strict()
            False
        """
        if not self._data or len(self._data[0]) == 2:
            return True
        for x in self._data:
            if any(x[i] < x[i+1] for i in range(1, len(x) - 2)):
                return False
        return True

    def flat(self):
        if not self._data:
            return []
        if len(self._data[0]) != 3:
            raise ValueError
        l = []
        for v, _, mult in self._data:
            l.extend([v] * mult)
        return l

    def sage(self):
        r"""
        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition
            sage: p = Multipartition('(2)^3(1)^1').sage()
            sage: p
            [2, 2, 2, 1]
            sage: p.centralizer_size()
            48
        """
        from sage.combinat.partition import Partition
        return Partition(self.flat())

    def linear_combination(self, other, a=1, b=1):
        r"""
        TESTS::

            sage: from admcycles.symmetric_functions import Multipartition

            sage: Multipartition('(1)^1(1)^1') + Multipartition('(2)^1(1)^1')
            Multipartition('(2)^1(1)^2')
            sage: Multipartition('(2)^1(1)^1') + Multipartition('(1)^1')
            Multipartition('(2)^1(1)^2')
            sage: Multipartition('') + Multipartition('(1)^1')
            Multipartition('(1)^1')
            sage: Multipartition('(1)^1') + Multipartition('')
            Multipartition('(1)^1')
            sage: Multipartition('') + Multipartition('(1)^1')
            Multipartition('(1)^1')
        """
        if type(self) is not type(other):
            raise TypeError
        sd = self._data
        od = other._data
        if not sd and b == 1:
            return other
        if not od and a == 1:
            return self

        p = Multipartition.__new__(Multipartition)
        if not sd:
            p._data = [x[:-1] + (b * x[-1],) for x in od]
            p._data = tuple(p._data)
            return p
        if not od:
            p._data = [x[:-1] + (a * x[-1],) for x in sd]
            p._data = tuple(p._data)
            return p

        new_data = []
        i = 0
        j = 0
        while i < len(sd) and j < len(od):
            if len(sd[i]) != len(od[j]):
                raise ValueError('multi partitions of different order')
            if sd[i][:-1] == od[j][:-1]:
                x = sd[i][:-1]
                m = a * sd[i][-1] + b * od[j][-1]
                new_data.append(x + (m,))
                i += 1
                j += 1
            elif sd[i][:-1] > od[j][:-1]:
                if a == 1:
                    new_data.append(sd[i])
                else:
                    new_data.append(sd[i][:-1] + (a * sd[i][-1],))
                i += 1
            else:
                if b == 1:
                    new_data.append(od[j])
                else:
                    new_data.append(od[j][:-1] + (b * od[j][-1],))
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

        p = Multipartition.__new__(Multipartition)
        p._data = tuple(new_data)
        return p

    def __add__(self, other):
        return self.linear_combination(other, 1, 1)

    def __sub__(self, other):
        return self.linear_combination(other, 1, -1)

    def _check_polynomial_ring(self, R):
        if not self:
            return
        k = len(self._data[0]) - 2
        gens = R.gens()
        if len(gens) % k != 0:
            raise ValueError('invalid polynomial ring')
        n = len(gens) // k
        gens = [gens[i::k] for i in range(n)]
        multiplicities = [x[-1] for x in self._data]
        if sum(multiplicities) > n:
            raise ValueError('not enough variables in polynomial ring')
        return gens, n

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

            sage: from admcycles.symmetric_functions import Multipartition
            sage: mp = Multipartition('(2,1,0)^1(1,1,1)^1')
            sage: R = PolynomialRing(QQ, 'x1,y1,z1,x2,y2,z2,x3,y3,z3')
            sage: poly = mp.expand_monomial(R)
            sage: poly
            x1*y1*z1*x2^2*y2 + x1^2*y1*x2*y2*z2 + x1*y1*z1*x3^2*y3 + x2*y2*z2*x3^2*y3 + x1^2*y1*x3*y3*z3 + x2^2*y2*x3*y3*z3
            sage: poly.subs(x1=1, y1=1, z1=1, x2=1, y2=1, z2=1, x3=1, y3=1, z3=1)
            6
            sage: mp.expand_monomial_num_terms()
            6
        """
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        multiplicities = [x[-1] for x in self._data]
        ans = []
        for indices in ordered_set_partitions(multiplicities + [n - sum(multiplicities)]):
            ans.append(prod(gens[i][j]**x[i+1] for x, x_indices in zip(self._data, indices)
                                               for j in x_indices
                                               for i in range(k)))
        return R.sum(ans)


    def expand_powersum(self, R):
        r"""
        Return the powersum associated to this multipartition in the polynomial
        ring ``R``.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition

        Standard powersums::

            sage: R = QQ['x1, x2, x3']
            sage: Multipartition('(1)^1').expand_powersum(R)
            x1 + x2 + x3
            sage: Multipartition('(2)^1').expand_powersum(R)
            x1^2 + x2^2 + x3^2
            sage: Multipartition('(3)^1').expand_powersum(R)
            x1^3 + x2^3 + x3^3

        MacMahon powersums (several sets of variables)::

            sage: R = QQ['x1, y1, z1, x2, y2, z2, x3, y3, z3']
            sage: Multipartition('(0,1,0)^1').expand_powersum(R)
            y1 + y2 + y3
            sage: Multipartition('(1,3,2)^1').expand_powersum(R)
            x1*y1^3*z1^2 + x2*y2^3*z2^2 + x3*y3^3*z3^2

        The powersum is a multiplicative basis::

            sage: mp1 = Multipartition('(2,1,0)^1')
            sage: mp2 = Multipartition('(1,1,1)^1')
            sage: mp1.expand_powersum(R) * mp2.expand_powersum(R) == (mp1 + mp2).expand_powersum(R)
            True
        """
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)
        ans = []
        for x in self._data:
            ans.append(R.sum(R.prod(gens[i][j]**x[i+1] for i in range(k)) for j in range(n)) ** x[-1])
        return R.prod(ans)

    def expand_elementary(self, R):
        if not self:
            return R.one()
        k = len(self._data[0]) - 2
        gens, n = self._check_polynomial_ring(R)

    def powersum_to_monomial_dict(self):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a powersum in the monomial basis.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition
            sage: R = QQ['x1,y1,x2,y2,x3,y3,x4,y4,x5,y5']
            sage: Multipartition('(1,1,1)^1').powersum_to_monomial_dict()

            sage: mp = Multipartition('(2,0)^1(0,2)^1(1,1)^2')
            sage: ans = mp.powersum_to_monomial_dict()
            sage: mp.expand_powersum(R) == sum(coeff * mp2.expand_monomial(R) for mp2, coeff in ans.items())
            True
        """
        if not self:
            return {self: 1}

        ans = {Multipartition._new(()): 1}
        for x in self._data:
            for _ in range(x[-1]):
                ans = dict_product(ans, {Multipartition._new((x[:-1] + (1,),)): 1}, Multipartition.monomial_product)
        return ans

    def monomial_to_powersum(mp):
        r"""
        Return a dictionary of the expression of this multipartition
        interpreted as a monomial in the powersum basis.
        """

    def monomial_product(self, other):
        r"""
        Given two multi-partitions ``m1`` and ``m2`` return the product of the
        corresponding MacMahon monomials.

        EXAMPLES::

            sage: from admcycles.symmetric_functions import Multipartition, monomial_product
            sage: mp1 = Multipartition('(2,1)^1')
            sage: mp2 = Multipartition('(2,2)^1(0,1)^1')
            sage: mp1.monomial_product(mp2) == {
            ....:            Multipartition('(2,2)^1(2,1)^1(0,1)^1'): 1,
            ....:            Multipartition('(2,2)^2'): 2,
            ....:            Multipartition('(4,3)^1(0,1)^1'): 1}
            True

        TESTS::

            sage: from admcycles.symmetric_functions import Multipartition, monomial_product
            sage: import sage.libs.symmetrica.all as symmetrica
            sage: for p1, p2 in [([1], [2,1]), ([2,1], [1]), ([1, 1], [1, 1]), ([2, 1], [2, 1]), ([3, 2, 2, 1], [3, 3, 2, 1, 1, 1])]:
            ....:     p1 = Partition(p1)
            ....:     p2 = Partition(p2)
            ....:     mp1 = Multipartition.from_sage(p1)
            ....:     mp2 = Multipartition.from_sage(p2)
            ....:     ans1 = symmetrica.mult_monomial_monomial({p1: 1}, {p2: 1}).monomial_coefficients()
            ....:     ans2 = {k.sage(): v for k, v in mp1.monomial_product(mp2).items()}
            ....:     assert ans1 == ans2, (p1, p2, ans1, ans2)
        """
        if type(other) is not Multipartition:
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
            mp = Multipartition(new_data)
            assert sum(x[0] * x[-1] for x in mp._data) == sum(x[0] * x[-1] for x in self) + sum(x[0] * x[-1] for x in other), (self, other, mp)
            ans[mp] += mult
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



