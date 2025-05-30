import itertools
from admcycles.admcycles import list_strata
from admcycles.tautological_ring import TautologicalRing
from sage.arith.misc import bernoulli
from sage.functions.other import factorial
from sage.misc.misc_c import prod
from sage.rings.integer_ring import ZZ
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.rational_field import QQ
from functools import lru_cache
try:
    from functools import cached_property
except ImportError:
    # For Python < 3.8, implement a simple cached_property
    class cached_property:
        def __init__(self, func):
            self.func = func
            self.attrname = None
            self.__doc__ = func.__doc__
        
        def __set_name__(self, owner, name):
            if self.attrname is None:
                self.attrname = name
            elif name != self.attrname:
                raise RuntimeError(f"Cannot assign the same cached_property to two different names ({self.attrname!r} and {name!r}).")
        
        def __get__(self, instance, owner=None):
            if instance is None:
                return self
            if self.attrname is None:
                raise TypeError("Cannot use cached_property instance without calling __set_name__ on it.")
            try:
                cache = instance.__dict__
            except AttributeError:
                msg = f"No '__dict__' attribute on {type(instance).__name__!r} instance to cache {self.attrname!r} property."
                raise TypeError(msg) from None
            val = cache.get(self.attrname, None)
            if val is None:
                val = self.func(instance)
                try:
                    cache[self.attrname] = val
                except TypeError:
                    msg = f"The '__dict__' attribute on {type(instance).__name__!r} instance does not support item assignment for caching {self.attrname!r} property."
                    raise TypeError(msg) from None
            return val


@lru_cache(maxsize=1024)
def cached_bernoulli(n):
    """cached bernoulli"""
    return bernoulli(n)


@lru_cache(maxsize=1024)
def cached_factorial(n):
    """cached factorial"""
    return factorial(n)


@lru_cache(maxsize=1024)
def ch_dim(ch_tuple):
    """
    INPUT:

    * ch_tuple: the chern character tuple (a_1,...a_n) which represents ch_1^a_1*...ch_n^a_n

    OUTPUT:

    codimension of the chern character class

    EXAMPLES:
        sage: from admcycles.hodge_recursion import ch_dim
        sage: ch_dim((1, 2))
        5
        sage: ch_dim((1, 0, 0))
        1
        sage: ch_dim(())
        0
    """
    return sum((i + 1) * e_i for i, e_i in enumerate(ch_tuple))


@lru_cache(maxsize=None)
def dim_check(g, m, ch_tuple, kappa_tuple, psi_tuple):
    """
    INPUT:

    * g: genus
    * n: number of markings
    * ch_tuple: the chern character tuple (b1,...bn) which represents ch_1^b1*...ch_n^bn
    * kappa_tuple: the kappa tuple (b1,...bm) which represents kappa_1^b1*...kappa_m^bn
    * psi_tuple: the psi tuple (d1,...dn) which represents psi_1^d1*...psi_m^dn

    OUTPUT:

    True if codimension of the cycle class = dimension of \bar{M}_{g,n}, false otherwise

    EXAMPLES::

       sage: from admcycles.hodge_recursion import dim_check
       sage: dim_check(2, 1, (4,), (), ())
       True
       sage: dim_check(2, 1, (3,), (), (1,))
       True
       sage: dim_check(2, 1, (1,), (2,), (1,))
       True
       sage: dim_check(2, 1, (0, 2), (), ())
       True
       sage: dim_check(0, 3, (1,), (), ())
       False
       sage: dim_check(1, 1, (1,), (1,), ())
       False
    """
    # ch_dim = sum(i for i in ch_tuple)
    kappa_dim = sum((i + 1) * e_i for i, e_i in enumerate(kappa_tuple))
    psi_dim = sum(j for j in psi_tuple)
    return 3 * g - 3 + m == ch_dim(ch_tuple) + kappa_dim + psi_dim


@lru_cache(maxsize=16384)
def normalize(num_tuple):
    """
    Delete trailing zeros in a tuple.

    EXAMPLES::

        sage: from admcycles.hodge_recursion import normalize
        sage: normalize((1, 0, 0, 0))
        (1,)
        sage: normalize((1, 0, 0, 2, 4, 0))
        (1, 0, 0, 2, 4)
        sage: normalize(())
        ()
        sage: normalize((0,))
        ()
    """
    if not num_tuple or all(num <= 0 for num in num_tuple):
        return ()
    else:
        for index in range(len(num_tuple) - 1, -1, -1):
            if num_tuple[index] != 0:
                return num_tuple[:index + 1]


@lru_cache(maxsize=16384)
def first_non_zero(psi_tuple):
    """
    Find the first position where the tuple is nonzero

    EXAMPLES::

        sage: from admcycles.hodge_recursion import first_non_zero
        sage: first_non_zero(())
        0
        sage: first_non_zero((0,))
        1
        sage: first_non_zero((0,0,1,0,5))
        2
    """
    if not psi_tuple or all(num == 0 for num in psi_tuple):
        return len(psi_tuple)
    else:
        for index in range(len(psi_tuple)):
            if psi_tuple[index] != 0:
                return index


@lru_cache(maxsize=None)
def psi_split(part_tuple, psi_tuple):
    """
    INPUT:

    * part_tuple records the splitting position
    * psi_tuple: the tuple to split
    WARNING: the input of legs in admcycles starts from 1

    OUTPUT:

    (psi_tuple1, psi_tuple2) whose union is the original psi_tuple

    EXAMPLES::

        sage: from admcycles.hodge_recursion import psi_split
        sage: psi_split((1,2),(1,2,3))
        ((1, 2), (3,))
        sage: psi_split((1,),(2,3,4))
        ((2,), (3, 4))
        sage: psi_split((2,),(2,3,4))
        ((3,), (2, 4))
    """

    psi_tuple1 = ()
    psi_tuple2 = ()
    for i in range(0, len(psi_tuple)):
        if i + 1 in part_tuple:  # leg labels in admcycles st
            psi_tuple1 += (psi_tuple[i],)
        else:
            psi_tuple2 += (psi_tuple[i],)
    return psi_tuple1, psi_tuple2


@lru_cache(maxsize=16384)
def cart_prod(p, a, b, c):
    return tuple(itertools.product(tuple(range(p + 1)), tuple(range(a)), tuple(range(b)), tuple(range(c))))


@lru_cache(maxsize=16384)
def split(chkatuple):
    """
    INPUT:

    * a tuple (d1,...,dn),

    OUTPUT:

    the splitting monomials list in the poly product_{i=1}^{n} (x_i+y_i)^d_i, degrees in x and y correspond to the splitting and coefs correspond to iterations

    EXAMPLES::

        sage: from admcycles.hodge_recursion import split
        sage: split((1,2))
        (((1, 2), (0, 0), 1), ((0, 2), (1, 0), 1), ((1, 1), (0, 1), 2), ((0, 1), (1, 1), 2), ((1, 0), (0, 2), 1), ((0, 0), (1, 2), 1))
        sage: len(split((1,2))) == 6
        True
        sage: split((1,1))
        (((1, 1), (0, 0), 1), ((0, 1), (1, 0), 1), ((1, 0), (0, 1), 1), ((0, 0), (1, 1), 1))
        sage: split(())
        (((), (), 1),)

    Improvements: revoke split generates one polynomial, Can we reduce that?
    """
    # generate a auxiliary polynomial ring
    l = len(chkatuple)
    x_vars = [f'x{i}' for i in range(1, l + 1)]  # x1,...,xl
    y_vars = [f'y{i}' for i in range(1, l + 1)]  # y1,...,yl
    all_vars = x_vars + y_vars
    R = PolynomialRing(ZZ, all_vars)
    all_vars = R.gens()
    vars_x = all_vars[l:]
    vars_y = all_vars[:l]

    # generating polynomial product_{i=1}^{n} (x_i+y_i)^d_i
    poly = R(1)
    for i in range(0, l):
        poly *= (vars_x[i] + vars_y[i])**chkatuple[i]

    # write the splitting into a tuple (corresponding to the degree of a monomial) and the coefs
    result = ()
    for term in poly.monomials():
        coef = poly.monomial_coefficient(term)
        exponents = term.exponents()[0]  # Sage outputs a tuple

        # split the x-deg and y deg
        x_degs = exponents[:l]
        y_degs = exponents[l:]

        # result format [[x1_deg,...,xn_deg], [x1_deg,...,xn_deg], coef]
        result += ((x_degs, y_degs, coef),)
    return result


@lru_cache(maxsize=16384)
def cached_list_strata(g, n, edge_num):
    """Cached wrapper for list_strata function."""
    return list_strata(g, n, edge_num)


class DeltaSet:
    """
    A class representing a collection of strata in moduli space.

    This class provides methods to access properties of the strata such as legs, number of legs,
    and genera.

    INPUTS:

    * g : int
        The genus parameter for list_strata
    * n : int
        The number of marked points for list_strata

    EXAMPLES::

        sage: from admcycles.hodge_recursion import DeltaSet
        sage: DeltaSet(2,1).legs
        [[[1, 2], [3]]]
        sage: DeltaSet(2,1).num_legs
        [[2, 1]]
        sage: DeltaSet(2,1).genera
        [[1, 1]]
        sage: DeltaSet(3,1).legs
        [[[2], [1, 3]], [[1, 2], [3]]]
        sage: DeltaSet(3,1).num_legs
        [[1, 2], [2, 1]]
        sage: DeltaSet(3,1).genera
        [[1, 2], [1, 2]]
    """

    def __init__(self, g, n):
        """Initialize with strata list for given genus g and n marked points."""
        # Store the strata list
        self.strata_list = cached_list_strata(g, n, 1)
        self.g = g
        self.n = n

    @cached_property
    def non_loop(self):
        return list_strata(self.g, self.n, 1)[1:]

    @cached_property
    def legs(self):
        """
        Return a list of leg information for each stratum (excluding index 0, the loop one).

        OUTPUT: list
            A list containing legs for each stratum
        """
        return [self.strata_list[index].legs() for index in range(1, len(self.strata_list))]

    @cached_property
    def num_legs(self):
        """
        Return the number of legs of vertex 0 and 1 for each stratum (excluding index 0).

        Returns: list
            A list containing [num_legs(0), num_legs(1)] for each stratum
        """
        num_legs_list = []
        for index in range(1, len(self.strata_list)):
            num_legs_list.append([self.strata_list[index].num_legs(
                0), self.strata_list[index].num_legs(1)])
        return num_legs_list

    @cached_property
    def genera(self):
        """
        Return genera information for each stratum (excluding index 0).

        Returns: list
            A list containing genera for each stratum
        """
        return [self.strata_list[index].genera() for index in range(1, len(self.strata_list))]

    @cached_property
    def len(self):
        return len(self.strata_list) - 1

# main function


@lru_cache(maxsize=None)
def integral(g, n, ch_tuple, kappa_tuple, psi_tuple):
    """
    INPUT:

    * g: genus
    * n: number of markings
    * ch_tuple: the chern character tuple (b1,...bn) which represents ch_1^b1*...ch_n^bn
    * kappa_tuple: the kappa tuple (b1,...bm) which represents kappa_1^b1*...kappa_m^bm
    * psi_tuple: the psi tuple (d1,...dn) which represents psi_1^d1*...psi_n^dn

    OUTPUT:

    hodge integral of the cycle ch_1^a1*...*ch_k^ak*kappa_1^b1*...*kappa_m^bm*psi_1^d1*...*psi_n^dn

    EXAMPLES::
        sage: from admcycles.hodge_recursion import integral
        sage: integral(2, 1, (4,), (), ())  # ch_dim exceeds
        0
        sage: integral(2, 1, (1, 1), (1,), ())  # dim_check is false
        0
        sage: integral(2, 1, (), (1,), (3,))  # reduce to integral only involving kappa and psi classes
        29/5760
        sage: integral(3, 1, (), (1, 1), (4,))  # reduce to integral only involving kappa and psi classes
        6119/1451520
        sage: integral(2, 1, (1,), (2,), (1,))  # 1/12*(term1-term2+term3+(1/2)*term4), term3=2*val1*val2
        41/1440
        sage: integral(2, 1, (), (3,), (1,))  # term1
        169/1920
        sage: integral(2, 1, (), (2,), (2,))  # term2
        139/5760
        sage: integral(1, 2, (), (1,), (1,))  # val1
        1/12
        sage: integral(1, 1, (), (1,), ())  # val2
        1/24
        sage: integral(1, 3, (), (2,), (1,))  # term4
        13/24
        sage: integral(1, 1, (1,), (), ())  # 1/24
        1/24
        sage: integral(2, 0, (3,), (), ())  # 1/2880
        1/2880
        sage: integral(2, 0, (2,), (1,), ())  # 7/2880
        7/2880
        sage: integral(2, 0, (1,), (2,), ())  # 19/2880
        19/2880
        sage: integral(2, 3, (1,), (1, 2), ())  # 1579/2880
        1579/2880
        sage: integral(2, 1, (2,), (1,), (1,))  # 7/960
        7/960
        sage: integral(2, 1, (1,), (2,), (1,))  # term1
        41/1440
        sage: integral(2, 1, (1,), (1,), (2,))  # term2
        5/576
        sage: integral(1, 2, (1,), (), (1,))  # val1
        1/24
        sage: integral(1, 1, (), (1,), ())  # val2
        1/24
        sage: integral(1, 2, (), (1,), (1,))  # val1'
        1/12
        sage: integral(1, 1, (1,), (), ())  # val2'
        1/24
        sage: integral(1, 3, (1,), (1,), (1,))  # term4
        1/8
        sage: integral(3, 0, (2,), (2, 1), ())  # 407/32256
        407/32256
        sage: integral(3, 0, (3,), (1, 1), ())  # 997/483840
        997/483840
        sage: integral(3, 0, (4,), (0, 1), ())  # 41/181440
        41/181440
        sage: integral(2, 2, (3,), (1,), (1,))  # 1/360
        1/360
        sage: integral(3, 0, (6,), (), ()) #1/90720
        1/90720
        sage: integral(3, 0, (3, 0, 1), (), ()) #-1/4354560
        -1/4354560
    """

    # well-defined check
    if g < 0 or n < 0 or 3 * g - 3 + n < 0 or 2 * g - 2 + n < 0 or not dim_check(g, n, ch_tuple, kappa_tuple, psi_tuple):
        return QQ(0)
    elif len(psi_tuple) > n:  # length does not exceed n
        return QQ(0)
    elif any(num < 0 for num in tuple(ch_tuple) + tuple(kappa_tuple) + tuple(psi_tuple)):  # negative exponent
        return QQ(0)

    # shortcut1: chern characters in even deg are 0
    if any((f + 1) % 2 == 0 and e_i > 0 for f, e_i in enumerate(ch_tuple)):
        return QQ(0)

    # shortcut2: chern character dimension exceeds the dim of \bar{M_g}
    if g == 0 and ch_dim(ch_tuple) > 0:
        return QQ(0)
    elif g == 1 and ch_dim(ch_tuple) > 1:
        return QQ(0)
    elif g > 1 and ch_dim(ch_tuple) > 3 * g - 3:
        return QQ(0)

    # integral only involving kappa and psi classes
    norm_ch_tuple = normalize(ch_tuple)
    if not norm_ch_tuple:
        # normalize the ch_tuple, delete trailing zeros
        R = TautologicalRing(g, n)
        kappa_psi_cycle = R.one() * prod([R.kappa(i + 1)**e_i for i, e_i in enumerate(
            kappa_tuple)]) * prod([R.psi(j + 1)**e_j for j, e_j in enumerate(psi_tuple)])
        return kappa_psi_cycle.evaluate()
    else:
        # record the largest position where the exponent is positive
        p = len(norm_ch_tuple) - 1
        temp_ch_list = list(norm_ch_tuple)
        temp_ch_list[p] -= 1
        # reduce the last term by 1, then normalize e.g. ch_tuple=(1,1,0), new_ch_tuple = (1,)
        new_ch_tuple = normalize(tuple(temp_ch_list))

        # extend kappa_tuple to at least length p+1 and modify the position p
        if len(kappa_tuple) < p + 1:
            kappa_tuple += (0,) * (p + 1 - len(kappa_tuple))

        new_kappa_tuple = tuple(
            x + 1 if i == p else x for i, x in enumerate(kappa_tuple))
        term1 = integral(g, n, new_ch_tuple, new_kappa_tuple, psi_tuple)

        # extend psi_tuple to length n and modify position 0,...n-1
        psi_tuple += (0,) * (n - len(psi_tuple))
        pos = first_non_zero(psi_tuple)

        term2 = QQ(0)
        # shortcut for psi_tuple consists of pos zeros at the beginning, by symmetry!
        temp_psi_tuple1 = tuple(
            x + p + 1 if i == 0 else x for i, x in enumerate(psi_tuple))
        term2 += pos * integral(g, n, new_ch_tuple,
                                kappa_tuple, temp_psi_tuple1)
        for index in range(pos, n):
            temp_psi_tuple2 = tuple(
                x + p + 1 if i == index else x for i, x in enumerate(psi_tuple))
            term2 += integral(g, n, new_ch_tuple, kappa_tuple, temp_psi_tuple2)

        # calculate non-loop boundary terms
        dset = DeltaSet(g, n)
        split_ch_tuple = split(new_ch_tuple)
        split_kappa_tuple = split(kappa_tuple)

        a = len(split_ch_tuple)
        b = len(split_kappa_tuple)
        c = dset.len
        index_set = cart_prod(p, a, b, c)

        term3 = QQ(0)
        for (m, i, j, k) in index_set:
            dset_forget_edge = tuple(dset.legs[k][0][:-1])
            split_psi = psi_split(dset_forget_edge, psi_tuple)

            ch1, ch2, coef_ch = split_ch_tuple[i]
            kappa1, kappa2, coef_kappa = split_kappa_tuple[j]

            g1, g2 = dset.genera[k]
            n1, n2 = dset.num_legs[k]

            psi1 = split_psi[0] + (p - m,)
            psi2 = split_psi[1] + (m,)

            if dim_check(g2, n2, ch2, kappa2, psi2):
                val1 = integral(g1, n1, ch1, kappa1, psi1)
                if val1 != 0:
                    val2 = integral(g2, n2, ch2, kappa2, psi2)
                    coef = QQ((-1) ** m) * coef_ch * coef_kappa
                    # Key observation: the non-loop stable graph with one edge has nontrivial automorphism group (=2) iff the genera are equal and there are no markings. original version: dset.non_loop[k].automorphism_number() == 1
                    if g1 == g2 and n == 0:
                        coef *= QQ(1) / 2
                    term3 += coef * val1 * val2

        # calculate loop term
        term4 = QQ(0)
        for t in range(p + 1):
            term4 += QQ(-1)**t * integral(g - 1, n + 2, new_ch_tuple,
                                          kappa_tuple, psi_tuple + (p - t, t,))

        return QQ(cached_bernoulli(p + 2)) / cached_factorial(p + 2) * (term1 - term2 + term3 + QQ(1) / 2 * term4)

# Transfer from lambda basis to Chern character basis
# 1+lambda_1+...+lambda_g=exp(ch_1-ch_2+2*ch_3-...+(-1)**(g-1)*(g-1)!*ch_g)


@lru_cache(maxsize=1024)
def exp(g, x):
    """expand the exponential function until the g-th power"""
    result = QQ(1)
    for w in range(1, g + 1):
        result += x ** w / cached_factorial(w)
    return result


@lru_cache(maxsize=1024)
def lamb_to_ch(lamb_tuple):
    """
    Convert a lambda tuple to a sequence of chern character tuple together with coefs

    INPUT:
    * lamb_tuple: (d_1,...,d_k) represents lambda_1^d_1*...*lambda_k^d_k

    OUTPUT:

    (exponents of each monomial, coefs of each monomial) in the expansion of generating polynomial ch_1^d_1*(1/2*ch_1^2)^d_2*...

    EXAMPLES:
        sage: from admcycles.hodge_recursion import lamb_to_ch
        sage: lamb_to_ch((1, 2))
        (((5, 0), 1/4),)
        sage: lamb_to_ch((1, 0, 2))
        (((7, 0, 0), 1/36), ((4, 0, 1), 2/3), ((1, 0, 2), 4))
        sage: lamb_to_ch((0,))
        (((), 1),)
        sage: lamb_to_ch(())
        (((), 1),)
    """
    if not lamb_tuple or all(num <= 0 for num in lamb_tuple):
        return (((), 1),)
    else:
        l = len(lamb_tuple)

        # generate an auxiliary polynomial ring to get the lambda expressions via chern characters
        chRing = PolynomialRing(QQ, 'ch', l + 1)
        ch = chRing.gens()
        chRingt = PolynomialRing(chRing, 't')
        t = chRingt.gen()
        temp = 0
        for i in range(1, l + 1, 2):
            temp += cached_factorial(i - 1) * (ch[i]) * t ** i
        expression = exp(l, temp).coefficients()[1:l + 1]
        # possible improvement: to calculate the degree k term, only need to expand the list to the k-th power and involves the first k-terms in temp instead of g.
        # OR: whenever degree exceeds what we want, drop it

        generating_poly = prod(expression[k]**lamb_tuple[k] for k in range(l))
        # print(generating_poly)

        result = ()
        for term in generating_poly.monomials():
            coef = generating_poly.monomial_coefficient(term)
            exponents = term.exponents()[0][1:]  # Sage outputs a tuple
            # result format ((ch1_deg,...,chl_deg), coef)
            result += ((exponents, coef),)
        return result

# calculates hodge_integral involving lambda classes


@lru_cache(maxsize=1024)
def hodge_integral(g, n, lamb_tuple, kappa_tuple, psi_tuple):
    """
        INPUT:

        * g: genus
        * n: number of markings
        * ch_tuple: the chern character tuple [a1,...an] which represents ch_1^a1*...ch_n^an
        * kappa_tuple: the kappa tuple [b1,...bm] which represents kappa_1^b1*...kappa_m^bn
        * psi_tuple: the psi tuple [d1,...dn] which represents psi_1^d1*...psi_m^dn

        # hodge_integral(3, 0, (0, 0, 1), (3,), ())=1891/967680
        OUTPUT:

        hodge integral of the cycle ch_1^a1*...*ch_k^ak*kappa_1^b1*...*kappa_m^bm*psi_1^d1*...*psi_n^dn

        Some nontrivial examples in genus 5
        hodge_integral(2, 0, (3,), (), ())=1/2880
        hodge_integral(3, 0, (6,), (), ())= 1/90720
        hodge_integral(4, 0, (9,), (), ())= 1/113400
        hodge_integral(5, 0, (12,), (), ())= 31/680400 # around 7s
        hodge_integral(5, 0, (9, 0, 1), (), ())1/142560 # around 15s
        hodge_integral(5, 0, (6, 0, 2), (), ())= 43/39916800 # around 30s
        hodge_integral(5, 0, (3, 0, 3), (), ())= 79/479001600 # around 30s
        hodge_integral(5, 0, (0, 0, 4), (), ())= 1/39916800 # around 30s
        hodge_integral(5, 0, (0,0,2,0,0,1), (), ())=0 # around 45s, why 0??? shortcut?
        hodge_integral(5, 0, (0,0,0,0,0,2), (), ())=0 # around 45s, why 0??? shortcut?

        EXAMPLES:

            sage: from admcycles.hodge_recursion import hodge_integral
            sage: hodge_integral(3, 0, (1,2), (1,), ())
            1/30240
            sage: hodge_integral(2, 0, (3,), (), ())
            1/2880
            sage: hodge_integral(3, 0, (6,), (), ())
            1/90720
            sage: hodge_integral(4, 0, (9,), (), ())
            1/113400
            sage: hodge_integral(2, 0, (), (0, 0, 1), ())
            1/1152
            sage: hodge_integral(3, 0, (0, 0, 2), (), ())
            0
    """
    if g < 0 or n < 0 or 3 * g - 3 + n < 0 or 2 * g - 2 + n < 0 or not dim_check(g, n, lamb_tuple, kappa_tuple, psi_tuple):
        return QQ(0)
    elif len(psi_tuple) > n:  # length does not exceed n
        return QQ(0)
    elif any(num < 0 for num in tuple(lamb_tuple) + tuple(kappa_tuple) + tuple(psi_tuple)):  # negative exponent
        return QQ(0)

    if g == 0 and ch_dim(lamb_tuple) > 0:
        return QQ(0)
    elif g == 1 and ch_dim(lamb_tuple) > 1:
        return QQ(0)
    elif g > 1 and ch_dim(lamb_tuple) > 3 * g - 3:
        return QQ(0)
    # improvement: dim check twice! how to reduce it???

    if not lamb_tuple or all(num <= 0 for num in lamb_tuple):
        return integral(g, n, (), kappa_tuple, psi_tuple)
    else:
        data_set = lamb_to_ch(lamb_tuple)
        l = len(data_set)
        val = QQ(0)
        for q in range(l):
            val += data_set[q][1] * \
                integral(g, n, data_set[q][0], kappa_tuple, psi_tuple)
        return val


"""
import time
# Measure execution time
start_time = time.time()
result1 = hodge_integral(4, 0, (9,), (), ())
end_time = time.time()
execution_time1 = end_time - start_time
#print(f"hodge_integral(4, 0, (9,), (), ())= {result1}")
print(f"execution_time: {execution_time1:.6f} s")


start_time = time.time()
result2 = hodge_integral(5, 0, (12,), (), ())
end_time = time.time()
execution_time2 = end_time - start_time
print(f"hodge_integral(5, 0, (12,), (), ())= {result2}")
print(f"execution_time: {execution_time2:.6f} s")

start_time = time.time()
result3 = hodge_integral(6, 0, (15,), (), ())
end_time = time.time()
execution_time3 = end_time - start_time
print(f"hodge_integral(6, 0, (15,), (), ())= {result3}")
print(f"execution_time: {execution_time3:.6f} s")

start_time = time.time()
result4 = hodge_integral(7, 0, (18,), (), ())
end_time = time.time()
execution_time4 = end_time - start_time
print(f"hodge_integral(7, 0, (18,), (), ())= {result4}")
print(f"execution_time: {execution_time4:.6f} s")
"""


def hodge_ring(g, n):
    """
    OUTPUT: the polynomial ring
        QQ[lambda_1..lambda_MAXlambda, kappa_1..kappa_MAXkappa, psi_1..psi_MAXpsi]

    EXAMPLES::
        sage: from admcycles.hodge_recursion import hodge_ring
        sage: hodge_ring(1,1)
        (Multivariate Polynomial Ring in lambda_1, kappa_1, kappa_2, psi_1, psi_2 over Rational Field, (lambda_1,), (kappa_1, kappa_2), (psi_1, psi_2))
    """

    MAXg = g
    MAXn = 4 * g + n - 3
    MAXkappa = 3 * MAXg - 3 + MAXn
    MAXlambda = MAXg
    MAXpsi = MAXn
    # MAXch = 2 * MAXg - 1
    # lambda_1,...,lambda_MAXlambda
    lambda_vars = [f'lambda_{i}' for i in range(1, MAXlambda + 1)]
    kappa_vars = [f'kappa_{i}' for i in range(
        1, MAXkappa + 1)]  # kappa_1,...,kappa_MAXkappa
    psi_vars = [f'psi_{i}' for i in range(
        1, MAXpsi + 1)]  # psi_1,...,psi_MAXpsi
    all_vars = lambda_vars + kappa_vars + psi_vars
    hodge_ring = PolynomialRing(QQ, all_vars)
    all_vars = hodge_ring.gens()
    vars_lambda = all_vars[:MAXlambda]
    vars_kappa = all_vars[MAXlambda:MAXlambda + MAXkappa]
    vars_psi = all_vars[MAXlambda + MAXkappa:]
    return hodge_ring, vars_lambda, vars_kappa, vars_psi


def hodge_integral_modified(g, n, lambda_kappa_psi_expression):
    """
    INPUT:
    * genus g
    * markings n
    * lambda_kappa_psi_expression: lambda_1^d_1*...*lambda_MAXlambdn^d_MAXlambdn, kappa_1^b_1*...*kappa_MAXkappa^b_MAXkappa, psi_1^c_1...psi_MAXpsi^c_MAXpsi

    OUTPUT:
        integral(g, n, [d_1,...,d_MAXlambdn], [b_1,...,b_MAXkappa], [c_1,...,c_MAXpsi]) which is calculated by main function

    PROTOTYPE:
        R, lambdas, kappas, psis = hodge_ring(1, 1)
        print(hodge_ring(1,1))
        f =lambdas[0]*kappas[0]
        print(f.exponents())
    """
    R, lambdas, kappas, psis = hodge_ring(g, n)

    return 'TBD'


def clear_all_caches():
    """Clear all LRU caches to free memory"""
    cached_factorial.cache_clear()
    cached_bernoulli.cache_clear()
    ch_dim.cache_clear()
    dim_check.cache_clear()
    normalize.cache_clear()
    first_non_zero.cache_clear()
    psi_split.cache_clear()
    cart_prod.cache_clear()
    split.cache_clear()
    integral.cache_clear()
    exp.cache_clear()
    lamb_to_ch.cache_clear()
    hodge_integral.cache_clear()
    # DeltaSet._cache.clear()
    print("All caches cleared.")


def cache_info():
    """Print cache statistics"""
    print("Cache Statistics:")
    print(f"cached_factorial: {cached_factorial.cache_info()}")
    print(f"cached_bernoulli: {cached_bernoulli.cache_info()}")
    print(f"ch_dim: {ch_dim.cache_info()}")
    print(f"dim_check: {dim_check.cache_info()}")
    print(f"normalize: {normalize.cache_info()}")
    print(f"first_non_zero: {first_non_zero.cache_info()}")
    print(f"psi_split: {psi_split.cache_info()}")
    print(f"cart_prod: {cart_prod.cache_info()}")
    print(f"split: {split.cache_info()}")
    print(f"integral: {integral.cache_info()}")
    print(f"exp: {exp.cache_info()}")
    print(f"lamb_to_ch: {lamb_to_ch.cache_info()}")
    print(f"hodge_integral: {hodge_integral.cache_info()}")
    # print(f"DeltaSet cache size: {len(DeltaSet._cache)}")

# cache_info()
# clear_all_caches()


"""
if __name__ == "__main__":
    import doctest
    doctest.testmod()
"""
