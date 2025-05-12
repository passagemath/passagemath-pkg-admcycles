import itertools
from sage.functions.other import factorial
from sage.rings.integer import Integer
from sage.misc.cachefunc import cached_function
from sage.arith.misc import bernoulli
from sage.rings.integer_ring import ZZ
from sage.combinat.partition import Partitions
from sage.combinat.integer_vector import IntegerVectors
from sage.misc.misc_c import prod

from admcycles.hurwitz import hurwitz_number
from .misc import aut_mu

from pathlib import Path
from sage.env import DOT_SAGE
from . import file_cache


def intvecs(n, s, m, descending=False):
    """
    Enumerate integer vectors of length n that sum to s with
    sum of absolute values at most m.
    
    Args:
        n (int): Length of vectors
        s (int): Required sum of entries
        m (int): Maximum sum of absolute values
        descending (bool): only return vectors with monotonically decreasing entries
        
    Returns:
        list: List of vectors sorted by sum of absolute values

    EXAMPLES::

        sage: from admcycles.euler_characteristic import intvecs
        sage: intvecs(3,2,4)
        [[0, 0, 2],
         [0, 1, 1],
         [0, 2, 0],
         [1, 0, 1],
         [1, 1, 0],
         [2, 0, 0],
         [-1, 0, 3],
         [-1, 1, 2],
         [-1, 2, 1],
         [-1, 3, 0],
         [0, -1, 3],
         [0, 3, -1],
         [1, -1, 2],
         [1, 2, -1],
         [2, -1, 1],
         [2, 1, -1],
         [3, -1, 0],
         [3, 0, -1]]
        sage: intvecs(3,2,4, descending=True)
        [(1, 1, 0), (2, 0, 0), (2, 1, -1), (3, 0, -1)]
    """
    def abs_sum(vec):
        return sum(abs(x) for x in vec)
    
    def recursive_fill(length, target_sum, max_abs_sum, current_vec):
        if length == 0:
            if target_sum == 0 and abs_sum(current_vec) <= max_abs_sum:
                return [list(current_vec)]
            return []
            
        result = []
        # For the remaining positions, we need to achieve target_sum
        # The maximum absolute value we can use is limited by max_abs_sum
        remaining_abs_sum = max_abs_sum - abs_sum(current_vec)
        
        # Find possible values for this position
        possible_values = range(-remaining_abs_sum, remaining_abs_sum + 1)
        
        for val in possible_values:
            new_vec = list(current_vec)
            new_vec.append(val)
            result.extend(recursive_fill(length - 1, target_sum - val, max_abs_sum, new_vec))
            
        return result
    
    # Generate all possible vectors
    all_vecs = recursive_fill(n, s, m, [])
    
    if descending:
        all_vecs = set([tuple(sorted(v, reverse=True)) for v in all_vecs])
    
    # Sort by sum of absolute values
    return sorted(all_vecs, key=abs_sum)

@cached_function
def chi_g_n(g, n):
    """
    Compute the orbifold Euler characteristic of Mcal_{g,n} according to
    the Harer-Zagier formula.
    
    Args:
        g (int): genus (g ≥ 0)
        n (int): number of marked points
    
    Returns:
        Rational number: the value of χ_{g,n}
    
    Raises:
        ValueError: if the input parameters don't satisfy the conditions

    EXAMPLES::

        sage: from admcycles.euler_characteristic import chi_g_n
        sage: L=[[chi_g_n(g,n) if 2*g-2+n>0 else 0 for g in range(7)] for n in range(8)]
        sage: matrix(L)
        [          0           0      -1/240      1/1008     -1/1440      1/1056 -691/327600]
        [          0       -1/12       1/120      -1/252       1/240      -1/132   691/32760]
        [          0        1/12       -1/40       5/252      -7/240        3/44 -7601/32760]
        [          1        -1/6        1/10       -5/42        7/30      -15/22   7601/2730]
        [         -1         1/2        -1/2         5/6      -21/10        15/2   -7601/210]
        [          2          -2           3       -20/3          21         -90     7601/15]
        [         -6          10         -21          60        -231        1170       -7601]
        [         24         -60         168        -600        2772      -16380      121616]
    """
    # Input validation
    if not (isinstance(g, (int, Integer)) and isinstance(n, (int, Integer))):
        raise ValueError("g and n must be integers")
        
    # Case g = 0
    if g == 0:
        if n < 3:
            raise ValueError("For g=0, n must be ≥3")
        return (-ZZ(1))**(n-3) * factorial(n-3)
    
    # Case g = 1
    elif g == 1:
        if n < 1:
            raise ValueError("For g=1, n must be ≥1")
        return (-ZZ(1))**n * factorial(n-1) / 12
    
    # Case g ≥ 2
    elif g >= 2:
        if n < 0:
            raise ValueError("For g≥2, n must be ≥0")
        return (-ZZ(1))**n * factorial(2*g - 3 + n) * bernoulli(2*g) / (2*g * factorial(2*g - 2))
    
    else:
        raise ValueError("g must be ≥0")


def list_to_string(l):
    r"""
    Convert a list to a URL-safe string representation.
    
    EXAMPLES::

        sage: from admcycles.euler_characteristic import list_to_string
        sage: list_to_string([3, 2, -5])
        '3_2_-5'
        sage: list_to_string([2, -2, 0])
        '2_-2_0'
    """
    return '_'.join(str(x) for x in l)

def hurwitz_key(g, mu):
    r"""
    Custom key function for chi_hurwitz.
    Converts the arguments into a hashable format while preserving the structure.
    The list mu is sorted in decreasing order since the result is invariant 
    under permutation of the entries.
    
    EXAMPLES::

        sage: from admcycles.euler_characteristic import hurwitz_key
        sage: hurwitz_key(0, [2, 3, -5])
        (0, (3, 2, -5))
        sage: hurwitz_key(1, [0, 0])
        (1, (0, 0))
        sage: hurwitz_key(2, [-2, 2])
        (2, (2, -2))
    """
    sorted_mu = tuple(sorted(mu, reverse=True))
    return (g, sorted_mu)

def hurwitz_filename(func, key):
    r"""
    Custom filename function for chi_hurwitz.
    Creates a URL-safe filename from the function arguments.
    
    EXAMPLES::

        sage: from admcycles.euler_characteristic import hurwitz_filename
        sage: def test(): pass
        sage: hurwitz_filename(test, (0, (3, 2, -5)))
        'test_0_3_2_-5.pkl.bz2'
        sage: hurwitz_filename(test, (2, (2, -2)))
        'test_2_2_-2.pkl.bz2'
    """
    g, mu = key
    return f"{func.__name__}_{g}_{list_to_string(mu)}.pkl.bz2"


@file_cache.file_cached_function(
    directory=Path(DOT_SAGE) / "admcycles",
    url="https://gitlab.com/modulispaces/relations-database/-/raw/master/data/",
    remote_database_list="https://modulispaces.gitlab.io/relations-database/chi_hurwitz_files",
    env_var="ADMCYCLES_CACHE_DIR",
    key=hurwitz_key,
    filename=hurwitz_filename)
def chi_hurwitz(g, mu):
    r"""
    Calculate chi^orb(Hcal_g^{k=0}(mu)) via Hurwitz numbers, stratifying the
    space according to its branch profiles.

    EXAMPLES::

        sage: from admcycles.euler_characteristic import chi_hurwitz
        sage: chi_hurwitz(0, [3,2,-5])
        1
        sage: chi_hurwitz(0, [2,-2,0])
        1
        sage: chi_hurwitz(1, [0,0])
        1/12
        sage: chi_hurwitz(2, [2,-2])
        -1/8
        sage: chi_hurwitz(3, [2,2,1,-5])
        -898
    """
    n = len(mu)
    if sum(mu) != 0:
        raise ValueError('Zero and pole order must agree')
    if 2*g-2+n < 0:
        raise ValueError('Chosen g,n belong to unstable moduli space')
    if g == 0 and n == 3:
        return 1  # Hcal_0^0(mu)=Mcal_{0,3} in this case - avoid complications with profiles [d, -d, 0] in genus 0
    muplus = [mui for mui in mu if mui>0]
    muminus = [-mui for mui in mu if mui<0]
    d = sum(muplus)
    if d == 0:
        return chi_g_n(g,n)  # Hcal_g^{k=0}(0, ..., 0) = Mcal_{g,n}
    
    num_zeros = sum(1 for mi in mu if mi == 0)
    if num_zeros > 0:
        mu_pure = [mi for mi in mu if mi != 0]
        chi_base = chi_hurwitz(g, mu_pure)
        nbase = n - num_zeros
        return chi_base * prod(2-2*g-nbase-i for i in range(num_zeros))  # first factor = 2-2*g-nbase, there are num_zeros factors

    # calculate dict of possible branching profiles, arranged by their lengths
    profiles = {ell : list(Partitions(d, length=ell)) for ell in range(1, d)}
    # calculate the numbers of these profiles
    num_profiles = {ell: len(profiles[ell]) for ell in profiles}
    
    b = 2*g-2+n  # total branch degree away from 0, infty
    result = 0
    for lam in Partitions(b, max_part=d-1):
        # lam describes the partition of the total branch degree
        # induced by the decomposition of the branch divisor into
        # a weighted sum of points
        e = lam.to_exp()
        e = list(e) + [0 for i in range(d-1-len(e))] # fill up with zeroes
        # e = [2,0,1] means that lam = 1+1+3
        for branchvec in itertools.product(*[IntegerVectors(e[i], num_profiles[d-1-i]) for i in range(d-1)]):
            # branchvec[i] describes how the branch points with branch index i+1
            # distribute over the possible ramification profiles with this branch index
            # which are stored in profiles[d-1-i]
            # e.g. branchvec[2] = (7,2,0) means 7 branch points of type profiles[d-3][0] and 2 of type profiles[d-3][1]
            auts = prod(factorial(ni) for bi in branchvec for ni in bi) 
            # number of automorphisms of branch profiles away from 0, infty
            ram_pro = [muplus, muminus]
            ram_pro += [profiles[d-1-i][j] for i, bi in enumerate(branchvec) for j, numj in enumerate(bi) for m in range(numj)]
            hur_num = hurwitz_number(0, ram_pro)
            result += ZZ(1)/auts * chi_g_n(0,2+len(lam)) * hur_num
    
    coeff = aut_mu(muplus) * aut_mu(muminus)  
    # number of ways to identify the len(mu) markings with the ramification points over 0, infty
    # respecting that i maps to a marking of ramification degree mu[i]
    
    return coeff*result

def known_mu_k():
    r"""
    Return the list of all cases (g, mu, k) of the function
    stratum_euler_characteristic that have been calculated and stored
    in the local file-cache.
    """
    from .stratarecursion import stratum_euler_characteristic
    L = stratum_euler_characteristic.cached_filenames()
    M = []
    for filename in L:
        # Remove .pkl.bz2 and split by underscore
        parts = filename.replace('.pkl.bz2', '').split('_')
        
        # Get the last number (second entry of tuple)
        last_num = int(parts[-1])
        
        # Get all numbers except the last one (first entry of tuple)
        numbers = [int(x) for x in parts[3:-1]]
        
        M.append((sum(numbers) // (2*last_num) + 1, numbers, last_num))

    N = chi_hurwitz.cached_filenames()
    for filename in N:
        # Remove .pkl.bz2 and split by underscore
        parts = filename.replace('.pkl.bz2', '').split('_')
        
        # Get the first number after 'hurwitz'
        first_num = int(parts[2])
        
        # Get all remaining numbers as a tuple
        remaining_nums = list(int(x) for x in parts[3:] if x)
        
        M.append((first_num, remaining_nums, 0))
    return M