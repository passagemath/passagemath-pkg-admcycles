"""
A collection of R-matrices for cohomological field theory
"""
from sage.rings.power_series_ring import PowerSeriesRing
from sage.matrix.constructor import matrix
from sage.combinat.combinat import bernoulli_polynomial
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ
from sage.functions.log import exp
from sage.functions.other import factorial
from sage.misc.misc_c import prod

from admcycles import TautologicalRing

# Examples of R-matrices


def Chiodo_Rmatrix(r, max_deg):
    r"""
    EXAMPLES::

        sage: from admcycles import TautologicalRing, CohFT, kappaclass
        sage: from admcycles.Rmatrices import Chiodo_Rmatrix
        sage: def translation_for_hodge(g,a):
        ....:     n = len(a)
        ....:     R = TautologicalRing(g,n)
        ....:     term = sum([(-1)**m *bernoulli(m+1)/ZZ(m)/ZZ(m+1)*kappaclass(m,g,n)  for m in range(1,3*g-3+n+1)], R.zero())
        ....:     return term.exp()
        sage: V = CombinatorialFreeModule(QQ,[1])
        sage: eta = matrix([[1]])
        sage: hodge = CohFT(V, eta, translation_for_hodge).Raction(Chiodo_Rmatrix(1,10))
    """
    # Create a power series ring in variable z with QQ-coefficients, which computes up to O(z^{max_deg+1})
    R = PowerSeriesRing(QQ, 'z', default_prec=max_deg + 1)
    z = R.gens()[0]
    zero_prec = R(0, max_deg + 1)
    M = matrix(R, r, r, lambda i, j: zero_prec)
    for m in range(1, max_deg + 1):
        M += -matrix.diagonal([bernoulli_polynomial(ZZ(a) / r, m + 1)
                              for a in range(r)]) / ZZ(m) / ZZ(m + 1) * (-z)**m
    return sum(1 / ZZ(factorial(m)) * M**m for m in range(0, max_deg + 1))


def Bodd(r, a, max_deg):
    # define the power series Bodd_r,a as in [[PPZ]] pg. 26
    R = PowerSeriesRing(QQ, 'z', default_prec=max_deg + 1)
    z = R.gens()[0]
    return sum(prod((1 / ZZ(i)) * ((2 * i - 1) * r - 2 * (a + 1)) * ((2 * i - 1) * r + 2 * (a + 1)) for i in range(1, m)) * ((-z * (1 / (ZZ(16) * ZZ(r)**2)))**m) for m in range(1, max_deg + 1, 2))


def Beven(r, a, max_deg):
    # define the power series Bodd_r,a as in [[PPZ]] pg. 26
    R = PowerSeriesRing(QQ, 'z', default_prec=max_deg + 1)
    z = R.gens()[0]
    return sum(prod((1 / ZZ(i)) * ((2 * i - 1) * r - 2 * (a + 1)) * ((2 * i - 1) * r + 2 * (a + 1)) for i in range(1, m)) * ((-z * (1 / (ZZ(16) * ZZ(r)**2)))**m) for m in range(0, max_deg + 1, 2))


def Witten2_Rmatrix(r, max_deg):
    # Create a power series ring in variable z with QQ-coefficients, which computes up to O(z^{max_deg+1})
    R = PowerSeriesRing(QQ, 'z', default_prec=max_deg + 1)
    z = R.gens()[0]
    zero_prec = R(0, max_deg + 1)
    M = matrix(R, r - 1, r - 1, lambda i, j: zero_prec)
    # First add all the diagonal terms
    M += matrix.diagonal([Beven(r, a, max_deg) for a in range(0, r - 1)])
    # Second flip the matrix
    M = M.transpose()[::-1, :].transpose()
    # Third add all the antidiagonal terms
    M += matrix.diagonal([Bodd(r, a, max_deg) for a in range(0, r - 1)])
    # Flip the matrix and return it
    return M.transpose()[::-1, :].transpose()


def PPolynomial_Series(r, a):
    # Code the series P_m(r,a) z^m polynomials from [[PPZ]] pg. 49
    R = PowerSeriesRing(QQ, 'z', default_prec=max_deg + 1)
    z = R.gens()[0]
    P = 1
    for i in range(m + 1):
        P


# Examples of easy CohFTs
