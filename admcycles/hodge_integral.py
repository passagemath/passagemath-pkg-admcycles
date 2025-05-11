# encoding: utf-8
r"""
Hodge integrals
"""

from admcycles.admcycles import lambdaclass, psiclass, kappaclass
from admcycles.tautological_ring import TautologicalRing

from sage.misc.cachefunc import cached_function
from sage.misc.misc_c import prod
from sage.all import macaulay2


def hodge_integral(g, lambdas, psis, kappas=[], n=None, method='macaulay2'):
    r"""
        Computes a Hodge integral, i.e. the intersection number given by a monomial of psi- and
        lambda-classes on the moduli space of stable curves.

    INPUT:

    - ``g`` -- integer ; genus of the moduli space of curves

    - ``lambdas`` -- list of integers ; a list of subscripts [a_1,..,a_r] gives the
      monomial: lambda_{a_1}*...*lambda_{a_r}

    - ``psis`` -- list of integers ; a list of subscripts [b_1,..,b_r] gives the
      monomial: psis_{1}^{b_1}*...*psis_{r}^{b_r}

    - ``kappas`` -- list of integers (default: `[]`) ; a list of subscripts [c_1,..,c_r] gives the
      monomial: kappa_{c_1}*...*kappa_{c_r}

    - ``n`` -- integer (default: `None`) ; the number of marked points of the moduli space of curves.
      If no value is provided then n is equal to the length of ``psis``

    - ``method`` -- string (default: `macaulay2`) ; the method used to compute the Hodge integral.
      Available methods:
      - 'macaulay2': Uses the Macaulay2 HodgeIntegrals package (fastest and most reliable)
      - 'stupid': Defines the classes in the tautological ring and evaluates their intersection

    EXAMPLES::

      sage: from admcycles.hodge_integral import hodge_integral
      sage: hodge_integral(1,[1],[],n=1) # optional - macaulay2
      1/24
      sage: hodge_integral(2,[2],[1,0,1],[1,1]) # optional - macaulay2
      7/36
      sage: hodge_integral(3,[3,2,1],[]) # optional - macaulay2
      1/1451520
      sage: hodge_integral(1,[1],[],n=1, method='stupid')
      1/24
      sage: hodge_integral(4,[2],[],[7]) == hodge_integral(4,[2],[],[7], method='stupid') # optional - macaulay2
      True
    """
    if n is None:
        n = len(psis)
    else:
        if len(psis) > n:
            raise ValueError(
                "The number of distinct psi-clases is higher than the number of points")
    return cashable_hodge_integral(g, tuple(sorted(lambdas)), tuple([0] * (n - len(psis)) + sorted(psis)), tuple(sorted(kappas)), method=method)


@cached_function
def cashable_hodge_integral(g, lambdas, psis, kappas, method='macaulay2'):
    r"""
        Computes a Hodge integral and is cashable. Is called by the method ``hodge_integral``.
    """
    n = len(psis)
    if (g, n) == (0, 3):
        method = 'stupid'  # avoid problems with Macaulay2 in trivial case
    if method == 'stupid':
        R = TautologicalRing(g, n)
        monomial = prod(lambdaclass(lam, g, n) for lam in lambdas) * R.one()
        monomial *= prod(psiclass(i + 1, g, n) **
                         psis[i] for i in range(n) if not psis[i] == 0)
        monomial *= prod(kappaclass(i, g, n) for i in kappas)
        return monomial.evaluate()
    elif method == 'macaulay2':
        # Initialize Macaulay2 interface and load the HodgeIntegrals package
        # print('needsPackage "HodgeIntegrals"')
        macaulay2('needsPackage "HodgeIntegrals"')

        # Set up the hodgeRing with appropriate dimensions
        # print(f'R = hodgeRing({g}, {n})')
        macaulay2(f'R = hodgeRing({g + n + 1}, {g + n + 1})')

        # Create the monomial expression
        # Lambda classes
        lambda_expr = '*'.join([f'lambda_{lam}' for lam in lambdas]
                               ) if lambdas else '1'

        # Psi classes
        psi_expr = '*'.join([f'psi_{i + 1}^{psis[i]}' for i in range(n)
                            if psis[i] > 0])
        if not psi_expr:
            psi_expr = '1'

        # Kappa classes
        kappa_expr = '*'.join([f'kappa_{kap}' for kap in kappas]
                              ) if kappas else '1'

        # Combine all expressions
        if lambda_expr == '1' and psi_expr == '1' and kappa_expr == '1':
            expr = '1'  # Special case for trivial integral
        else:
            expr = '*'.join([e for e in [lambda_expr,
                            psi_expr, kappa_expr] if e != '1'])

        # print(f'result = integral({g}, {n}, {expr})')
        # Calculate the integral
        macaulay2(f'result = integral({g}, {n}, {expr})')

        # Lift the result to QQ and convert to a Sage rational
        macaulay2('qq_result = lift(result, QQ)')
        m2_result = macaulay2('qq_result')
        # print(m2_result)

        # Convert to Sage rational
        return m2_result.sage()

    raise NotImplementedError("Invalid method. Choose 'macaulay2' or 'stupid'")
