from sage.combinat.posets.posets import FinitePoset
from sage.rings.integer_ring import ZZ
from sage.functions.other import floor, binomial, factorial
from sage.misc.functional import symbolic_prod as product
from sage.misc.functional import symbolic_sum as sum
from sage.misc.misc_c import prod
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.rational_field import QQ
from sage.symbolic.ring import SR
from sage.combinat.subset import Subsets
from sage.misc.prandom import randint

from sage.misc.cachefunc import cached_function

from admcycles.double_ramification_cycle import multivariate_interpolate, DR_cycle
from admcycles.admcycles import fundclass, psiclass, list_strata
from admcycles.logtaut.picgraph import acyclic_flows, FlowOnGraph


@cached_function
def monodromy_graphs(g, A, num_target_edges=None, scalar_out=True):
    r"""
    Return list of stable graphs of genus g with an acyclic flow that balances
    the input vector A (summing to the degree of omega_log^k).
    Does not list graphs with multiple vertices over same vertex in image.

    By default, the output is a list of entries gamma of type FlowOnGraph.
    For scalar_out=True, the entries of the list are

    (gamma, Itot, num_ext, num_aut)

    where Itot is the product of slopes on edges, num_ext is the number of linear
    extensions of the ordering on the vertices, and num_aut is the number of automorphisms
    of the abstract graph Gamma.

    NOTE:
    Currently the program will not remove duplicates in the list obtained by acting
    with automorphisms of the graph Gamma. In formulas, one should divide by num_aut.
    """
    n = len(A)
    assert sum(A) % (2 * g - 2 + n) == 0
    k = ZZ(sum(A) // (2 * g - 2 + n))
    if num_target_edges is not None:
        maxedge = num_target_edges + g
    else:
        maxedge = 3 * g - 3 + n
    result = [[] for i in range(maxedge + 1)]
    for gamma in (gam for e in range(maxedge + 1) for gam in list_strata(g, n, e)):
        weights = [k * (2 * gamma.genera(v) - 2 + len(gamma.legs(v)))
                   - sum(A[i - 1] for i in gamma.list_markings(v)) for v in range(gamma.num_verts())]
        AF = acyclic_flows(weights, gamma.legs(), gamma.edges())
        for Idi in AF:
            Idi.update({i + 1: ai for i, ai in enumerate(A)})
            Fgamma = FlowOnGraph(
                gamma.genera(), gamma.legs(), gamma.edges(), Idi)
            assert Fgamma.is_Suzumura_consistent()
            assert all([sum(Idi[h] for h in gamma.legs(v)) == k * (2 * gamma.genera(v) -
                       2 + len(gamma.legs(v))) for v in range(gamma.num_verts())])

            digr = Fgamma._digraph(contract=True)
            P = FinitePoset(digr)

            nte = gamma.num_verts() - 1  # number of target edges

            if not scalar_out:
                result[nte].append(Fgamma)
            else:
                Itot = prod(abs(Idi[e0]) for e0, _ in gamma.edges())
                num_ext = len(P.linear_extensions())
                num_aut = gamma.automorphism_number()
                result[nte].append((Fgamma, Itot, num_ext, num_aut))

    if num_target_edges is not None:
        return result[num_target_edges]
    return sum(result, [])


def k_leaky_descendant(g, A, psi_exp=None, termsout=False):
    r"""
    Compute the k-leaky double Hurwitz descendant h_{g,A} by enumerating monodromy graphs.

    EXAMPLES:

      Some classical double Hurwitz numbers (k=0)::

        sage: from admcycles.logtaut.k_leaky_numbers import k_leaky_descendant
        sage: k_leaky_descendant(0,[5,4,-4,-2,-3])
        240
        sage: k_leaky_descendant(2,[2,-2])
        1/2
        sage: k_leaky_descendant(1,[5,-2,-3])
        75

      Some k-leaky Hurwitz numbers::

        sage: k_leaky_descendant(1, [5,-1,-1])
        47/2

      Inserting a psi_1^1 at the first marked point::

        sage: k_leaky_descendant(1, [7,-3,-1], psi_exp = [1,0,0])
        51/4

      It's also possible to print the individual contributions from monodromy graphs::

        sage: k_leaky_descendant(1, [5,-3], termsout=True)
        [([0, 1] [[1, 2, 3], [4]] [(3, 4)] {4: 1, 3: -1, 1: 5, 2: -3}, 1, -1/24),
         ([0, 0] [[1, 2, 5], [3, 4, 6]] [(3, 4), (5, 6)] {3: 0, 4: 0, 6: 1, 5: -1, 1: 5, 2: -3},
          0,
          0),
         ([0, 0] [[1, 3, 5], [2, 4, 6]] [(3, 4), (5, 6)] {4: 3, 3: -3, 6: 1, 5: -1, 1: 5, 2: -3},
          3,
          3/2),
         ([0, 0] [[1, 3, 5], [2, 4, 6]] [(3, 4), (5, 6)] {4: 2, 3: -2, 6: 2, 5: -2, 1: 5, 2: -3},
          4,
          2),
         ([0, 0] [[1, 3, 5], [2, 4, 6]] [(3, 4), (5, 6)] {4: 1, 3: -1, 6: 3, 5: -3, 1: 5, 2: -3},
          3,
          3/2)]
    """
    n = len(A)
    if psi_exp is None:
        psi_exp = [0 for a in A]
    b = 2 * g - 3 + n - sum(psi_exp)
    if termsout:
        result = []
    else:
        result = 0
    for gamma, Itot, num_ext, num_aut in monodromy_graphs(g, tuple(A), num_target_edges=b):
        if any(ei != 0 for ei in psi_exp):
            contrib = 1
            # only run the block below if we have psi-insertions; otherwise the contribution is 1
            for v in range(gamma.num_verts()):
                gv, nv = gamma.genera(v), gamma.num_legs(v)
                if gv == 0:
                    D = fundclass(0, nv)
                else:
                    D = DR_cycle(gamma.genera(v), [
                                 gamma.flow[l] for l in gamma.legs(v)])
                p = prod(psiclass(
                    i + 1, gv, nv)**psi_exp[l - 1] for i, l in enumerate(gamma.legs(v)) if l <= n)
                contrib *= (D * p).evaluate()
        else:
            # manually note contributions from cul-de-sacs
            contrib = (-ZZ(1) / 24)**sum(1 for v, gv in enumerate(gamma.genera())
                                         if gv == 1 and gamma.num_legs(v) == 1)
        if termsout:
            result += [(gamma, Itot, contrib * Itot * num_ext / num_aut)]
        else:
            result += contrib * Itot * num_ext / num_aut
    return result


def k_tot_ram_formula(g, m, psi_exp=None, convention='dnu'):
    r"""
    Return double Hurwitz number with branch conditions and psi-insertions for total ramification
    d > 0 over 0 and nu1, ..., num > 0 over infinity.

    For convention = 'dnu', express answer in variables, d, nu1, ..., num.
    For convention = 'dk', use variables d, k, nu1, ..., nu(m-1).

    Note: This intersection lives on Mbar_{g,m+1}.

    EXAMPLES::

        sage: from admcycles.logtaut.k_leaky_numbers import k_tot_ram_formula
        sage: g = k_tot_ram_formula(0, 4, convention='dk')
        sage: factor(g)
        (3) * (k - 2*d) * (k - d)
    """
    n = m  # artifact from relabelling late in development
    if psi_exp is None:
        psi_exp = [0 for i in range(n + 1)]
    b = 2 * g - 3 + (n + 1) - sum(psi_exp)
    deg = b + 2 * g

    def f(*A):
        return k_leaky_descendant(g, list(A), psi_exp)
        # return tropical_double_Hurwitz(g, list(A))
    R = PolynomialRing(QQ, 'k,d,' + ','.join(f"nu{i}" for i in range(1, n + 1)))
    generator = list(R.gens()[1:])
    # generator[0] = - generator[0] # d has negative sign
    k = R.gens()[0]
    shift = [(n + 3) * (2 * g - 2 + n + 1) * (1 + floor((deg + 1) / QQ(2)))] + \
        [-(2 * g - 2 + n + 1) * (1 + floor((deg + 1) / QQ(2)))
         for i in range(n + 1)]

    prelim = multivariate_interpolate(
        f, deg, n + 1, R=R, generator=generator, gridshift=shift, gridwidth=2 * g - 2 + n + 1)
    prelim = prelim.subs({generator[i]: -generator[i]
                         for i in range(1, n + 1)})
    if convention == 'dnu':
        return prelim
    # print(prelim)
    # previous: prelim = prelim.subs({generator[-1]:-sum(generator[:-1])+k*(2*g-2+n+1)})
    elif convention == 'dk':
        prelim = prelim.subs(
            {generator[-1]: generator[0] - sum(generator[1:-1]) - k * (2 * g - 2 + n + 1)})
        return prelim
    else:
        raise ValueError('convention must be "dnu" or "dk"')


def fast_k_tot_ram_formula(m, psi_exp=None):
    r"""
    Return double Hurwitz number with branch conditions and psi-insertions for total ramification
    d over 0 and nu1, ..., num over the other points, in genus 0, expressed in variables d,k.
    This lives on Mbar_{0,m+1}!

    EXAMPLES::

        sage: from admcycles.logtaut.k_leaky_numbers import fast_k_tot_ram_formula
        sage: factor(fast_k_tot_ram_formula(3))
        2*d - k
        sage: factor(fast_k_tot_ram_formula(4))
        (3) * (d - k) * (2*d - k)
        sage: factor(fast_k_tot_ram_formula(5))
        (6) * (d - k) * (2*d - 3*k) * (2*d - k)
    """
    n = m  # artifact from relabelling late in development
    g = 0
    if psi_exp is None:
        psi_exp = [0 for i in range(n + 1)]
    b = 2 * g - 3 + (n + 1) - sum(psi_exp)
    A = [-n] + [1 for i in range(n)]
    R = PolynomialRing(
        QQ, 'd,' + ','.join(f"nu{i}" for i in range(1, n + 1)) + ',k')
    marking_weights = list(R.gens()[:-1])
    marking_weights[0] = - marking_weights[0]  # -d
    k = R.gens()[-1]
    result = 0

    for gamma, _, num_ext, num_aut in monodromy_graphs(g, tuple(A), num_target_edges=b):
        coef = (gamma.to_tautological_class() * prod(psiclass(i + 1, g,
                n + 1)**psi_exp[i] for i in range(n + 1))).evaluate()
        if coef == 0:
            continue

        flows = fancy_flow_solve(gamma, marking_weights, k)

        result += coef * prod(flows) * num_ext / num_aut
    return (-1)**b * result.subs({marking_weights[-1]: -sum(marking_weights[:-1]) + k * (2 * g - 2 + n + 1)}).subs(k=-k)


def fancy_flow_solve(gamma, marking_weights, k):
    r"""
    Return the absolute values of the flow on the tree gamma which balances out
    the line bundle omega_log^k(sum_i marking_weights[i] * p_i).

    EXAMPLES::

        sage: from admcycles import StableGraph
        sage: from admcycles.logtaut.k_leaky_numbers import fancy_flow_solve
        sage: gamma = StableGraph([0, 0],[[1,3,5], [2,4,6]],[(5,6)])
        sage: fancy_flow_solve(gamma, [1,2,3,-6], 0)
        [4]
    """
    if gamma.num_verts() == 1:
        return []
    v0 = min(v for v in range(gamma.num_verts()) if gamma.num_legs(
        v) - len(gamma.list_markings(v)) == 1 and 1 not in gamma.legs(v))  # find leaf
    wt = k * (-2 + gamma.num_legs(v0)) - \
        sum(marking_weights[i - 1] for i in gamma.list_markings(v0))
    e = [e for e in gamma.edges() if e[0] in gamma.legs(v0)
         or e[1] in gamma.legs(v0)][0]
    if e[0] in gamma.legs(v0):
        otherhe = e[1]
    else:
        otherhe = e[0]
    gc = gamma.copy()
    newverts = list(range(gamma.num_verts()))
    newverts.pop(v0)
    outgoing_legs = [l for l in range(
        1, gamma.n() + 1) if l not in gamma.legs(v0)]
    newweights = [marking_weights[i - 1] for i in outgoing_legs]
    outgoing_legs.append(otherhe)
    newweights.append(-wt)

    gc, _, _ = gamma.extract_subgraph(newverts, outgoing_legs=outgoing_legs)
    return [wt] + fancy_flow_solve(gc, newweights, k)


@cached_function
def J_formula(e0, e1, d, a, m):
    r"""
    Returns the number

    \int_{logDR_{0,A} psi_0^e0 psi_1^e1 branch_{m-2-e0-e1}}

    for A = (d, -a, -x2, ..., -xm).

    EXAMPLES::

        sage: from admcycles.logtaut.k_leaky_numbers import J_formula
        sage: d, a = var('d,a')
        sage: factor(J_formula(0, 0, d, a, 4))
        3*(2*d - k)*(d - k)
        sage: factor(J_formula(1, 0, d, a, 4))
        3*d - 3*k
        sage: factor(J_formula(2, 0, d, a, 6))
        10*(2*d - 3*k)*(d - 2*k)
    """
    n = m  # artifact from relabelling late in development
    k = SR('k')
    j = SR('j')
    # if no psi_1-term appears, use known formula
    if e1 == 0:
        return product(j, j, e0 + 2, n - 1) * product(d - j * k / 2, j, e0 + 1, n - 2)
    # if e0 = 0, e1 = n-2, then the answer is 1
    if e0 + e1 == n - 2:
        return binomial(n - 2, e0)

    # otherwise, do induction by rightmost vertex
    s1 = d - a - k * (n - 1)  # s1 = sum_{2 <= i <= n} x_i

    # summand when 1 on rightmost vertex
    fac1 = (k * (e1 + 1) + a) * binomial(n - 1,
                                         e1 + 1) + s1 * binomial(n - 2, e1)
    result = fac1 * J_formula(e0, 0, d, None, n - e1 - 1)

    # summand when rightmost vertex has two markings != 1
    fac2 = k * binomial(n - 1, 2) + s1 * binomial(n - 2, 1)
    result += fac2 * J_formula(e0, e1, d, a, n - 1)

    # print(f'fac1 : {fac1}\nJ1 : {J_formula(e0, 0, d, None, n-e1-1)}\nfac2: {fac2}\nJ2 : {J_formula(e0, e1, d, a, n-1)}')

    return result.expand().simplify()


@cached_function
def H_formula(g, n, convention='dk'):
    r"""
    Returns the one-part k-leaky Hurwitz number H_g(d,-nu1,...,-num) as a symbolic expression
    in d, k, nu1, ..., nu(m-1), calculated using the general recursion formula.

    EXAMPLES::

        sage: from admcycles.logtaut.k_leaky_numbers import H_formula
        sage: factor(H_formula(0, 4))
        3*(2*d - k)*(d - k)
        sage: factor(H_formula(1, 2))
        1/8*(4*nu1^2*d - 4*nu1*d^2 + 2*d^3 - 2*nu1^2*k + 14*nu1*d*k - 10*d^2*k - 6*nu1*k^2 + 16*d*k^2 - 6*k^3 - 2*d + k)*(d - k)
    """
    n = m  # artifact from relabelling late in development
    N = list(range(1, n + 1))
    d, k = SR('d'), SR('k')
    m, ell = SR('m'), SR('ell')
    A = [SR(f'nu{i}') for i in N]
    if g < 0:
        return ZZ(0)
    if g == 0:
        result = factorial(n - 1) * prod(d - i * k /
                                         2 for i in range(1, n - 1))
    if g >= 1:
        result = ZZ(0)
        # last vertex carries markings i,j
        for IJ in Subsets(N, 2):
            i, j = list(IJ)
            aijk = A[i - 1] + A[j - 1] + k
            Arg = [A[ell - 1] for ell in N if ell not in IJ] + [aijk]
            result += aijk * _H_eval(g, Arg)

        # print(n, H_formula(0,n+1), sum(sum(m*(A[i-1]+k-m),m,1,A[i-1]+k) for i in N))
        # last vertex carries marking i, connected to rest of the tropical curve by two edges
        result += ZZ(1) / 2 * sum(sum(m * (A[i - 1] + k - m) *
                                      _H_eval(g - 1, [A[ell - 1] for ell in N if ell != i] + [m, A[i - 1] + k - m]), m, 1, A[i - 1] + k) for i in N)

        # last vertex is cul-de-sac
        result += -k / ZZ(24) * _H_eval(g - 1, A + [k])

        # last vertex has three incoming edges from the left, no outgoing ones
        result += ZZ(1) / 6 * sum(sum(m * ell * (k - m - ell) *
                                      _H_eval(g - 2, A + [m, ell, k - m - ell]), ell, 0, k - m), m, 0, k)
    result = SR(result).expand()
    if convention is None:
        return result
    if convention == 'dk':
        return result.subs({A[-1]: d - sum(A[:-1]) - k * (2 * g - 2 + n + 1)}) if A else result


def _H_eval(g, Arg):
    r"""
    Evaluate the one-part k-leaky Hurwitz number H_g(d,-a1,...,-am) at
    a given vector Arg = (a1, ..., am).

    Note: Variables d, k remain unaffected, since they are invariant
    in the recursion for which _H_eval is used.

    TESTS::

        sage: from admcycles.logtaut.k_leaky_numbers import _H_eval
        sage: factor(_H_eval(1, [0, 0]))
        1/8*(2*d^3 - 10*d^2*k + 16*d*k^2 - 6*k^3 - 2*d + k)*(d - k)
    """
    n = len(Arg)
    N = list(range(1, n + 1))
    A = [SR(f'nu{i}') for i in N]
    return H_formula(g, n).subs({avar: aval for avar, aval in zip(A, Arg)})


def _test_formula(g, d, A):
    r"""
    Check that the recursion formula for H_g(d,-a1,...,-am) gives the same
    result as the calculation via a sum of monodromy graphs.

    TESTS::

        sage: from admcycles.logtaut.k_leaky_numbers import _test_formula
        sage: _test_formula(0, 5, [1, 2, 2])
        (True, 10, 10)
        sage: _test_formula(1, 13, [1, 2, 2])
        (True, 39490, 39490)
        sage: _test_formula(2, 12, [])
        (True, 469/36, 469/36)
        sage: _test_formula(2, 11, [7])
        (True, 5310665/96, 5310665/96)
    """
    n = len(A)
    s = d - sum(A)
    if not s % (2 * g - 2 + n + 1) == 0:
        raise ValueError('Divisibility not satisfied')
    k = ZZ(s / (2 * g - 2 + n + 1))
    num1 = k_leaky_descendant(g, [d] + [-ai for ai in A])

    form = H_formula(g, n)
    N = list(range(1, n + 1))
    dvar, kvar = SR('d'), SR('k')
    Avar = [SR(f'nu{i}') for i in N]
    num2 = QQ(form.subs({kvar: k, dvar: d}).subs(
        {aivar: ai for aivar, ai in zip(Avar, A)}))

    return (num1 == num2, num1, num2)


def _test_case(g, m, maxval=10):
    r"""
    Generate a random test case (d, nu=(nu1,..,num)) for calculating the k-leaky
    double Hurwitz number H_g(d,-nu1,...,-num).

    TESTS::

        sage: from admcycles.logtaut.k_leaky_numbers import _test_case
        sage: _test_case(2,3)  # random
        (69, [3, 5, 7])
        sage: (69 - 3 - 5 - 7)/(2*2-2+4) # checking divisibility
        9
    """
    n = m  # artifact from relabelling late in development
    A = [randint(1, maxval) for i in range(n)]
    k = randint(0, maxval)
    d = k * (2 * g - 2 + n + 1) + sum(A)
    return (d, A)


def _auto_test(g, m, number=10, maxval=10):
    r"""
    Check that the recursion formula for H_g(d,-nu1,...,-num) gives the same
    result as the calculation via a sum of monodromy graphs for the given
    g, m in a number of randomly generated test cases.

    TESTS::

        sage: from admcycles.logtaut.k_leaky_numbers import _auto_test
        sage: b = _auto_test(1, 3)  # random
        29 [10, 9, 10] True 6828920 6828920
        39 [4, 10, 5] True 25473735/2 25473735/2
        42 [10, 7, 1] True 17296092 17296092
        51 [6, 2, 3] True 26159148 26159148
        37 [7, 9, 9] True 26529945/2 26529945/2
        21 [2, 5, 2] True 1020195/2 1020195/2
        15 [2, 6, 7] True 297000 297000
        41 [5, 1, 3] True 8932638 8932638
        39 [10, 10, 7] True 17938827 17938827
        68 [9, 10, 9] True 165390422 165390422
        sage: b
        True
    """
    n = m  # artifact from relabelling late in development
    for i in range(number):
        d, A = _test_case(g, n, maxval)
        bo, num1, num2 = _test_formula(g, d, A)
        if not bo:
            return False
        print(d, A, bo, num1, num2)
    return True
