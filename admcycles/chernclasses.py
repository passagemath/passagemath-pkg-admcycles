# encoding: utf-8
r"""
Chern Classes and Characters

This module provides functions to compute the Chern classes and characters
of (logarithmic) cotangent bundles of the moduli space of stable curves $\overline{\mathcal{M}}_{g,n}$.

This code was originally developed by Lycka Drakengren at ETH Zurich.
"""

from admcycles.admcycles import fundclass, psiclass, kappaclass, list_strata, prodtautclass, chern_char_to_class
from sage.arith.misc import factorial, binomial
from sage.combinat.combinat import bernoulli_polynomial
from sage.rings.integer_ring import ZZ
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.power_series_ring import PowerSeriesRing
from sage.rings.rational_field import QQ
from sage.functions.log import exp


def chlog_m(g, n, m):
    r"""
    Compute the m'th Chern character of the logarithmic cotangent bundle minus
    some terms which will be added later.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern character

    OUTPUT:

    A tautological class representing part of the m'th Chern character.

    EXAMPLES::

        sage: from admcycles.chernclasses import chlog_m
        sage: chlog_m(0, 4, 1)
        Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 13/12*(kappa_1)_0 - 1/12*psi_1 - 1/12*psi_2 - 1/12*psi_3 - 1/12*psi_4
    """
    B = bernoulli_polynomial(ZZ(2), m + ZZ(1)) / factorial(m + ZZ(1))
    C = bernoulli_polynomial(ZZ(1), m + ZZ(1)) / factorial(m + ZZ(1))
    km = kappaclass(m, g, n)
    psisum = ZZ(0) * fundclass(g, n)
    for i in range(n):
        psisum = psisum + psiclass(i + ZZ(1), g, n)**m
    return B * km - C * psisum


def toddinversepoly_m(m):
    r"""
    Compute the degree m term of the polynomial P(x) of Td^(-1)(N), where x = c1.

    This gives the inverse Todd class of the normal bundle.

    INPUT:

    - ``m`` -- non-negative integer; degree of the term

    OUTPUT:

    A polynomial in x representing the degree m term.

    EXAMPLES::

        sage: from admcycles.chernclasses import toddinversepoly_m
        sage: [toddinversepoly_m(e) for e in range(5)]
        [1, -1/2*x, 1/6*x^2, -1/24*x^3, 1/120*x^4]
    """
    # Create a local polynomial ring and power series ring
    R = PolynomialRing(QQ, 'x')
    x = R.gen()
    T = PowerSeriesRing(QQ, 'a', default_prec=m + 5)
    a = T.gen()

    # Calculate the polynomial P(a) = (1-exp(-a))/a
    P = (ZZ(1) - exp(-a)) / a

    desiredpoly = P[m] * x**m
    return desiredpoly


def ch_mfromboundary(g, n, m):
    r"""
    Compute the boundary term that is added to chlog_m to get the usual ch_m.

    This calculates the contribution to the m-th Chern character from
    the boundary strata.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern character

    OUTPUT:

    A tautological class representing the boundary contribution.

    EXAMPLES::

        sage: from admcycles.chernclasses import ch_mfromboundary
        sage: ch_mfromboundary(1, 1, 1)
        Graph :      [0] [[1, 2, 3]] [(2, 3)]
        Polynomial : 1/2
    """
    L = list_strata(g, n, ZZ(1))
    sum_term = ZZ(0) * fundclass(g, n)
    for divisor in L:
        aut = ZZ(1)  # counts number of automorphisms of the divisor
        genera = divisor.genera()
        if divisor.numvert() == ZZ(2):
            if genera[0] == genera[1]:
                if n == ZZ(0):
                    aut = ZZ(2)
        if divisor.numvert() == ZZ(1):
            aut = ZZ(2)

        # Handle the divisor with 2 vertices
        if divisor.numvert() == ZZ(2):
            # finds edges, e.g. [(5,6)] (there is only one)
            edges = divisor.edges()
            indexx = edges[0][0]  # outputs 5 in above example
            indexy = edges[0][1]  # outputs 6
            legs = divisor.legs()  # finds both sets of legs
            n1 = len(legs[0])  # number of legs in 1st vertex
            n2 = len(legs[1])  # number in 2nd

            countx = -ZZ(1)
            county = -ZZ(1)

            indx = ZZ(0)
            indy = ZZ(0)

            for i in legs[0]:
                countx = countx + ZZ(1)
                if i == indexx:
                    # this is the index in the psiclass of marking 5 in first vertex
                    indx = countx + ZZ(1)
            for i in legs[1]:
                county = county + ZZ(1)
                if i == indexy:
                    indy = county + ZZ(1)  # index of marking y

            psix = psiclass(indx, genera[0], n1)
            psiy = psiclass(indy, genera[1], n2)

            p = toddinversepoly_m(m - ZZ(1))
            R = PolynomialRing(QQ, 'x')
            polyinc1c2 = prodtautclass(divisor, protaut=[ZZ(0) * fundclass(genera[0], n1), ZZ(0) * fundclass(genera[1], n2)])

            for s in range(m):
                bincoeff = binomial(m - ZZ(1), s)
                exponent2 = m - ZZ(1) - s
                exponent1 = s
                polyinc1c2 = polyinc1c2 + R(p).coefficients()[0] * (-ZZ(1))**(m - ZZ(1)) * bincoeff * prodtautclass(divisor, protaut=[psix**exponent1, psiy**exponent2])

            sum_term = sum_term + (ZZ(1) / aut) * polyinc1c2.pushforward()

        # Handle the divisor with 1 vertex
        if divisor.numvert() == ZZ(1):
            # finds edges, e.g. [(5,6)] (there is only one)
            edges = divisor.edges()
            indx = edges[0][0]  # outputs 5 in above example
            indy = edges[0][1]  # outputs 6
            legs = divisor.legs()  # finds both sets of legs
            n1 = len(legs[0])  # number of legs on the single vertex

            psix = psiclass(indx, genera[0], n1)
            psiy = psiclass(indy, genera[0], n1)

            p = toddinversepoly_m(m - ZZ(1))
            R = PolynomialRing(QQ, 'x')
            polyinc1c2 = ZZ(
                0) * divisor.boundary_pushforward([fundclass(genera[0], n1)])

            for s in range(m):
                bincoeff = binomial(m - ZZ(1), s)
                exponent2 = m - ZZ(1) - s
                exponent1 = s
                polyinc1c2 = polyinc1c2 + R(p).coefficients()[0] * (-ZZ(1))**(m - ZZ(1)) * bincoeff * divisor.boundary_pushforward([psix**exponent1 * psiy**exponent2])

            sum_term = sum_term + (ZZ(1) / aut) * polyinc1c2

    return sum_term


def chernlogchar(g, n, m):
    r"""
    Compute the actual m-th Chern character of the logarithmic cotangent bundle.

    This function adds the contribution from the singular locus to chlog_m.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern character

    OUTPUT:

    A tautological class representing the m-th Chern character of the logarithmic cotangent bundle.

    EXAMPLES::

        sage: from admcycles.chernclasses import chernlogchar
        sage: chernlogchar(2, 0, 1)
        Graph :      [2] [[]] []
        Polynomial : 13/12*(kappa_1)_0
        <BLANKLINE>
        Graph :      [1] [[1, 2]] [(1, 2)]
        Polynomial : 1/24
        <BLANKLINE>
        Graph :      [1, 1] [[1], [2]] [(1, 2)]
        Polynomial : 1/24
    """
    L = list_strata(g, n, ZZ(1))
    sum_term = chlog_m(g, n, m)
    for divisor in L:
        aut = ZZ(1)
        genera = divisor.genera()
        if divisor.numvert() == ZZ(2):
            if genera[0] == genera[1]:
                if n == ZZ(0):
                    aut = ZZ(2)
        if divisor.numvert() == ZZ(1):
            aut = ZZ(2)
        edges = divisor.edges()
        indexx = edges[0][0]
        indexy = edges[0][1]
        legs = divisor.legs()

        # Handle the divisor with 2 vertices
        if divisor.numvert() == ZZ(2):
            n1 = len(legs[0])
            n2 = len(legs[1])
            countx = -ZZ(1)
            county = -ZZ(1)
            indx = ZZ(0)
            indy = ZZ(0)
            for i in legs[0]:
                countx = countx + ZZ(1)
                if i == indexx:
                    indx = countx + ZZ(1)
            for i in legs[1]:
                county = county + ZZ(1)
                if i == indexy:
                    indy = county + ZZ(1)
            psix = psiclass(indx, genera[0], n1)
            psiy = psiclass(indy, genera[1], n2)

            # Add the final term coming from the singular locus:
            C = bernoulli_polynomial(ZZ(1), m + ZZ(1)) / factorial(m + ZZ(1))
            psipoly = prodtautclass(divisor, protaut=[ZZ(
                0) * fundclass(genera[0], n1), ZZ(0) * fundclass(genera[1], n2)])
            for i in range(0, m):
                psipoly = psipoly + (prodtautclass(divisor, protaut=[(-psix)**i, fundclass(genera[1], n2)])) * (
                    prodtautclass(divisor, protaut=[fundclass(genera[0], n1), psiy**(m - ZZ(1) - i)]))
            sum_term = sum_term + C * (ZZ(1) / aut) * psipoly.pushforward()

        # Handle the divisor with 1 vertex
        if divisor.numvert() == ZZ(1):
            n1 = len(legs[0])
            indx = edges[0][0]
            indy = edges[0][1]
            psix = psiclass(indx, genera[0], n1)
            psiy = psiclass(indy, genera[0], n1)

            # Add the final term coming from the singular locus:
            C = bernoulli_polynomial(ZZ(1), m + ZZ(1)) / factorial(m + ZZ(1))
            psipoly = ZZ(
                0) * divisor.boundary_pushforward([fundclass(genera[0], n1)])
            for i in range(0, m):
                psipoly = psipoly + \
                    divisor.boundary_pushforward(
                        [(-psix)**i * psiy**(m - ZZ(1) - i)])
            sum_term = sum_term + C * (ZZ(1) / aut) * psipoly

    return sum_term


def chernlogclass(g, n, m):
    r"""
    Compute the m-th Chern class of the logarithmic cotangent bundle.

    This function converts the Chern character to a Chern class.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern class

    OUTPUT:

    A tautological class representing the m-th Chern class of the logarithmic cotangent bundle.

    EXAMPLES::

        sage: from admcycles.chernclasses import chernlogclass
        sage: from admcycles.double_ramification_cycle import DR_cycle
        sage: for g, n in [(0,3),(0,4),(0,5),(1,1),(1,2),(2,0)]:
        ....:     dim = 3*g-3+n
        ....:     for d in range(dim+1):
        ....:         A = chernlogclass(g,n,d)
        ....:         B = (-1)^ d * DR_cycle(g, [0 for i in range(n)], chiodo_coeff=True, k=-1, r_coeff=1, d=d)
        ....:         print(g,n,d, A == B)
        0 3 0 True
        0 4 0 True
        0 4 1 True
        0 5 0 True
        0 5 1 True
        0 5 2 True
        1 1 0 True
        1 1 1 True
        1 2 0 True
        1 2 1 True
        1 2 2 True
        2 0 0 True
        2 0 1 True
        2 0 2 True
        2 0 3 True
    """
    chernlogcharacter = ZZ(0) * fundclass(g, n)
    for i in range(0, m + ZZ(1)):
        chernlogcharacter = chernlogcharacter + chernlogchar(g, n, i)
    return chern_char_to_class(m, chernlogcharacter, g, n)


def ch_m(g, n, m):
    r"""
    Compute the m-th Chern character of the ordinary cotangent bundle of M_{g,n}^ct.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern character

    OUTPUT:

    A tautological class representing the m-th Chern character of the cotangent bundle.

    EXAMPLES::

        sage: from admcycles.chernclasses import ch_m
        sage: ch_m(2, 0, 1)
        Graph :      [2] [[]] []
        Polynomial : 13/12*(kappa_1)_0
        <BLANKLINE>
        Graph :      [1] [[1, 2]] [(1, 2)]
        Polynomial : -11/24
        <BLANKLINE>
        Graph :      [1, 1] [[1], [2]] [(1, 2)]
        Polynomial : -11/24
    """
    return chernlogchar(g, n, m) - ch_mfromboundary(g, n, m)


def chernclass(g, n, m):
    r"""
    Compute the m-th Chern class of the ordinary cotangent bundle.

    This function converts the Chern character to a Chern class.

    INPUT:

    - ``g`` -- non-negative integer; genus
    - ``n`` -- non-negative integer; number of marked points
    - ``m`` -- non-negative integer; order of the Chern class

    OUTPUT:

    A tautological class representing the m-th Chern class of the cotangent bundle.

    EXAMPLES::

        sage: from admcycles.chernclasses import chernclass
        sage: gnlist = [(0,3),(0,4),(0,5),(1,1),(1,2),(2,0),(2,1)]
        sage: for g, n in gnlist:
        ....:     dim = 3*g-3+n
        ....:     print(g,n,(-1)**dim * chernclass(g,n,dim).evaluate())
        0 3 1
        0 4 2
        0 5 7
        1 1 5/12
        1 2 1/2
        2 0 119/1440
        2 1 247/1440
    """
    cherncharacter = ZZ(0) * fundclass(g, n)
    for i in range(0, m + ZZ(1)):
        cherncharacter = cherncharacter + ch_m(g, n, i)
    return chern_char_to_class(m, cherncharacter, g, n)
