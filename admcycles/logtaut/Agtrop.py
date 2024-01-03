from sage.structure.element import is_Matrix, is_Vector
from sage.all import sqrt, ZZ
from sage.rings.rational_field import QQ
from sage.geometry.cone import ConvexRationalPolyhedralCone
from sage.geometry.cone import Cone
from sage.matrix.constructor import matrix
from sage.modules.free_module_element import vector
from sage.modules.free_quadratic_module_integer_symmetric import IntegralLattice
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing

import itertools

from admcycles.logtaut.picgraph import logDR


def varname(g, i, j):
    r"""
    Return name (as string) of the (i,j) entry of the pairing matrix.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import varname
        sage: varname(4,2,3)
        'a23'
        sage: varname(12,4,2)
        'a_2_4'
    """
    i, j = sorted((i, j))
    if g < 10:
        return f'a{i}{j}'
    else:
        return f'a_{i}_{j}'


def pairing_coordinates(g):
    r"""
    Return polynomial ring in entries of the universal pairing matrix for
    abelian varieties of dimension g, and the pairing matrix itself.

    Variable names are 'aij' for g<10 and 'a_i_j' for g>10, where i<=j.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import pairing_coordinates
        sage: R, M = pairing_coordinates(3); R
        Multivariate Polynomial Ring in a11, a12, a13, a22, a23, a33 over Rational Field
        sage: M
        [a11 a12 a13]
        [a12 a22 a23]
        [a13 a23 a33]
    """
    if g < 10:
        var_names = ','.join(f'a{i}{j}' for i in range(1, g + 1)
                             for j in range(i, g + 1))
    else:
        var_names = ','.join(f'a_{i}_{j}' for i in range(
            1, g + 1) for j in range(i, g + 1))
    R = PolynomialRing(QQ, var_names)
    M = matrix(R, [[R(varname(g, i, j)) for i in range(1, g + 1)]
               for j in range(1, g + 1)])
    return R, M


def act(G, f):
    r"""
    Computes (left) action of matrix G in GL_g(ZZ) on the object f.

    - f matrix:     return G f G^Transpose.
    - f vector:     return G f G^Transpose, interpreting f as symmetric matrix.
    - f polynomial: return (x -> f(G^(-1) x G^(-1, Transpose)))
    - f cone:       return cone spanned by G r G^Transpose for r in the rays of f
                    (assumption: ambient space of cone = vector representation
                     of symmetric matrices)

    In this way, one has (Gf)(gM) = f(M) for M a matrix, f a polynomial.

    EXAMPLES:

    Acting on matrices::

        sage: from admcycles.logtaut.Agtrop import pairing_coordinates, act, mat_to_vect
        sage: G = matrix([[1,1],[0,1]])
        sage: _, M = pairing_coordinates(2)
        sage: act(G, M)
        [a11 + 2*a12 + a22         a12 + a22]
        [        a12 + a22               a22]

    Acting on vectors::

        sage: v = mat_to_vect(M); v
        (a11, a12, a22)
        sage: act(G, v)
        (a11 + 2*a12 + a22, a12 + a22, a22)

    Acting on cones::

        sage: C = Cone([[1, 1, 1], [1, 0, 0], [0, 0, 1]])
        sage: act(G, C).rays()
        N(4, 2, 1),
        N(1, 0, 0),
        N(1, 1, 1)
        in 3-d lattice N

    Acting on polynomials::

        sage: f = M[0,0]+3*M[0,1]; f
        a11 + 3*a12
        sage: act(G, f)
        a11 + a12 - 2*a22
    """
    g = G.nrows()
    if is_Matrix(f):
        return G * f * G.transpose()
    elif is_Vector(f):
        return mat_to_vect(act(G, vect_to_mat(f)))
    elif isinstance(f, ConvexRationalPolyhedralCone):
        return Cone([act(G, v) for v in f.rays()])
    else:
        R, M = pairing_coordinates(g)
        Mact = act(G.inverse(), M)
        subsdict = {R(varname(g, i, j)): Mact[i - 1, j - 1]
                    for i in range(1, g + 1) for j in range(i, g + 1)}
        return f.subs(subsdict)


def mat_to_vect(M, check=True):
    r"""
    Convert a symmetrix gxg matrix M into a vector of length g*(g+1)/2.

    Entries: m11, m12, ..., m1g, m22, m23, ..., mgg.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import mat_to_vect
        sage: M = matrix([[17,3],[3,2]])
        sage: mat_to_vect(M)
        (17, 3, 2)
    """
    if check:
        assert M.is_symmetric()
    g = M.nrows()
    return vector([M[i, j] for i in range(g) for j in range(i, g)])


def g_from_n(n, check=True):
    r"""
    Determine the value of g given the length n of a vector
    representing a symmetric g x g matrix.

    The length n should be such that n = g*(g+1)/2.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import g_from_n
        sage: g_from_n(6)
        3
        sage: g_from_n(10)
        4
    """
    g = -1 / 2 + \
        sqrt(1 / 4 + 2 * n)  # This comes from solving the quadratic equation for g: g*(g+1)/2 = n
    assert g in ZZ, "The result is not an integer, invalid vector length"
    return ZZ(g)


def vect_to_mat(v):
    r"""
    Convert a vector of length g*(g+1)/2 into a symmetrix gxg matrix.

    Entries: m11, m12, ..., m1g, m22, m23, ..., mgg.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import pairing_coordinates, vect_to_mat
        sage: R, M = pairing_coordinates(3); R
        Multivariate Polynomial Ring in a11, a12, a13, a22, a23, a33 over Rational Field
        sage: N = vect_to_mat(R.gens()); N
        [a11 a12 a13]
        [a12 a22 a23]
        [a13 a23 a33]
        sage: M == N
        True
    """
    n = len(v)  # 2n = g^2 + g
    g = g_from_n(n)
    rows = [[None for i in range(g)] for j in range(g)]
    count = 0
    for i in range(g):
        for j in range(i, g):
            rows[i][j] = v[count]
            rows[j][i] = v[count]
            count += 1
    return matrix(rows)


def graph_pairing_matrix(gamma):
    r"""
    On stable graph gamma this computes the pairing matrix on H_1(gamma) for
    a basis given by a spanning tree. Entries of the matrix are linear polynomials
    in the variables x0, ..., x(m-1) associated to the m edges of gamma.

    EXAMPLES::

        sage: from admcycles import StableGraph
        sage: from admcycles.logtaut.Agtrop import graph_pairing_matrix
        sage: gamma = StableGraph([0, 0], [[1, 3, 5], [2, 4, 6]], [(1, 2), (3, 4), (5, 6)])
        sage: gamma.cycle_basis()
        [(-1, 1, 0), (-1, 0, 1)]
        sage: graph_pairing_matrix(gamma)
        [x0 + x1      x0]
        [     x0 x0 + x2]
    """
    m = gamma.num_edges()
    R = PolynomialRing(QQ, 'x', m)
    x = R.gens()
    cycle_basis = gamma.cycle_basis()
    M = matrix([[sum(a[k] * b[k] * x[k] for k in range(m))
               for a in cycle_basis] for b in cycle_basis])
    return M


def pairing_cone(gamma):
    r"""
    Return the cone of all pairing matrices that can be obtained from gamma in its
    standard cycle basis (ambient space = vectors representing symmetrix b1 x b1
    matrices, where b1 = first Betti number of gamma).
    EXAMPLES::

        sage: from admcycles import StableGraph
        sage: from admcycles.logtaut.Agtrop import pairing_cone
        sage: gamma = StableGraph([0, 0], [[1, 3, 5], [2, 4, 6]], [(1, 2), (3, 4), (5, 6)])
        sage: pairing_cone(gamma).rays()
        N(1, 1, 1),
        N(1, 0, 0),
        N(0, 0, 1)
        in 3-d lattice N
        """
    M = graph_pairing_matrix(gamma)
    R = M[0, 0].parent()
    x = R.gens()
    return Cone([mat_to_vect(M.derivative(xi)) for xi in x])


def lambdag_formula(gamma, kernel_out=False):
    r"""
    Compute the piecewise polynomial in the pairing matrix entries inferred from the
    corresponding Pixton formula on the stable graph gamma.

    Returns a pair (C, f) of a cone C and a polynomial f. Only works for gamma maximal
    right now.

    EXAMPLES::

        sage: from admcycles import StableGraph, list_strata
        sage: from admcycles.logtaut.Agtrop import lambdag_formula
        sage: gamma = StableGraph([0, 0], [[1, 3, 5], [2, 4, 6]], [(1, 2), (3, 4), (5, 6)])
        sage: C, f = lambdag_formula(gamma)
        sage: C.rays()
        N(1, 1, 1),
        N(1, 0, 0),
        N(0, 0, 1)
        in 3-d lattice N
        sage: f
        -1/240*a11^2 + 1/120*a11*a12 - 7/360*a12^2 + 1/144*a11*a22 + 1/120*a12*a22 - 1/240*a22^2
        sage: a11, a12, a22 = f.parent().gens()
        sage: f == -1/240 * (a11^2 + a22^2 + 3*a12^2 - 2*a11*a12 - 2*a12*a22) + 1/144 *(a11 * a22 - a12^2)
        True

   TESTS::

        sage: gamma = list_strata(3,0,6)[-1]
        sage: C, f = lambdag_formula(gamma); C
        6-d cone in 6-d lattice N
        sage: C.rays()
        N(1, 1,  0, 1, 0, 0),
        N(1, 0, -1, 0, 0, 1),
        N(0, 0,  0, 1, 1, 1),
        N(1, 0,  0, 0, 0, 0),
        N(0, 0,  0, 1, 0, 0),
        N(0, 0,  0, 0, 0, 1)
        in 6-d lattice N
        sage: f
        -1/2016*a11^3 + 1/672*a11^2*a12 - 17/5040*a11*a12^2 + 1/420*a12^3 - 1/672*a11^2*a13 + 1/336*a11*a12*a13 - 17/5040*a12^2*a13 - 17/5040*a11*a13^2 + 17/5040*a12*a13^2 - 1/420*a13^3 + 1/2880*a11^2*a22 + 1/840*a11*a12*a22 - 17/5040*a12^2*a22 + 1/1440*a11*a13*a22 + 1/840*a12*a13*a22 + 7/4320*a13^2*a22 + 1/2880*a11*a22^2 + 1/672*a12*a22^2 + 1/2880*a13*a22^2 - 1/2016*a22^3 - 1/2880*a11^2*a23 - 1/840*a11*a12*a23 + 17/5040*a12^2*a23 + 1/840*a11*a13*a23 - 71/7560*a12*a13*a23 + 17/5040*a13^2*a23 - 1/1440*a11*a22*a23 - 1/336*a12*a22*a23 + 1/840*a13*a22*a23 + 1/672*a22^2*a23 + 7/4320*a11*a23^2 + 17/5040*a12*a23^2 - 17/5040*a13*a23^2 - 17/5040*a22*a23^2 + 1/420*a23^3 + 1/2880*a11^2*a33 - 1/1440*a11*a12*a33 + 7/4320*a12^2*a33 - 1/840*a11*a13*a33 + 1/840*a12*a13*a33 - 17/5040*a13^2*a33 - 1/1728*a11*a22*a33 - 1/1440*a12*a22*a33 + 1/1440*a13*a22*a33 + 1/2880*a22^2*a33 - 1/1440*a11*a23*a33 - 1/840*a12*a23*a33 + 1/336*a13*a23*a33 + 1/840*a22*a23*a33 - 17/5040*a23^2*a33 + 1/2880*a11*a33^2 - 1/2880*a12*a33^2 - 1/672*a13*a33^2 + 1/2880*a22*a33^2 + 1/672*a23*a33^2 - 1/2016*a33^3
   """
    g = gamma.g()
    pol = logDR(g, ())[1]
    for k in pol._polydict:
        if gamma.is_isomorphic(k):
            gamma = k
            break
    # TODO: fails for non-standard form of gamma
    u = pol._polydict[gamma].degree_part(g)
    # polynomial in x0, ..., x(3g-4) associated to 3g-3 edges of gamma
    poly = list(u._polydict.values())[0]

    # compute dictionary sending the xi to coordinates akm on the universal pairing matrix
    # in general, this question does not have a unique solution if the pairing cone
    # of gamma is not full-dimensional
    GP = graph_pairing_matrix(gamma)
    R = GP[0, 0].parent()
    x = R.gens()
    # this is vector of length g*(g+1)/2 with entries = linear polynomials in xi
    GPv = mat_to_vect(GP)
    trafomat = matrix(QQ, [GPv.derivative(xi) for xi in x])
    trafo_inverse = trafomat.pseudoinverse(algorithm="exact")
    # print(GP)

    T, A = pairing_coordinates(g)
    aij = T.gens()
    # sols = [trafomat.solve_right(vector([(1 if j == i else 0) for j in range(g*(g+1)/2)])) for i in range(g*(g+1)/2)]
    Ker = trafomat.kernel()

    # Check that poly is constant on cosets of Ker
    part_der = vector([poly.derivative(xi) for xi in x])
    assert all([sum(a * b for a, b in zip(part_der, v))
               == 0 for v in Ker.basis()])

    # subsdict = {xi: sum(sols[k][m]*mono for m, mono in enumerate(aij)) for k, xi in enumerate(x)}
    subsdict = {xi: sum(trafo_inverse[m][k] * mono for m,
                        mono in enumerate(aij)) for k, xi in enumerate(x)}
    # print(subsdict)

    if not kernel_out:
        return (pairing_cone(gamma), poly.subs(subsdict))
    Ker_T = trafomat.transpose().kernel()
    polys_vanishing = T.ideal(
        [sum(a * b for a, b in zip(u, aij)) for u in Ker_T.basis()])
    return (pairing_cone(gamma), poly.subs(subsdict), polys_vanishing)


def GL_stabilizer(f, list_out=True):
    r"""
    Computes the stabilizer of G in GL(ZZ) fixing the object f under the action
    f -> G f G^Transpose.
    By default (list_out=True) return a list of matrices.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import GL_stabilizer, act
        sage: M = matrix([[2,1],[1,2]])
        sage: L = GL_stabilizer(M); L
        [
        [1 0]  [ 1 -1]  [ 0 -1]  [-1  0]  [-1  1]  [ 0  1]  [ 1  0]  [ 1 -1]
        [0 1], [ 1  0], [ 1 -1], [ 0 -1], [-1  0], [-1  1], [ 1 -1], [ 0 -1],
        <BLANKLINE>
        [ 0 -1]  [-1  0]  [-1  1]  [0 1]
        [-1  0], [-1  1], [ 0  1], [1 0]
        ]
        sage: [O*M*O.transpose() for O in L]
        [
        [2 1]  [2 1]  [2 1]  [2 1]  [2 1]  [2 1]  [2 1]  [2 1]  [2 1]  [2 1]
        [1 2], [1 2], [1 2], [1 2], [1 2], [1 2], [1 2], [1 2], [1 2], [1 2],
        <BLANKLINE>
        [2 1]  [2 1]
        [1 2], [1 2]
        ]

    This is compatible with our conventions::

        sage: all([act(O, M)==M for O in L])
        True

    Different matrices can have different stabilizer cardinalities::

        sage: m = matrix([[17,0],[0,2]])
        sage: len(GL_stabilizer(m))
        4

    Computing the stabilizer of a cone::

        sage: C = Cone([[1,1,1],[1,0,0],[0,0,1]])
        sage: O = GL_stabilizer(C); len(O)
        12
        sage: [act(o, C).is_equivalent(C) for o in O]
        [True, True, True, True, True, True, True, True, True, True, True, True]
    """
    if is_Matrix(f):
        L = IntegralLattice(f)
        O = L.orthogonal_group()
        assert O.is_finite()
        return [matrix(m) for m in O]
    elif isinstance(f, ConvexRationalPolyhedralCone):
        barycenter = sum(f.rays(), f.ambient_vector_space().zero())
        M = vect_to_mat(barycenter)
        O = GL_stabilizer(M)
        S = set([vector(r) for r in f.rays()])
        return [o for o in O if set([vector(act(o, r), immutable=True) for r in S]) == S]


def GL_n_ZZ_enumerate(n, C = None, r=1):
    r"""
    Return all matrices in GL_n(ZZ) whose infinity-distance to the matrix C
    is at most r (defaults: C = 0, r = 1).

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import GL_n_ZZ_enumerate
        sage: list(GL_n_ZZ_enumerate(2))
        [
        [-1 -1]  [-1 -1]  [-1 -1]  [-1 -1]  [-1  0]  [-1  0]  [-1  0]  [-1  0]
        [-1  0], [ 0 -1], [ 0  1], [ 1  0], [-1 -1], [-1  1], [ 0 -1], [ 0  1],
        <BLANKLINE>
        [-1  0]  [-1  0]  [-1  1]  [-1  1]  [-1  1]  [-1  1]  [ 0 -1]  [ 0 -1]
        [ 1 -1], [ 1  1], [-1  0], [ 0 -1], [ 0  1], [ 1  0], [-1 -1], [-1  0],
        <BLANKLINE>
        [ 0 -1]  [ 0 -1]  [ 0 -1]  [ 0 -1]  [ 0  1]  [ 0  1]  [ 0  1]  [ 0  1]
        [-1  1], [ 1 -1], [ 1  0], [ 1  1], [-1 -1], [-1  0], [-1  1], [ 1 -1],
        <BLANKLINE>
        [0 1]  [0 1]  [ 1 -1]  [ 1 -1]  [ 1 -1]  [ 1 -1]  [ 1  0]  [ 1  0]
        [1 0], [1 1], [-1  0], [ 0 -1], [ 0  1], [ 1  0], [-1 -1], [-1  1],
        <BLANKLINE>
        [ 1  0]  [1 0]  [ 1  0]  [1 0]  [ 1  1]  [ 1  1]  [1 1]  [1 1]
        [ 0 -1], [0 1], [ 1 -1], [1 1], [-1  0], [ 0 -1], [0 1], [1 0]
        ]
    """
    if C is None:
        C = matrix(ZZ, n, n)
    
    for diff in itertools.product(*[range(-r, r+1) for i in range(n**2)]):
        diffmat = matrix(n, n, diff)
        if (C+diffmat).is_invertible():
            yield C + diffmat
            
def is_internal_cone(F, C):
    r"""
    Given fan F and full-dimensional cone C in F, decide whether C is internal
    in the sense that behind every facet of C there is another full-dimensional
    cone of F.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import is_internal_cone
        sage: C1, C2, C3 = Cone([(1,0), (1,1)]), Cone([(1,1), (1,2)]), Cone([(1,2), (0,1)])
        sage: F = Fan([C1, C2, C3])
        sage: is_internal_cone(F, C2)
        True
        sage: is_internal_cone(F, C1)
        False
        sage: is_internal_cone(F, C3)
        False
    """
    n = F.dim()
    Cbar = F.cone_containing(sum(C.rays()))  # convert C to a cone_of_fan Cbar in F
    # P = F.cone_lattice()
    other_maxcones = [Ci for Ci in F(n) if Ci != Cbar]
    return all(any(Fi.is_face_of(Ci) for Ci in other_maxcones) for Fi in Cbar.facets())
    
def point_beyond_facet(C, F, eps=None):
    r"""
    Given a full-dimensional cone C and a facet F of C, return a point just slightly
    outside of the cone F, close to the sum of rays of F.

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import point_beyond_facet
        sage: C = Cone([[1,0,0], [0,1,0], [0,0,1]])
        sage: F = Cone([[1,0,0], [0,1,0]])
        sage: v = point_beyond_facet(C, F); v
        (999/1000, 999/1000, -1/1000)
        sage: v in C
        False
        sage: v + vector([0,0,1]) in C
        True
    """
    if eps is None:
        eps = ZZ(1)/1000
    return vector(QQ, sum(F.rays())) - eps * vector(QQ, sum(C.rays()))
    
def cover_fundamental_domain(conelist, r=1):
    r"""
    Try to check whether the given list of full-dimensional cones covers everything, by
    translating with matrices in GL_n(ZZ) of entries bounded by r.
    
    TODO: this assumes that translates of conelist form maximal cones of a nice fan

    EXAMPLES::

        sage: from admcycles.logtaut.Agtrop import cover_fundamental_domain
        sage: C = Cone([(1, 1, 1), (1, 0, 0), (0, 0, 1)])
        sage: cover_fundamental_domain([C])
        True
        sage: C2 = Cone([(1, 1/7, 1), (1, 0, 0), (0, 0, 1)])
        sage: cover_fundamental_domain([C2])
        False
    """
    if not conelist:
        return False
    n = conelist[0].dim()
    if n == 1:
        return True
    g = g_from_n(n)
    for C in conelist:
        for F in C.facets():
            p = point_beyond_facet(C, F)
            good = False
            for G in GL_n_ZZ_enumerate(g, r):
                for C2 in conelist:
                    if act(G, p) in C2:
                        # C2 candidate for cone beyond facet F of C1
                        if C.intersection(act(G.inverse(), C2)).is_equivalent(F):
                            good = True
                            break
                if good:
                    break
            if not good:
                # print(C, F, G)
                return False
    return True