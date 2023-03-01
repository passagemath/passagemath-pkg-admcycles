from sage.misc.misc_c import prod
from .admcycles import kppoly, kappacl

def kppoly_pullback(gamma, ds, dicv, dicl):
    r"""
    Given the decstratum ds and a morphism xi from gamma to
    its underlying stable graph, specified by dicv, dicl,
    calculate the pullback of the KappaPsiPolynomial on ds
    under the map xi, and return it as a KappaPsiPolynomial
    on gamma.

    EXAMPLES::

        sage: from admcycles.admcycles import decstratum, kppoly
        sage: from admcycles.stable_graph import StableGraph
        sage: from admcycles.pullback import kppoly_pullback

    A simple kappa example::

        sage: A = StableGraph([2], [[]], [])
        sage: p = kppoly([([[1, 0]], {})], [1])
        sage: ds = decstratum(A, poly=p)
        sage: gam = StableGraph([1, 1], [[1], [2]], [(1, 2)])
        sage: dicv = {0: 0, 1: 0}
        sage: dicl = {}
        sage: kppoly_pullback(gam, ds, dicv, dicl)
        (kappa_1)_0 + (kappa_1)_1

    A simple psi-leg example (can not really do it because of
    repeated markings).

    A simple psi-edge example::

        sage: st1 = StableGraph([1, 1, 1], [[1, 3, 7], [2, 4, 5], [6, 8]], [(1, 2), (3, 4), (5, 6), (7, 8)])
        sage: st2 = StableGraph([2, 1], [[1, 3, 6], [2, 4, 5]], [(1, 2), (3, 4), (5, 6)])
        sage: dicv = {0: 0, 1: 1, 2: 0}
        sage: dicl = {1:1, 2:2, 3:3, 4:4, 5:5, 6:6}

    A more complicated example::


        sage: A = StableGraph([4,5], [[1,2], [3]], [(2,3)])
        sage: p = kppoly([([[1, 1],[]], {1: 2, 2: 1, 3: 3})], [17])
        sage: ds = decstratum(A, poly=p)
        sage: gam = StableGraph([1, 2, 5], [[1, 2, 4], [3, 5, 6], [7]], [(2, 3), (4, 5), (6, 7)])
        sage: dicv = {0:0, 1:0, 2:1}
        sage: dicl = {1:1, 2:6, 3:7}
        sage: kppoly_pullback(gam, ds, dicv, dicl)
        17*(kappa_1*kappa_2)_0*psi_1^2*psi_6*psi_7^3 + 17*(kappa_1)_0*(kappa_2)_1*psi_1^2*psi_6*psi_7^3 + 17*(kappa_2)_0*(kappa_1)_1*psi_1^2*psi_6*psi_7^3 + 17*(kappa_1*kappa_2)_1*psi_1^2*psi_6*psi_7^3
    """
    A = ds.gamma
    pol = ds.poly
    numvert = gamma.num_verts()

    # partition vertices of gamma according to where they go in A
    vpreim = [[] for v in range(A.num_verts())]
    for w in dicv:
        vpreim[dicv[w]].append(w)

    resultpoly = kppoly([], [])
    # now the stage is set to go through the polynomial of ds term by term, pull them back according to dicv, dicl
    for (kappa, psi, coeff) in pol:
        # psi-classes are transferred by dicl, but kappa-classes might be split up if dicv has multiple preimages of same vertex
        # multiply everything together in a kppoly on gamma
        psipolydict = {dicl[l]: psi[l] for l in psi}
        psipoly = kppoly([([[] for i in range(numvert)], psipolydict)], [1])

        kappapoly = prod([prod([sum([kappacl(w, k + 1, numvert) for w in vpreim[v]])**kappa[v][k]
                         for k in range(len(kappa[v]))]) for v in range(A.num_verts())])

        resultpoly += coeff * psipoly * kappapoly

    return resultpoly

