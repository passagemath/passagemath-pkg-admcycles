from __future__ import absolute_import
from __future__ import print_function
 
from sage.rings.rational_field import QQ  
from sage.rings.integer_ring import ZZ
from sage.matrix.constructor import matrix,vector

from sage.matrix.special import block_matrix

import admcycles.admcycles
from admcycles import list_strata

def identify_class(tautring, d, pairfunction = None, pullfunction = None, FZpull = True):
    r"""
    Identify a tautological class in degree d by specifying its intersection pairing
    with classes in complementary degree and/or its pullback under
    boundary gluing morphisms.
    
    INPUT::
     
        - FZpull (bool, default = True) : whether to use FZ relations to
          limit number of generators that pairing is computed with
    
    EXAMPLES::
    
        sage: from admcycles.identify_classes import identify_class
        sage: from admcycles import TautologicalRing
        sage: R = TautologicalRing(2, 1)
        sage: cl = 3*R.psi(1) -2*R.kappa(1)
        sage: def pairf(a):
        ....:     return (a*cl).evaluate()
        sage: cl2 = identify_class(R, 1, pairfunction = pairf)
        sage: cl == cl2
        True
    
    """
    gens = tautring.basis(d)
    ngens = len(gens)
    M = matrix(QQ, 0, ngens)
    v = []
    rank_sufficient = (ngens == 0)
    if pairfunction is not None and not rank_sufficient:
        d_dual = tautring.socle_degree() - d
        if FZpull:
            gens_dual = tautring.basis(d_dual)
        else:
            gens_dual = tautring.generators(d_dual)
        inters = [[(a*X).evaluate() for a in gens] for X in gens_dual]
        M = block_matrix([[M], [matrix(QQ, inters)]],subdivide = False)
        v += [pairfunction(a) for a in gens_dual]
        rank_sufficient = (M.rank() == ngens)
    
    if pullfunction is not None and not rank_sufficient:
        moduli = tautring._moduli
        graphs = [gam for gam in list_strata(tautring._g, tautring._n, 1) if not gam.vanishes(moduli)]
        if len(graphs) > 0 and graphs[0].num_verts() == 1:
            irrgraph = graphs.pop(0)
        graphs.append(irrgraph)
        for gam in graphs:
            pulls = [gam.boundary_pullback(a).totensorTautbasis(d, vecout=True) for a in gens]
            M = block_matrix([[M], [matrix(QQ, pulls).transpose()]], subdivide = False)
            v += [pullfunction(a).totensorTautbasis(d, vecout=True) for a in gens_dual]
            rank_sufficient = (M.rank() == ngens)
            if rank_sufficient:
                break
    if not rank_sufficient:
        raise ValueError('Intersection numbers and/or pullbacks are not enough to determine this class')
    # print(M)
    # print(v)
    w = M.solve_right(vector(QQ, v))
    return tautring.from_basis_vector(w, d)
            







