from __future__ import absolute_import
from __future__ import print_function

import itertools

from sage.structure.sage_object import SageObject  
from sage.misc.cachefunc import cached_method  
from sage.rings.rational_field import QQ  
from sage.rings.integer_ring import ZZ
from sage.matrix.constructor import matrix,vector
from sage.misc.cachefunc import cached_function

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
        sage: R = TautologicalRing(2,1)
        sage: cl = 3*R.psi(1) -2*R.kappa(1)
        sage: def pairf(a):
        ....:     return (a*cl).evaluate()
        sage: cl2 = identify_class(R, 1, pairfunction = pairf)
        sage: cl == cl2
        True
    
    """
    gens = tautring.basis(d)
    ngens = len(gens)
    M = matrix(QQ,0,ngens)
    v = []
    rank_sufficient = (ngens == 0)
    if pairfunction is not None and not rank_sufficient:
        d_dual = tautring.socle_degree() - d
        if FZpull:
            gens_dual = tautring.basis(d_dual)
        else:
            gens_dual = tautring.generators(d_dual)
        inters = [[(a*X).evaluate() for a in gens] for X in gens_dual]
        M = block_matrix([[M],[matrix(QQ,inters)]],subdivide = False)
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
            M = block_matrix([[M],[matrix(QQ,pulls).transpose()]],subdivide = False)
            v += [pullfunction(a).totensorTautbasis(d, vecout=True) for a in gens_dual]
            rank_sufficient = (M.rank() == ngens)
            if rank_sufficient:
                break
    if not rank_sufficient:
        raise ValueError('Intersection numbers and/or pullbacks are not enough to determine this class')
    print(M)
    print(v)
    w = M.solve_right(vector(QQ,v))
    return tautring.from_basis_vector(w, d)
            

# The list_evaluate is the list of intersection numbers of the class to be computed with classes in dual degree.
def solve_perfect_pairing(g,n,k, list_evaluate):
    k_dual = 3*g -3 +n - k
    ind = admcycles.admcycles.generating_indices(g,n,k)
    gen = admcycles.admcycles.tautgens(g,n,k)
    gen_dual = admcycles.admcycles.tautgens(g,n,k_dual)
    intersection_pairing_matrix = []
    for i in ind:
        intersection_vector = [(gen[i]*X).evaluate() for X in gen_dual]
        intersection_pairing_matrix.append(intersection_vector)
    Sol = list(matrix(intersection_pairing_matrix).solve_left(matrix(list_evaluate)))[0]
    output = sum(Sol[i]*gen[ind[i]] for i in range(0,len(ind)))
    return output


#k is the codim
#bdiv_indices are just the index of stable graphs counting from 1
def solve_clutch_pullback(g,n,k,bdiv_indices, pullback_classes):
    if 2*k > 2*g -2 + n:
        print(" It may not work because the codim is too large")
    ListV = [T.totensorTautbasis(k,vecout=True) for T in pullback_classes]
    ListM = Pullback_Matrices(g,n,k)
    ListM_1 = [ListM[i-1] for i in bdiv_indices]
    Sol = SolveMultLin(ListM_1,ListV)
    ind = admcycles.admcycles.generating_indices(g,n,k)
    gen = admcycles.admcycles.tautgens(g,n,k)
    output = sum(Sol[i]*gen[ind[i]] for i in range(0,len(ind)))
    return output
    

# To generate a list of matrices of the clutching pullback maps.
@cached_function
def Pullback_Matrices(g,n,k):
   
    print("Computing the pullback matrix for genus="+ str(g)+ " and number of markings= "+str(n)+" and codim=" + str(k))
    L1 = admcycles.admcycles.tautgens(g,n,k)
    Listgen1 = admcycles.admcycles.generating_indices(g,n,k)
    L2 = admcycles.admcycles.tautgens(g,n,1)
    if g==0 or n<3:
        t=[i for i in range(n+1,len(L2))]
    else:
        t=[i for i in range(n+1,len(L2)-1)]

        
    M_list=[]
    for b in t:
        M0=[]
        Q = None
        if b == len(L2)-1:
            Q = standard_dual_graph(L2[b].terms[0].gamma,n)
        else:
            Q = L2[b].terms[0].gamma
        
        for i in Listgen1:
            T = Q.boundary_pullback(L1[i])            
            M0 = M0+[T.totensorTautbasis(k,vecout=True)]
        M = matrix(M0)
        M_list = M_list+[M]
    return M_list

def SolveMultLin(ListM,ListV):
    dim = ListM[0].nrows()
    assert(all(Q.nrows() for Q in ListM))
    NewM = []
    NewV = []
    for Q in ListM:
        NewM += list(Q.transpose())
    NewM = matrix(NewM).transpose()
    for W in ListV:
        NewV += list(W)
    NewV = matrix([NewV])
    result = NewM.solve_left(NewV)
    L = list(result)
    Sol = vector(L[0])
    return Sol   





