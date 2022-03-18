try:
    from collections.abc import Iterable
except ImportError:
    from collections import Iterable

from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.cachefunc import cached_function
from sage.misc.misc_c import prod
from sage.combinat.integer_vectors_mod_permgroup import IntegerVectorsModPermutationGroup
from sage.groups.perm_gps.permgroup_named import SymmetricGroup
from sage.groups.perm_gps.permgroup import PermutationGroup
from sage.rings.power_series_ring import PowerSeriesRing
from sage.matrix.constructor import matrix
from sage.rings.rational_field import QQ
from sage.rings.integer_ring import ZZ
from sage.misc.functional import transpose


from admcycles.stable_graph import StableGraph
from admcycles.admcycles import prodtautclass
from admcycles import list_strata, TautologicalRing, psiclass, fundclass

import itertools

class CohFT:
    def __init__(self, V, eta, Omega, basis = None, unit=None, onindices=True):
        #Check if basis is a basis of V
        if V.rank() != eta.ncols() or V.rank() != eta.nrows():
            raise ValueError('eta must be a square matrix with number of rows equal to the dimension of V')
        if eta.det() == 0:
            raise ValueError('eta must be a non-degenerate pairing')
        self.V = V
        if basis == None:
            if isinstance(V,CombinatorialFreeModule):
                self.basis = V.basis()
                self._indices = tuple(V.basis().keys())
            else:
                raise NotImplementedError
        else:
            self.basis = basis
            self._indices = list(range(len(basis)))
        self.eta = eta
        self._eta_inverse = eta**(-1)
        if not onindices:
            Omega_vecs = Omega
            def Omega(g,a):
                return Omega_vecs(g, [V.basis()[a] for ai in a])
        Omega_temp = Omega
        @cached_function
        def Omega(g,a):
            R = TautologicalRing(g,len(a))
            return R(Omega_temp(g,a))
        self.Omega = Omega
        self.unit = unit

    def _repr_(self):
        return 'Cohomological Field Theory of rank {}'.format(self.V)

    def indices(self):
        return self._indices
    
    def _to_basis(self, w):
        if isinstance(self.V, CombinatorialFreeModule):
            return w.to_vector()
        if self.V in VectorSpaces:
            return w
    
    def __call__(self, g, v, onindices = None):
        r"""
        EXAMPLES::
        
            sage: from admcycles import CohFT
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            ....: 
            sage: Omega(2,[1,1,1])
            Graph :      [2] [[1, 2, 3]] []
            Polynomial : 1
            sage: C = CohFT(V,eta,Omega)
            sage: v = 2*V.basis()[1]; C(2,[v])
            Graph :      [2] [[1]] []
            Polynomial : 2
            sage: C(2,[v,v])
            Graph :      [2] [[1, 2]] []
            Polynomial : 4
            sage: C(2,[v,v,v])
            Graph :      [2] [[1, 2, 3]] []
            Polynomial : 8

        """       
        n = len(v)
        if onindices == None:
            onindices = not all([i in self.V for i in v])
        if onindices:
            return self.Omega(g,tuple(v))
        list_decomps = []
        for w in v:
            w = self._to_basis(w)
            list_decomps += [[[i,w[i]] for i in range(self.V.rank()) if w[i] != 0]]
        
        result = 0
        for i in itertools.product(*list_decomps):
            result += self.Omega(g,tuple([i[j][0] for j in range(n)]))*prod([i[j][1] for j in range(n)])
        return result
    
    def check_Sn_invariance(self, g, n):
        r"""
        EXAMPLES::
        
            sage: from admcycles import CohFT, psiclass
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_Sn_invariance(2,3)
            True
            sage: V = CombinatorialFreeModule(QQ,[1,2])
            sage: eta = matrix([[1,0],[0,1]])
            sage: def Omega(g,a):
            ....:     return list(a) == sorted(a)
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_Sn_invariance(2,3)
            False
            sage: V = CombinatorialFreeModule(QQ,[1,2])
            sage: eta = matrix([[1,0],[0,1]])
            sage: def Omega(g,a):
            ....:     return sum(psiclass(i+1,g,len(a)) for i in range(len(a)) if a[i]==2)
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_Sn_invariance(2,3)
            True
            sage: V = CombinatorialFreeModule(QQ,[-2,-1,0,1,2])
            sage: eta = matrix([[0,0,0,0,1],[0,0,0,1,0],[0,0,1,0,0],[0,1,0,0,0],[1,0,0,0,0]])
            sage: from admcycles import DR_cycle
            sage: def Omega(g,a):
            ....:     n = len(a)
            ....:     R = PolynomialRing(QQ,n,'x')
            ....:     x = R.gens()
            ....:     D = DR_cycle(g,x)
            ....:     return D.subs({xi : ai for xi, ai in zip(x,a)})
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_Sn_invariance(1,3)
            True
        """
        if n <= 1:
            return True
        d = self.V.rank()
        vectors = itertools.product(*[self._indices for i in range(n)])
        switchdict = {1:2, 2:1}
        switchdict.update({i:i for i in range(3,n+1)})
        shiftdict = {i : i%n + 1 for i in range(1,n+1)}
        for v in vectors:
            v_switch12 = [v[1],v[0]] + list(v[2:])
            v_shift = [v[(i+1)%n] for i in range(n)]
            if self.Omega(g,tuple(v)) != self.Omega(g,tuple(v_switch12)).rename_legs(switchdict,inplace=False) or self.Omega(g,tuple(v)) != self.Omega(g,tuple(v_shift)).rename_legs(shiftdict,inplace=False):
                return False
        return True
    
    def check_pullback_non_separating(self, g, n):
        r"""
        EXAMPLES::
        
            sage: from admcycles import CohFT
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_pullback_non_separating(2,3)
            True
            sage: from admcycles import CohFT
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import Hyperell
            sage: def Omega(g,a):
            ....:     return Hyperell(g,len(a))
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_pullback_non_separating(2,1)
            False
        """
        GammaLoop = StableGraph([g-1],[list(range(1,n+3))],[(n+1,n+2)])
        vectors = IntegerVectorsModPermutationGroup(SymmetricGroup(n), max_part = self.V.rank()-1)
        for v in vectors:
            # Have to check phi_irred* Omega(g,v) = sum_{i,j} eta^{ij} Omega(g-1,v,i,j)
            v = [self._indices[i] for i in v]
            LHS = GammaLoop.boundary_pullback(self.Omega(g,tuple(v))) # Compute it on Mbar_Gamma
            LHS = LHS.factor_reconstruct(0,[]) # And push it forward along the isomorphism Mbar_Gamma -> Mbar_{g-1,n+2}
            RHS = sum([self._eta_inverse[i][j] * self.Omega(g-1,tuple(v + [self._indices[i],self._indices[j]])) for i in range(self.V.rank()) for j in range(self.V.rank())])
            if LHS != RHS:
                return False
        return True
    
    def check_pullback_separating(self, g, n):
        r"""
        EXAMPLES::
        
            sage: from admcycles import CohFT
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return g*fundclass(g,len(a))
            ....: 
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_pullback_separating(2,3)
            False
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import Hyperell
            sage: def Omega(g,a):
            ....:     return Hyperell(g,len(a))
            ....:
            sage: C = CohFT(V,eta,Omega)
            sage: C.check_pullback_separating(2,1)
            True
        """
        graphs = list_strata(g,n,1)
        for Gamma in graphs[1:]:          
            g0,g1 = Gamma.genera()
            n0,n1 = len(Gamma.list_markings(0)), len(Gamma.list_markings(1))
            perm_group = PermutationGroup(SymmetricGroup(list(range(n0))).gens()+SymmetricGroup(list(range(n0,n))).gens(), domain=list(range(n)))
            vectors = IntegerVectorsModPermutationGroup(perm_group, max_part = self.V.rank()-1)
            if n == 0:
                list_vectors = [[]]
            else:
                list_vectors = list(vectors)           
            for v in list_vectors:
                # Have to check phi_sep* Omega(g,v) = sum_{i,j} eta^{ij} Omega(g1,v,i) tensor 
                v = [self._indices[i] for i in v]
                LHS = Gamma.boundary_pullback(self.Omega(g,tuple(v)))
                vA0 = v[0:n0]
                vA1 = v[n0:]
                RHS = sum([self._eta_inverse[i][j] * prodtautclass(Gamma,protaut = [self.Omega(g0,tuple(vA0+[i])),self.Omega(g1,tuple(vA1+[j]))]) for i in range(self.V.rank()) for j in range(self.V.rank())])
                for r in range(3*g-3+n):
                    if not (LHS.totensorTautbasis(r) == RHS.totensorTautbasis(r)):
                        return False
        return True
            
    
    def analyze(self, g,n):
        print("Respects Sn action ", self.check_Sn_invariance(g,n))
        print("Respects pullback along separating edges: ", self.check_pullback_separating(g,n))
        print("Respects pullback along non-separating edges: ", self.check_pullback_non_separating(g,n))
        print("Has a flat unit: ", "Not implemented")
        
    
    def frobenius_algebra(self):
        raise NotImplementedError
    
    def _comb(self, gamma, a, non_zero_indices_edge_cont):
        """
        Return a vector of dicts: H(Gamma) \to Z. Each dict d represents a possibility of assigning an index of
        self.basis to half edges such that:
          * on the markings it is given by the vector a
          * on an edge (h,h') we have that [d[h],d[h']] is contained in non_zero_indices_edge_cont
          * for every vertex v we have that Omega_{g(v), n(v)} applied to the in corresponding to d is non-zero

        EXAMPLES::

            sage: from admcycles import CohFT, StableGraph
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            sage: C = CohFT(V, eta, Omega)
            sage: gamma = StableGraph([1],[[1,2]],[])
            sage: a = [0,0]
            sage: non_zero_conts = [[0,0]]
            sage: print(C._comb(gamma, a, non_zero_conts))
            [{1: 0, 2: 0}]

            sage: gamma = StableGraph([2,2],[[1,2],[3]],[(2,3)])
            sage: a = [0]
            sage: print(C._comb(gamma, a, non_zero_conts))
            [{1: 0, 3: 0, 2: 0}]
            sage: print(C._comb(gamma, a, []))
            []
            
            sage: V = CombinatorialFreeModule(QQ,[-2,-1,0,1,2])
            sage: eta = matrix([[0,0,0,0,1],[0,0,0,1,0],[0,0,1,0,0],[0,1,0,0,0],[1,0,0,0,0]])
            sage: from admcycles import DR_cycle
            sage: def Omega(g,a):
            ....:     return (sum(a) == 0)*fundclass(g,len(a))
            sage: C = CohFT(V,eta,Omega)
            sage: gamma = StableGraph([0,1,2],[[1,2,4,9],[3,5,6],[7,8]],[(4,5),(6,7),(8,9)])
            sage: non_zero_conts = [[0,4],[1,3],[2,2],[3,1],[4,0]]
            sage: a = [3,3,0]
            sage: print(C._comb(gamma,a,non_zero_conts))
            [{1: 3, 2: 3, 3: 0, 6: 2, 7: 2, 8: 2, 9: 2, 5: 4, 4: 0}, {1: 3, 2: 3, 3: 0, 6: 3, 7: 1, 8: 3, 9: 1, 5: 3, 4: 1}, {1: 3, 2: 3, 3: 0, 6: 4, 7: 0, 8: 4, 9: 0, 5: 2, 4: 2}]
        """
        n = len(a)
        d = self.V.rank()
        tree = gamma.spanning_tree()
        non_sep_edges = list(tree[1])
        betti_gamma = len(non_sep_edges)
        dict_start = {i+1 : a[i] for i in range(n)}

        non_zero_indices_edge_cont_adj_list = [[j for j in range(d) if [i,j] in non_zero_indices_edge_cont] for i in range(d)]
        #print(non_zero_indices_edge_cont_adj_list)
        result = []
        # Loop over all possible non_zero_indices_edge_cont choices for the edges not in the spanning tree
        choices_non_sep_edges = itertools.product(*[non_zero_indices_edge_cont for i in range(betti_gamma)])
        for choice_non_sep_edges in choices_non_sep_edges:
            dict_after_non_sep = dict_start.copy()
            for non_sep_edge_index in range(betti_gamma):
                for he_of_edge in range(2): #whether we select the first or the second half edge
                    dict_after_non_sep[gamma.edges()[non_sep_edges[non_sep_edge_index]][he_of_edge]] = choice_non_sep_edges[non_sep_edge_index][he_of_edge]
            list_possible_dicts = [dict_after_non_sep]
            list_new_possible_dicts = []
            #print(list_possible_dicts)
            for vertex in tree[2][:0:-1]:
                first_he = gamma.edges()[tree[0][vertex][2]][0]
                second_he = gamma.edges()[tree[0][vertex][2]][1]
                if gamma.vertex(first_he) != vertex:
                    first_he, second_he = second_he, first_he
                for possible_dict_up_to_vertex in list_possible_dicts:
                    #print("Trying ", po)
                    for index_first_he in range(d):
                        insertions_at_vertex = [possible_dict_up_to_vertex[he] for he in gamma.legs(vertex) if he != first_he] + [index_first_he]
                        insertions_at_vertex_on_basis = tuple([self._indices[i] for i in insertions_at_vertex])
                        if self.Omega(gamma.genera(vertex), insertions_at_vertex_on_basis).is_empty():
                            continue
                        for index_second_he in non_zero_indices_edge_cont_adj_list[index_first_he]:
                            new_dict = possible_dict_up_to_vertex.copy()
                            new_dict[first_he] = index_first_he
                            new_dict[second_he] = index_second_he
                            list_new_possible_dicts.append(new_dict)
                list_possible_dicts = list_new_possible_dicts.copy()
                list_new_possible_dicts = []
                #print(vertex,list_possible_dicts)
            result.extend(list_possible_dicts)
        return result

    def Raction(self, R):
        r"""
        Return the R-action on this CohFT by R.

        Implemented by following Equation (2) from https://arxiv.org/pdf/1712.02528.pdf

        INPUT:

        R : matrix of power series/
            The entries of R should be elements of a power series ring in one variable
            R should satify the symplectic condition.
            
        EXAMPLES::
            sage: from admcycles import CohFT, StableGraph
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            sage: C = CohFT(V, eta, Omega)
            sage: PR.<z> = PowerSeriesRing(QQ)
            sage: R = [[1]]
            sage: RC = C.Raction(R)
            sage: RC(2,[1])
            Graph :      [2] [[1]] []
            Polynomial : 1
        """

        def ROmega(g,a):
            n = len(a)
            d = len(self._indices)
            a_indices = [self._indices.index(ai) for ai in a]
            Rmat = matrix(R)
            z = Rmat[0][0].parent().gens()[0]
            TR = TautologicalRing(g,n)
            result = TR(0)

            # Computing the universal formula for the edge insertions
            EdgeContPowerRing = PowerSeriesRing(QQ,'u,v',default_prec = 3*g-3+n+2)
            u, v = EdgeContPowerRing.gens()
            numerator_edge_cont = matrix(EdgeContPowerRing, self._eta_inverse - Rmat.subs({z : u}) * self._eta_inverse * transpose(Rmat.subs({z : v})))
            edge_cont = [[0 for j in range(d)] for i in range(d)]
            for i in range(d):
                for j in range(d):
                    edge_cont[i][j] = numerator_edge_cont[i][j]/(u+v)
            non_zero_indices_edge_cont = [[i,j] for j in range(d) for i in range(d) if edge_cont[i][j] != 0]

            for gamma in (gam for e in range(3*g-3+n+1) for gam in list_strata(g,n,e)):
                half_edges = sum(gamma.legs(),[])
                m = len(half_edges)
                if m == 1:
                    PsiPowerRing = PowerSeriesRing(QQ,'p', default_prec = 3*g-3+n+1)
                else:
                    PsiPowerRing = PowerSeriesRing(QQ,'p', num_gens = m, default_prec = 3*g-3+n+1)
                psis = PsiPowerRing.gens()
                he_to_psis = {a : b for a,b in zip(half_edges,psis)}
                psis_to_he = {b : a for a,b in zip(half_edges,psis)}

                # Computing R(psi_i)(a_i) as an element of V[[psi_i]]
                Rpsi_applied_to_ai = []
                non_zero_indices_legs = []
                for psi_index in range(n):
                    # We select the correct column of R
                    Rpsi_applied_to_ai.append([Rmat[i][a_indices[psi_index]].subs({z:he_to_psis[psi_index+1]}) for i in range(d)])
                    non_zero_indices_legs.append([i for i in range(d) if not Rpsi_applied_to_ai[psi_index][i].is_zero()])

                for leg_indices in itertools.product(*non_zero_indices_legs):
                    # leg indices is now a list of n indices from 0, ..., d-1 indicating which inputs can arrive at the markings
                    # print(self._comb(gamma, leg_indices, non_zero_indices_edge_cont))
                    for dict_half_edges_to_indices in self._comb(gamma, leg_indices, non_zero_indices_edge_cont):
                        # Compute the contribution of this dictionary
                        Omega_on_vertex = [0 for i in range(gamma.num_verts())]
                        for vertex in range(gamma.num_verts()):
                            Omega_on_vertex[vertex] = self(gamma.genera(vertex),tuple([dict_half_edges_to_indices[h] for h in gamma.legs(vertex)]))
                        Omega_prodtaut = prodtautclass(gamma, protaut=Omega_on_vertex)
                        # min_degs = [min([0]+a.degree_list()) for a in Omega_on_vertex]
                        pre_psi_dict = {l : (v, psiclass(i+1, gamma.genera(v), gamma.num_legs(v))) for v in range(gamma.num_verts()) for i, l in enumerate(gamma.legs(v))}
                        psi_dict = {}
                        for l in pre_psi_dict:
                            vertex, psi = pre_psi_dict[l]
                            protaut = [fundclass(gamma.genera(w), gamma.num_legs(w)) for w in range(gamma.num_verts())]
                            protaut[vertex] = psi
                            psi_dict.update({l : prodtautclass(gamma, protaut=protaut)})
                        #print("Gonna substitute the ", n, " variables ",     [0]*0 + [psi_dict[0+1]] + [0]*(m-0-1))
                        R_conts_markings = [powerseries_ring_subs(Rpsi_applied_to_ai[i][leg_indices[i]], [0]*i + [psi_dict[i+1]] + [0]*(m-i-1)) for i in range(n)]
                        R_conts_edges = [powerseries_ring_subs(edge_cont[dict_half_edges_to_indices[he0]][dict_half_edges_to_indices[he1]], [psi_dict[he0], psi_dict[he1]]) for [he0,he1] in gamma.edges()]
                        #R_conts_markings = [Rpsi_applied_to_ai[i][leg_indices[i]].subs({he_to_psis[i+1] : psi_dict[i+1]}) for i in range(n)]
                        #R_conts_edges = [edge_cont[dict_half_edges_to_indices[he0]][dict_half_edges_to_indices[he1]].subs({u:psi_dict[he0], v: psi_dict[he1]}) for [he0,he1] in gamma.edges()]
                                                                                      
                        result += (Omega_prodtaut * prod(R_conts_markings) * prod(R_conts_edges)).pushforward() / ZZ(gamma.automorphism_number())
            return result
        return CohFT(self.V, self.eta, ROmega, self.basis, self.unit)


    def translation(self, T):
        raise NotImplementedError

        
def powerseries_ring_subs(f, sub_vars):
    n = len(sub_vars)
    result = 0*sub_vars[0]
    #print("substituting in ", f)
    g = f
    f = f.dict()
    for monomial in f:
        #print(n, monomial, f[monomial], [sub_vars[i]**(monomial if n == 1 else monomial[i]) for i in range(n)])
        result += prod([sub_vars[i]**(monomial if n == 1 else monomial[i]) for i in range(n)])*f[monomial]
    return result
