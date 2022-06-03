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
from sage.arith.misc import multinomial
from sage.combinat.integer_vector import IntegerVectors
from sage.functions.other import factorial
from sage.modules.free_module_element import vector


from admcycles.stable_graph import StableGraph
from admcycles.admcycles import prodtautclass, psicl, onekppoly
from admcycles import list_strata, TautologicalRing, psiclass, fundclass, lambdaclass
from admcycles.algebras.combinatorial_frobenius_algebra import CombinatorialFrobeniusAlgebra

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
                self._basis = V.basis()
                self._indices = tuple(V.basis().keys())
            else:
                raise NotImplementedError
        else:
            self._basis = basis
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

    def basis(self):
        return self._basis

    def eta_inverse(self):
        return self._eta_inverse

    def eta_eval(self, a, b, onindices = True):
        if onindices == True:
            return self.eta[self._indices.index(a)][self._indices.index(b)]
        a = self._to_basis(a)
        b = self._to_basis(b)
        return a * self.eta * b

    def _to_basis(self, w):
        if isinstance(self.V, CombinatorialFreeModule):
            return w.to_vector()
        if self.V in VectorSpaces:
            return w

    def __call__(self, g, v, onindices = None):
        r"""
        EXAMPLES::
        
            sage: from admcycles.cohomological_field_theory import CohFT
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
        
    
    def topological_field_theory(self, method = 'naive'):
        r"""
        Returns the underlying topological field theory, i.e. the
        codimension 0 part of the CohFT.
        
        INPUT::
        
        method : string (default: 'naive')
          - 'naive'
            computes full CohFT and extracts dimension 0 part
          - 'frobenius_algebra'
            computes the underlying Frobenius algebra using
            genus 0 data and converts it back to a topological field theory
        
        EXAMPLES::

            sage: from admcycles.cohomological_field_theory import HodgeCohFT
            sage: E = HodgeCohFT(-2)
            sage: omega = E.topological_field_theory()
            sage: omega(1,[1,1])
            Graph :      [1] [[1, 2]] []
            Polynomial : 1
            sage: omega(2,[1])
            Graph :      [2] [[1]] []
            Polynomial : 1
            sage: omega(3,[])
            Graph :      [3] [[]] []
            Polynomial : 1
        """
        if method == 'naive':
            def omega(g, a):
                return self(g, a).fund_evaluate()
            return CohFT(self.V, self.eta, omega, self.basis(), self.unit)
        elif method == 'frobenius_algebra':
            F = self.frobenius_algebra()
            return F.topological_field_theory()
        else:
            raise ValueError('unknown method for computing topological field theory')
    
    def frobenius_algebra(self):
        r"""
        Return the underlying Frobenius algebra of (the topological part of)
        the CohFT.
        
        EXAMPLES::
        
            
        """
        return FrobeniusAlgebraFromCohFT(self)
    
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
        
        ## For debugging purposes: just return all possible dictionaries
        # he = gamma.halfedges()
        # choices_edges = itertools.product(*[range(d) for h in he])
        # result = []
        # for c_e in choices_edges:
        #     dict_final = dict_start.copy()
        #     dict_final.update({h:c_e[i] for i,h in enumerate(he)})
        #     result.append(dict_final)
        # return result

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
        """
        %prun -s cumulative hodge(2,[1])
           Ordered by: cumulative time

   ncalls  tottime  percall  cumtime  percall filename:lineno(function)
        1    0.000    0.000 1082.914 1082.914 {built-in method builtins.exec}
        1    0.000    0.000 1082.914 1082.914 <string>:1(<module>)
     36/1    0.000    0.000 1082.914 1082.914 cohomological_field_theory.py:68(__call__)
      4/1    0.000    0.000 1082.913 1082.913 cohomological_field_theory.py:49(Omega)
        1    0.284    0.284 1082.912 1082.912 cohomological_field_theory.py:384(ROmega)
     1931    0.005    0.000 1076.446    0.557 admcycles.py:1673(__mul__)
     1117    4.552    0.004 1065.343    0.954 admcycles.py:1767(consolidate)
   449936 1060.539    0.002 1060.539    0.002 {method 'index' of 'list' objects}
       16    0.002    0.000  521.666   32.604 admcycles.py:3219(pushforward)
     1362    0.026    0.000   35.626    0.026 {sage.misc.misc_c.prod}
  1284002    3.570    0.000    4.316    0.000 admcycles.py:2717(kappaadd)
       36    0.001    0.000    4.160    0.116 tautological_ring.py:1821(_element_constructor_)
     1796    0.007    0.000    3.041    0.002 admcycles.py:1561(copy)
     1796    2.060    0.001    3.033    0.002 admcycles.py:1571(<listcomp>)
      148    0.001    0.000    2.587    0.017 tautological_ring.py:72(__init__)
       72    1.140    0.016    2.583    0.036 admcycles.py:2094(dimension_filter)
   448994    1.417    0.000    1.898    0.000 admcycles.py:1675(<dictcomp>)
       36    0.000    0.000    1.576    0.044 admcycles.py:1918(__init__)
     1048    1.200    0.001    1.200    0.001 admcycles.py:1675(<listcomp>)
8173449/8171386    0.924    0.000    0.925    0.000 {built-in method builtins.len}
206879/206876    0.136    0.000    0.564    0.000 moduli.py:24(get_moduli)
  4656038    0.482    0.000    0.482    0.000 {method 'get' of 'dict' objects}
   427371    0.140    0.000    0.434    0.000 {built-in method builtins.isinstance}
       51    0.313    0.006    0.366    0.007 admcycles.py:1663(expand_vertices)
   206843    0.308    0.000    0.308    0.000 moduli.py:42(socle_degree)
   206891    0.054    0.000    0.293    0.000 abc.py:117(__instancecheck__)
   206891    0.095    0.000    0.239    0.000 {built-in method _abc._abc_instancecheck}
  1284002    0.205    0.000    0.205    0.000 admcycles.py:2726(<listcomp>)
   206891    0.054    0.000    0.145    0.000 abc.py:121(__subclasscheck__)
   379313    0.137    0.000    0.137    0.000 {method 'copy' of 'dict' objects}
   206840    0.100    0.000    0.100    0.000 admcycles.py:2100(<listcomp>)
   206891    0.091    0.000    0.091    0.000 {built-in method _abc._abc_subclasscheck}
   206840    0.068    0.000    0.091    0.000 stable_graph.py:1055(num_legs)
413916/413875    0.083    0.000    0.088    0.000 {built-in method builtins.sum}
   200450    0.062    0.000    0.086    0.000 stable_graph.py:1028(num_verts)
   206891    0.056    0.000    0.056    0.000 stable_graph.py:1031(legs)
       55    0.003    0.000    0.051    0.001 cohomological_field_theory.py:464(powerseries_ring_subs)
   399430    0.051    0.000    0.051    0.000 {method 'pop' of 'list' objects}
   206910    0.047    0.000    0.047    0.000 stable_graph.py:1005(genera)
       17    0.000    0.000    0.046    0.003 cohomological_field_theory.py:403(<genexpr>)
     15/5    0.001    0.000    0.046    0.009 admcycles.py:83(list_strata)
       16    0.000    0.000    0.043    0.003 cohomological_field_theory.py:447(<listcomp>)
       
                49228454 function calls (48870226 primitive calls) in 75.903 seconds

   Ordered by: cumulative time

   ncalls  tottime  percall  cumtime  percall filename:lineno(function)
        1    0.000    0.000  114.934  114.934 {built-in method builtins.exec}
        1    0.000    0.000  114.934  114.934 <string>:1(<module>)
   2057/1    0.006    0.000  114.934  114.934 cohomological_field_theory.py:86(__call__)
      7/1    0.000    0.000  114.933  114.933 cohomological_field_theory.py:54(Omega)
        1    3.669    3.669  114.933  114.933 cohomological_field_theory.py:497(ROmega)
     1164    0.017    0.000   79.950    0.069 tautological_ring.py:345(_add_)
      590    0.169    0.000   79.265    0.134 tautological_ring.py:365(<dictcomp>)
   154941    0.780    0.000   79.104    0.001 admcycles.py:1964(copy)
   292945    1.106    0.000   78.830    0.000 admcycles.py:1561(copy)
   292945   38.081    0.000   77.283    0.000 admcycles.py:1571(<listcomp>)
      555    0.047    0.000   15.624    0.028 admcycles.py:3251(pushforward)
      555    0.032    0.000   13.812    0.025 admcycles.py:1970(internal_mult)
   179673    0.402    0.000   12.623    0.000 admcycles.py:1673(__mul__)
      556    0.036    0.000    7.272    0.013 cohomological_field_theory.py:516(<genexpr>)
     28/7    0.270    0.010    7.237    1.034 admcycles.py:83(list_strata)
     5235    3.033    0.001    6.101    0.001 admcycles.py:2126(dimension_filter)
     3934    0.232    0.000    5.824    0.001 cohomological_field_theory.py:663(powerseries_ring_subs)
   106301    2.219    0.000    5.546    0.000 admcycles.py:1767(consolidate)
      555    0.024    0.000    5.065    0.009 cohomological_field_theory.py:560(<listcomp>)
   456875    0.550    0.000    4.943    0.000 stable_graph.py:569(is_isomorphic)
   122085    0.375    0.000    3.858    0.000 {sage.misc.misc_c.prod}
   106280    0.241    0.000    2.825    0.000 admcycles.py:1802(<listcomp>)
  1369626    1.998    0.000    2.776    0.000 admcycles.py:2749(kappaadd)
   453074    0.335    0.000    2.583    0.000 admcycles.py:1797(hash_monomial)
   104986    0.077    0.000    2.376    0.000 stable_graph.py:356(_canonical_label)
     6677    0.203    0.000    2.297    0.000 generic_graph.py:23091(canonical_label)
  7687261    2.252    0.000    2.252    0.000 {method 'copy' of 'dict' objects}
   469377    1.829    0.000    2.238    0.000 admcycles.py:1694(_monomial_str)
    10197    0.111    0.000    2.022    0.000 stable_graph.py:1375(degenerations)
    44025    0.091    0.000    1.916    0.000 cohomological_field_theory.py:671(<listcomp>)
    78060    0.073    0.000    1.825    0.000 admcycles.py:1690(__pow__)
     1665    0.048    0.000    1.607    0.001 cohomological_field_theory.py:533(<listcomp>)
     1665    0.275    0.000    1.526    0.001 {method 'subs' of 'sage.structure.element.Element' objects}
    38917    0.145    0.000    1.489    0.000 subset.py:386(__iter__)
     2966    0.025    0.000    1.403    0.000 tautological_ring.py:72(__init__)
11859337/11672490    1.036    0.000    1.170    0.000 {built-in method builtins.len}
    35418    0.041    0.000    1.097    0.000 set.py:833(__init__)
    35418    0.695    0.000    1.056    0.000 set.py:465(__init__)
    26768    0.507    0.000    1.046    0.000 graph.py:909(__init__)
    52493    0.025    0.000    1.033    0.000 generic_graph.py:722(__ne__)
    52493    0.296    0.000    1.007    0.000 generic_graph.py:537(__eq__)
    42951    0.223    0.000    0.951    0.000 admcycles.py:1587(__add__)
   732633    0.878    0.000    0.878    0.000 moduli.py:42(socle_degree)
53553/26845    0.058    0.000    0.873    0.000 copy.py:66(copy)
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
            
            result_list = []

            for gamma in (gam for e in range(3*g-3+n+1) for gam in list_strata(g,n,e)):
                # print(gamma)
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

                        # creating the dictionary psi_dict sending legs/half-edges to their corresponding psi-classes
                        # pre_psi_dict = {l : (v, psiclass(i+1, gamma.genera(v), gamma.num_legs(v))) for v in range(gamma.num_verts()) for i, l in enumerate(gamma.legs(v))}
                        # psi_dict = {}
                        # for l in pre_psi_dict:
                        #     vertex, psi = pre_psi_dict[l]
                        #     protaut = [fundclass(gamma.genera(w), gamma.num_legs(w)) for w in range(gamma.num_verts())]
                        #     protaut[vertex] = psi
                        #     psi_dict.update({l : prodtautclass(gamma, protaut=protaut)})
                        psi_dict = {h : psicl(h, gamma.num_verts()) for h in half_edges}

                        #print("Gonna substitute the ", n, " variables ",     [0]*0 + [psi_dict[0+1]] + [0]*(m-0-1))
                        one = onekppoly(gamma.num_verts())
                        R_conts_markings = [powerseries_ring_subs(PsiPowerRing(Rpsi_applied_to_ai[i][leg_indices[i]]), [0]*i + [psi_dict[i+1]] + [0]*(m-i-1), one=one) for i in range(n)]
                        R_conts_edges = [powerseries_ring_subs(PsiPowerRing(edge_cont[dict_half_edges_to_indices[he0]][dict_half_edges_to_indices[he1]]), [psi_dict[he0], psi_dict[he1]], one=onekppoly(gamma.num_verts())) for [he0,he1] in gamma.edges()]
                        #R_conts_markings = [Rpsi_applied_to_ai[i][leg_indices[i]].subs({he_to_psis[i+1] : psi_dict[i+1]}) for i in range(n)]
                        #R_conts_edges = [edge_cont[dict_half_edges_to_indices[he0]][dict_half_edges_to_indices[he1]].subs({u:psi_dict[he0], v: psi_dict[he1]}) for [he0,he1] in gamma.edges()]
                        # print((Omega_prodtaut * prod(R_conts_markings) * prod(R_conts_edges)).pushforward() / ZZ(gamma.automorphism_number()))
                        # result += (Omega_prodtaut * prod(R_conts_markings) * prod(R_conts_edges)).pushforward() / ZZ(gamma.automorphism_number())

                        # TODO: give psidec = R_conts_markings + R_conts_edges instead of the product below
                        partial_result = (Omega_prodtaut).pushforward(psidec = R_conts_markings + R_conts_edges) / ZZ(gamma.automorphism_number())
                        #print(partial_result)
                        result_list += [partial_result] #partial_result#(Omega_prodtaut).pushforward(psidec = prod(R_conts_markings, onekppoly(gamma.num_verts())) * prod(R_conts_edges, onekppoly(gamma.num_verts()))) / ZZ(gamma.automorphism_number())
            return TR.sum(result_list)
        return CohFT(self.V, self.eta, ROmega, self.basis(), self.unit)


    def translation(self, T):
        r"""
        Return the translation on this CohFT by T.

        Implemented by following Definition 6 from https://arxiv.org/pdf/1712.02528.pdf

        INPUT:

        T : vector of power series in one variable
            T should have length dim V
            T should have valuation at least 2

        EXAMPLES::

            sage: from admcycles import CohFT, StableGraph
            sage: V = CombinatorialFreeModule(QQ,[1])
            sage: eta = matrix([[1]])
            sage: from admcycles import fundclass
            sage: def Omega(g,a):
            ....:     return fundclass(g,len(a))
            sage: C = CohFT(V, eta, Omega)
            sage: PR.<z> = PowerSeriesRing(QQ)
            sage: T = [0]
            sage: RC = C.translation(T)
            sage: RC(2,[1])
            Graph :      [2] [[1]] []
            Polynomial : 1
        """

        def TOmega(g,a):
            n = len(a)
            d = len(self._indices)
            a_indices = [self._indices.index(ai) for ai in a]
            z = T[0].parent().gens()[0]
            TR = TautologicalRing(g,n)
            result = TR(0)

            for m in range(3*g-3 + n+1):
                insertions_at_new_edges_mults = IntegerVectors(m,d)
                for ins_mults in insertions_at_new_edges_mults:
                    indices_at_new_edges = sum([ins_mults[i]*[i] for i in range(d)],[])
                    insertions_at_new_edges = [self._indices[i] for i in indices_at_new_edges]
                    partial_result = self(g,a + tuple(insertions_at_new_edges)) * multinomial(ins_mults) * prod(T[indices_at_new_edges[i]].subs(z=psiclass(n + 1 + i,g,n+m)) for i in range(m)) / ZZ(factorial(m))
                    result += partial_result.forgetful_pushforward(list(range(n+1,n+m+1)))
            return result
        return CohFT(self.V, self.eta, TOmega, self.basis(), self.unit)

class FrobeniusAlgebraFromCohFT(CombinatorialFrobeniusAlgebra):
    r"""
        EXAMPLES:
            sage: from admcycles import CohFT
            sage: from admcycles.cohomological_field_theory import HodgeCohFT, FrobeniusAlgebraFromCohFT
            sage: E = HodgeCohFT()
            sage: F = FrobeniusAlgebraFromCohFT(E)
            sage: v1 = F.basis()[1]
            sage: 2*v1*v1 + v1
            3*B[1]
            sage: F.trace(3*v1)
            3
    """
    def __init__(self, Omega):
        self._Omega = Omega
        CombinatorialFrobeniusAlgebra.__init__(self,
                                               base_ring=QQ,
                                               basis_keys=Omega._indices)


    def _repr_(self):
        return 'Frobenius algebra from ' + str(self._Omega)

    def trace_on_basis(self, a):
        # We use the formula eta(a,b) = trace(a*b)
        #indices = self._Omega._indices
        #etainv = self._Omega.eta_inverse()
        #e
        return self._Omega.eta_eval(self.basis()[a], self._Omega.unit, onindices = False)


    def product_on_basis(self, a, b):
        indices = self._Omega._indices
        etainv = self._Omega.eta_inverse()
        Omega03_on_basis = vector([self._Omega(0,tuple([a,b,c])).fund_evaluate() for c in indices])
        atimesb_on_basis = etainv*Omega03_on_basis
        return sum([atimesb_on_basis[i] * ba for i, ba in enumerate(self.basis())])

    def one(self):
        return self._Omega.unit


def powerseries_ring_subs(f, sub_vars, one=1):
    n = len(sub_vars)
    result = 0*sub_vars[0]
    #print("substituting in ", f)
    g = f
    f = f.dict()
    for monomial in f:
        #print(n, monomial, f[monomial], [sub_vars[i]**(monomial if n == 1 else monomial[i]) for i in range(n)])
        result += prod([sub_vars[i]**(monomial if n == 1 else monomial[i]) for i in range(n)], one)*f[monomial]
    return result

def HodgeCohFT(t=1):
    r"""
    Returns the Hodge CohFT with weight t, which is given by
    c_t(EE) = 1 + t lambda_1 + ... + t^g lambda_g,
    where EE is the Hodge bundle.

    EXAMPLES::

        sage: from admcycles.cohomological_field_theory import HodgeCohFT
        sage: E = HodgeCohFT()
        sage: E(1,[1,1])
        Graph :      [1] [[1, 2]] []
        Polynomial : 1 + 1/12*(kappa_1)_0 - 1/12*psi_1 - 1/12*psi_2
        <BLANKLINE>
        Graph :      [0] [[1, 2, 3, 4]] [(3, 4)]
        Polynomial : 1/24
        <BLANKLINE>
        Graph :      [1, 0] [[3], [1, 2, 4]] [(3, 4)]
        Polynomial : 1/12
        sage: E.check_pullback_separating(2,1)
        True
        sage: E.check_pullback_non_separating(2,1)
        True
    """
    V = CombinatorialFreeModule(QQ,[1])
    eta = matrix([[1]])
    def Omega(g,a):
        n = len(a)
        return sum(t**i * lambdaclass(i, g, n) for i in range(g+1))
    return CohFT(V, eta, Omega, unit=V.basis()[1])

def HyperellipticCohFT():
    r"""
    Returns the partial CohFT of hyperelliptic cycles Hyp_{g,n} with
    all markings being distinct Weierstrass points.

    EXAMPLES::

        sage: from admcycles.cohomological_field_theory import HyperellipticCohFT
        sage: from admcycles import Hyperell
        sage: H = HyperellipticCohFT()
        sage: H(2,[1]) == Hyperell(2,1)
        True
        sage: H.analyze(2,1)
        Respects Sn action  True
        Respects pullback along separating edges:  True
        Respects pullback along non-separating edges:  False
        Has a flat unit:  Not implemented
    """
    from admcycles import Hyperell
    V = CombinatorialFreeModule(QQ,[1])
    eta = matrix([[1]])
    def Omega(g,a):
        return Hyperell(g,len(a))
    return CohFT(V,eta,Omega, unit=V.basis()[1])

def ChiodoCohFT(r=1, s=0):
    r"""
    Returns the CohFT given by the Chiodo class, depending on parameters
    r,s as described in [LPSZ]_, page 5.

    EXAMPLES::

        sage: from admcycles.cohomological_field_theory import HyperellipticCohFT
        sage: from admcycles import Hyperell
        sage: H = HyperellipticCohFT()
        sage: H(2,[1]) == Hyperell(2,1)
        True
        sage: H.analyze(2,1)
        Respects Sn action  True
        Respects pullback along separating edges:  True
        Respects pullback along non-separating edges:  False
        Has a flat unit:  Not implemented
    """
    from admcycles import DR_cycle
    V = CombinatorialFreeModule(QQ,list(range(1,r+1)))
    # eta = matrix(QQ,r,r, lambda i,j : 1/ZZ(r)*ZZ(i+j % r == 0))
    def Omega(g,a):
        n = len(a)
        if (2*g-2+n)*s-sum(a) % r != 0:
            return 0
        return sum(DR_cycle(g,a,k=s,chiodo_coeff=True, r_coeff=r) for d in range(3*g-3+n+1))
    return CohFT(V,eta,Omega, unit=V.basis()[1])

