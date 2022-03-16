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

from admcycles.stable_graph import StableGraph
from admcycles.admcycles import prodtautclass
from admcycles import list_strata

import itertools
    
class CohFT:
    def __init__(self, V, eta, Omega, basis = None, unit=None, onindices=True):
        #Check if basis is a basis of V
        if V.rank() != eta.ncols():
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
            return Omega_temp(g,a)
        self.Omega = Omega
        self.unit = unit
    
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
        d = self.V.rank()
        vectors = itertools.product([range(d) for i in range(n)])
        for v in vectors:
            v_switch12 = [v[1],v[0]] + v[2:]
            v_shift = [v[(i+1)%n] for i in range(n)]
            if self.Omega(g,v) != self.Omega(v_switch12) or self.Omega(g,v) != self.Omega(g,v_shift):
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
            sage: Omega(2,[1,1,1])
            Graph :      [2] [[1, 2, 3]] []
            Polynomial : 1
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
        print("Respects Sn action ", "Not implemented")
        print("Respects pullback along separating edges: ", self.check_pullback_separating(g,n))
        print("Respects pullback along non-separating edges: ", self.check_pullback_non_separating(g,n))
        print("Has a flat unit: ", "Not implemented")
        
    
    def frobenius_algebra(self):
        raise NotImplementedError
    
    def Raction(self, R):
        raise NotImplementedError
        
    def translation(self, T):
        raise NotImplementedError
