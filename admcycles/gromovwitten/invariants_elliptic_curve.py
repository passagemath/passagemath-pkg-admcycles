from __future__ import absolute_import
from copy import deepcopy
import sage.all
# pylint does not know sage
from sage.modules.free_module import FreeModule  # pylint: disable=import-error
from sage.rings.integer_ring import ZZ  # pylint: disable=import-error
from sage.rings.rational_field import QQ
from sage.arith.functions import lcm  # pylint: disable=import-error
from sage.misc.flatten import flatten  # pylint: disable=import-error
from sage.misc.cachefunc import cached_method  # pylint: disable=import-error

from admcycles import*
from sage.rings.power_series_ring import*
from sage.rings.power_series_ring import PowerSeriesRing
from sage.rings.multi_power_series_ring import MPowerSeriesRing_generic
from sage.rings.multi_power_series_ring_element import*
#from sage.rings.multi_power_series_ring_element import exp
from sage.arith.misc import* #for bernulli
from sage.misc.functional import* #for is_odd
from sage.functions.other import* #floor
from sage.groups.perm_gps.permgroup_named import* #symmetric group 
from sage.combinat.permutation import* #Permutation 
from sage.rings.fraction_field import* 
from sage.rings.fraction_field_element import*
from sage.rings.morphism import* 
from sage.matrix.constructor import* 
from sage.matrix.matrix2 import* 
from sage.calculus.var import* #variables
from sage.combinat.set_partition import* #set partitions
from admcycles.gromovwitten.n_point_correlation_function import point_correlation_function
from admcycles.gromovwitten.n_point_correlation_function_new_try import point_correlation_function2


R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]


def stationary_invariants(n,K,t=2,method_theta='recursive',method_pcf = 'regular'):

    r"""
    Returns the stationary invariant of the insertion tau_k1*...*tau_kn.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of integers K=[k1,...,kn] defining the insertion tau_k1*...*tau_kn.
        
    t: integer 
        Integer denoting the truncation of the power expansion of theta

        
    method : string
        String denoting the method of computing the power expansion of theta. 
    
    EXAMPLES::

        sage: from admcycles.gromovwitten import stationary_invariants
        sage: stationary_invariants(2,[0,0])
        -G2^2 + 5/6*G4
        sage: stationary_invariants(3,[1,1,3])
        140/3*G2^5 - 119/9*G2^3*G4 - 49/18*G2*G4^2 - 833/360*G2^2*G6 + 2107/2160*G4*G6

    """


    if n!=len(K):
        return "wrong input"
            ##Jo: I propose that instead of giving n,K and complaining if n != len(K), you just create a function taking K and set n=len(K)
            ##As a further comment: to complain that an input makes no sense, you should use 'raise ValueError('n must be the length of K')'
    else:
        T= PowerSeriesRing(R,n,"Z")
        FT = T.fraction_field()
        S=PowerSeriesRing(R,n,"z")

        z = S.gens()
        Z = T.gens()
        FZ = FT.gens()
        if method_pcf == 'regular':
            FNew = point_correlation_function(n,K,t,method_theta)
            solution = FNew.coefficients()
            term = prod(Z[i]**(K[i]+2) for i in range(n))
            return solution.get(term,0)
        else:
            trunc = int(max(n,sum(K)+2+2*n,t))         #trunc takes the maximun betwee the given trunctation and the lower truncation possible.
        
            var = ['H'+str(i) for i in range(2,trunc-1,2)]
            RR = PolynomialRing(R,var)
            H = RR.gens()
            T= PowerSeriesRing(RR,n,"Z")
            FT = T.fraction_field()
            S=PowerSeriesRing(RR,n,"z")
            z = S.gens()
            Z = T.gens()
            FZ = FT.gens()
            FNew = point_correlation_function2(n,K,t,method_theta)
            solution = FNew.coefficients()
            term = prod(Z[i]**(K[i]+2) for i in range(n))
            coeff = solution.get(term,0)
            if coeff == 0:
                return 0
            else: 
                Raux = coeff.parent()
                Haux = Raux.gens()
                B2=bernoulli(2)
                B4=bernoulli(4)
                B6=bernoulli(6)
                H_n = -G2/(6*B2)
                subs = [H_n]
                d = {Haux[0]:H_n}
                for k in range(4,trunc-1,2):
                    H_n=(8*(((-4/B2*G2)**2-(-8/B4*G4))/12*(-B2/4)*H_n.derivative(G2)+(-4/B2*G2*(-8/B4*G4)-(-12/B6*G6))/3*(-B4/8)*H_n.derivative(G4)+(-4/B2*G2*(-12/B6*G6)-(-8/B4*G4)**2)/2*(-B6/12)*H_n.derivative(G6))-4/B2*G2*H_n)/(4*k*(k+1))
                    subs.append(H_n)
                    d[Haux[int(k/2)-1]]=H_n
                return coeff.subs(d)


            

"""
def one_stationary_invariants(trunc):

    Returns F1 truncated by trunc using a different method as point_corrilation_function

    INPUT:

    trunc: integer 

    EXAMPLES::


    S = PowerSeriesRing(R,1,'z')
    Sgen = S.gens()
    z = Sgen[0]
    print(z)
    exponent = 0
    for k in range(1,2*trunc):
        exponent = exponent + 2/factorial(2*k)*G(2*k)*z**(2*k)

    exponent = exponent.O(2*trunc+1)
    print(exponent, exponent in S)
    F_1 = exponent.exp()
    return F_1


def check(K):
    return stationary_invariants(len(K)+1,K+[-2])== stationary_invariants(len(K),K)
"""

var('alpha beta omega')

def reduction(n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions computing the reduction of the insertion.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    EXAMPLES::
        sage: from admcycles.gromovwitten import reduction  
        sage: reduction(3,[[2,1],[2,alpha],[2,beta]])
        5*G2^3 + 5/2*G2*G4 + 1/12*G6
        sage: reduction(4,[[3,1],[1,alpha],[2,beta],[6,omega]])
        -4081/30*G2^7 - 20797/60*G2^5*G4 - 7573/24*G2^3*G4^2 - 2177/60*G2^4*G6 + 443519/5616*G2*G4^3 - 3823/330*G2^2*G4*G6 + 5466757/308880*G4^2*G6 + 128209/140400*G2*G6^2


    """

    if n == 0:
        return 0
    for i in range(n):
        if K[i][1]==1: #we apply V_k
            k = K[i][0]-1
            K=K[:i]+K[i+1:] #we erase the class we want to remove and apply the respective operator
            return V(k,n-1,K)
        elif  K[i][1]==alpha:#we apply overline_W
            k = K[i][0]-1
            K=K[:i]+K[i+1:]
            return overline_W(k,n-1,K) # we apply W_k
        elif K[i][1]==beta:
            k = K[i][0]-1
            K=K[:i]+K[i+1:]
            return W(k,n-1,K)
    Kaux = [] #if we reach this point is because we are working with an stationary invariant
    for k in K:
        Kaux.append(k[0])
    return stationary_invariants(n,Kaux)


def derivative(n,K,tau):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after doing the derivative by the descent insertion tau.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    tau: list
        List of two element [k,gamma] denoting the descent insertion tau_k(gamma)



    """

    result = 0 
    for i in range(n):
        tau2 = K[i]
        if tau2 == tau:
            K1 = K[:i]+K[i+1:]
            result = result + reduction_neg(n-1,K1)
    return result


def reduction_neg(n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after replaciong the negative descents by the respective operators and applying these operators.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    EXAMPLES::

        sage: from admcycles.gromovwitten import reduction_neg
        sage: reduction_neg(4,[[-3,1],[4,1],[2,omega],[1,omega]])
        5/6*G2^3 + 5/12*G2*G4 + 1/72*G6




    """

    for i in range(n):
        if K[i][0]<0:
            k=-1-K[i][0]
            gamma1 = K[i][1]
            K1 = K[:i]+K[i+1:]
            if (k,gamma1) != (1,omega):
                if gamma1 == omega:
                    tau = [k,1]
                    return (-1)**(k)*derivative(n-1,K1,tau)
                if gamma1 == alpha:
                    tau = [k,beta]
                    return (-1)**(k)*derivative(n-1,K1,tau)
                if gamma1 == beta:
                    tau = [k,alpha]
                    return (-1)**(k+1)*derivative(n-1,K1,tau)
                else:
                    tau = [k,omega]
                    return (-1)**(k)*derivative(n-1,K1,tau)
            else:
                return reduction_neg(n-1,K1)-derivative(n-1,K1,[1,1])
    return reduction(n,K)

def V(k,n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after applying the Virasoro operator V_k.

    INPUT:

    k : integer 
        Integer representing the Virasoro Operator V_k we are applying

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.


    """

    result = 0
    if k>-1:
        for i in range(n):
            gamma = K[i][1]
            l = K[i][0]
            p = 0
            if gamma == alpha or gamma == omega:
                p = 1
            L=K[:i]+ [(k+l,gamma)]+K[i+1:] # the derivative of the operators are implemented just by removing the class from the insertion.
            result = result + binomial(k+l+p,k+1)*reduction(n,L)
    else:  #the operator for k=-1 changes
        for i in range(n):
            gamma = K[i][1]
            l = K[i][0]
            if l >0: #this is the first fum of the operator
                L=K[:i]+[(l-1,gamma)]+ K[i+1:]
                result = result + reduction(n,L)
            else:
                if gamma == 1:
                    L=K[:i]+K[i+1:] #this is the first derivative of the formula
                    for j in range(n-1):
                        gamma2 = L[j][1]
                        l2 =L[j][0]
                        if gamma2 == omega and l2 == 0:
                            L2 = L[:j]+L[j+1:] # this is the second derivative
                            result = result + reduction(n-2,L2)
                elif gamma == alpha:
                    L=K[:i]+K[i+1:]
                    for j in range(n-1):
                        gamma2 = L[j][1]
                        l2 =L[j][0]
                        if gamma2 == omega and l2 == 0:
                            L2 = L[:j]+L[j+1:]
                            result = result + reduction(n-2,L2)
    return result
    
    
    
def overline_W(k,n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after applying the Virasoro operator overline{W}_k.

    INPUT:

    k : integer 
        Integer representing the Virasoro Operator overline{W}_k we are applying

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.


    """

    result = 0
    for i in range(n):
        gamma = K[i][1]
        l = K[i][0]
        if gamma == 1 or gamma ==beta:
            p=0
            gamma_cup = alpha
            if gamma == beta:
                p = 1
                gamma_cup = omega
            L=K[:i]+[(k+l,gamma_cup)]+K[i+1:]
            result = result + binomial(k+l+p,k+1)*reduction(n,L)
    return result
    
    
def W(k,n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after applying the Virasoro operator W_k.

    INPUT:

    k : integer 
        Integer representing the Virasoro Operator W_k we are applying

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.
        
    """


    result = 0
    for i in range(n):
        gamma = K[i][1]
        l = K[i][0]
        if gamma == 1 or gamma == alpha:
            p = 0
            gamma_cup = beta
            if gamma == alpha:
                p = 1
                gamma_cup = omega
            L=K[:i]+[(k+l,gamma_cup)]+K[i+1:]
            result = result +(-1)**p* binomial(k+l+p,k+1)*reduction(n,L)
    return result



def varphi(k,n,K,H):

    r"""
    Returns the invariant of the insertion hodge insertions H after multiplying by varphi_k (it can be seen as an operator).

    INPUT:

    k : integer 
        Integer representing the class varphi_k we are multiplying by.

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    H : the list of chern characters that the insertion has. 

    """

    result = (-1)**(k+1)* Hodge_reduction(n+1,[[k+1,1]]+K,H)
    for i in range(k):
        result = result + (-1)**i*(Hodge_reduction(n+2,[[i,1],[k-1-i,omega]]+K,H)-Hodge_reduction(n+2,[[i,alpha],[k-1-i,beta]]+K,H))
    for i in range(n):
        gamma = K[i][1]
        l = K[i][0]
        if l>= 0:
            if gamma == 1:
                K1=[[k+l,1]]+ K[:i]+K[i+1:]
                result = result +(-1)**k*(Hodge_reduction(n,K1,H))
            elif gamma == omega:
                K1= [[k+l,omega]]+K[:i]+K[i+1:]
                result = result -Hodge_reduction(n,K1,H)
            elif gamma == alpha:
                K1= [[k+l,alpha]] + K[:i]+K[i+1:]
                result = result +(-1)**k*Hodge_reduction(n,K1,H)
            elif gamma == beta:
                K1= [[k+l,beta]]+K[:i]+K[i+1:]
                result = result + Hodge_reduction(n,K1,H)
    return bernoulli(k+1)/factorial(k+1)*result


def Hodge_reduction(n,K,H):

    r"""
    Returns the invariant of the insertion with Hodge descent H and descent insertion K by recursively erasing the chern characters.
    
    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    H : the list of chern characters that the insertion has. 

    EXAMPLES::

        sage: from admcycles.gromovwitten import Hodge_reduction
        sage: Hodge_reduction(3,[[-2,1],[3,1],[4,omega]],[3])
        -7/432*G2^4 - 7/432*G2^2*G4 - 19/5184*G4^2 - 7/6480*G2*G6



    """

    if H == []:
        return reduction_neg(n,K)
    else:
        for k in H:
            if k%2==0:
                return 0
        k = H[0]
        H1=H[1:]
        return varphi(k,n,K,H1)
        

#I have writen two classes, one for descent insertions and other  for general insertions.
#However I have not change the previous functions to this classes. I extract the information to the class
# and call the function using this information, rather than applying the function to the class directly.

#I have programm the classes without any addition neither multiplication. 
#I think tha this should be useful for all the previous reduction functions and operator.
#It should be faster if in their recursion, instead of computing the invariant, just compute the reduced insertion
# that gives the same invariant.
    
class descent_insertion(object):

    r"""
    
    A class form of the product of a psiclass with the pullback of a class of E through  the evaluation maps.
    
    Internally, it is represented by a class of the basis of the cohomology of E (using the Hodge grading) and by a psi class.
    Hodge basis of the cohomology is {1,alpha,beta,omega}. The psi class is created by ``psiclass`` or by a formal_psi_class psi_i^a of the form of a list [i,a]    


    """

    def __init__(self, eval_class, psi_class = None, formal_psi_class = None ):
        self.eval_class = eval_class
        if formal_psi_class == None:
            self.psi_class = psi_class
            self.eval_map =list(psi_class.terms[0].poly.monom[0][1].keys())[0]
            self.psiclass_deg =list(psi_class.terms[0].poly.monom[0][1].values())[0]
        else:
            self.eval_map = formal_psi_class[0]
            self.psiclass_deg = formal_psi_class[1]

class insertion(object):

    r"""
    
    Insertion formed by a Hodge descent (which is a product of Chern characters) and a insertion (without Hodge class).

    
    Internally, it is represented by a list of integers [k1,...km] representing the product of chern characters ch_k1...ch_km, by 
        and by a list of descent insertions.



    """

    def __init__(self, Hodge_insertion, descent_insertions):
        self.Hodge_insertion= Hodge_insertion
        self.descent_insertions = descent_insertions
        self.descent_insertions_list = [[tau.psiclass_deg,tau.eval_class] for tau in descent_insertions]
        self.n_points = len(descent_insertions)

    def disconnected_invariant(self):
        r"""
        Returns the disconnected invariant of self as a polynomial in the quasimodular forms G2, G4 and G6.
            
        """
        
        return Hodge_reduction(self.n_points,self.descent_insertions_list,self.Hodge_insertion)
    
    #@cache
    def connected_invariant(self):
        r"""
        Returns the connected invariant of self without Hodge classes, as a polynomial in the quasimodular forms G2, G4 and G6.

        """


        n = self.n_points
        if n == 1:
            return self.disconnected_invariant()
        else:
            partitions = SetPartitions(n).list()[1:]
            result = 0
            for part in partitions:
                inv = 1
                for subset in part:
                    New_descent_insertion = []
                    for i in subset:
                        New_descent_insertion.append(self.descent_insertions[i-1])
                    new_insertion = insertion([],New_descent_insertion)
                    #print(new_insertion.descent_insertions_list)
                    inv = inv*new_insertion.connected_invariant()
                result += inv
            """
            for subset in partitions:
                New_descent_insertion = []
                for i in subset:
                    j = list(i)[0]
                    New_descent_insertion.append(self.descent_insertions[j-1])
                new_insertion = insertion([],New_descent_insertion)
                result = result + new_insertion.connected_invariant()
            """
            return self.disconnected_invariant() - result

"""
t1 = descent_insertion(omega,formal_psi_class = [1,3])
t2 = descent_insertion(1,formal_psi_class = [2,1])
t3 = descent_insertion(alpha,formal_psi_class = [3,1])
t4 = descent_insertion(beta,formal_psi_class = [4,1])
I11 = insertion([],[t1,t2,t3,t4])
print("connected omega 1 alpha beta", I11.connected_invariant())
d1 = I11.connected_invariant()
t1 = descent_insertion(omega,formal_psi_class = [1,3])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
I12 = insertion([],[t1,t2])
print("connected omega omega", I12.connected_invariant())
d2 =  I12.connected_invariant()
t1 = descent_insertion(omega,formal_psi_class = [1,3])
t2 = descent_insertion(1,formal_psi_class = [2,1])
t3 = descent_insertion(1,formal_psi_class = [3,1])
t4 = descent_insertion(omega,formal_psi_class = [4,1])
I21 = insertion([],[t1,t2,t3,t4])
d3 = I21.connected_invariant()
print("connected omega alpha alpha",d3 )
result = 2*d3*d2-2*d1*d2
print("result",result)
hola


t1 = descent_insertion(omega,formal_psi_class = [1,1])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
t3 = descent_insertion(alpha,formal_psi_class = [3,1])
I22 = insertion([],[t1,t2,t3])
print("connected omega omega 1", I22.connected_invariant())

t1 = descent_insertion(omega,formal_psi_class = [1,1])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
t3 = descent_insertion(beta,formal_psi_class = [3,1])
I31 = insertion([],[t1,t2,t3])
print("connected omega beta alpha", I31.connected_invariant())

t1 = descent_insertion(omega,formal_psi_class = [1,1])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
t3 = descent_insertion(alpha,formal_psi_class = [3,1])
I32 = insertion([],[t1,t2,t3])
print("connected omega omega 1", I32.connected_invariant())

t1 = descent_insertion(omega,formal_psi_class = [1,1])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
t3 = descent_insertion(1,formal_psi_class = [3,1])
I41 = insertion([],[t1,t2,t3])
print("connected omega beta alpha", I41.connected_invariant())

t1 = descent_insertion(omega,formal_psi_class = [1,1])
t2 = descent_insertion(omega,formal_psi_class = [2,1])
t3 = descent_insertion(omega,formal_psi_class = [3,1])
I42 = insertion([],[t1,t2,t3])
print("connected omega omega 1", I42.connected_invariant())

result = I11.connected_invariant()*I12.connected_invariant()-I21.connected_invariant()*I22.connected_invariant()+I31.connected_invariant()*I32.connected_invariant()+I41.connected_invariant()*I42.connected_invariant()
print("final staff",result)
"""