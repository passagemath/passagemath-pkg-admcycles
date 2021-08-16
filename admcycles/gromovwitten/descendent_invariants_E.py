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
import time 
from admcycles import*
from sage.rings.power_series_ring import*
from sage.rings.power_series_ring import PowerSeriesRing
from sage.rings.multi_power_series_ring import MPowerSeriesRing_generic
from sage.rings.multi_power_series_ring_element import*

from sage.arith.misc import* #for bernulli
from sage.misc.functional import* #for is_odd
from sage.functions.other import* #floor
from sage.groups.perm_gps.permgroup_named import* #symmetric group 
from sage.combinat.permutation import* #Permutation 
from sage.sets.finite_set_maps import FiniteSetMaps
from sage.rings.fraction_field import* 
from sage.rings.fraction_field_element import*
from sage.rings.morphism import* 
from sage.matrix.constructor import* 
from sage.matrix.matrix2 import* 
from sage.calculus.var import* #variables
from sage.combinat.partition import OrderedPartitions
from sage.combinat.integer_vector import IntegerVectors
from sage.combinat.set_partition import* #set partitions
from sage.combinat.cartesian_product import*
from sage.categories.cartesian_product import*
from itertools import*
from functools import wraps
from admcycles.gromovwitten.n_point_correlation_function import*
from admcycles.gromovwitten.qmod_forms import*


R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]


def memoize_stationary(function):
    r"""


    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        n = args[0]
        K = args[1]
        K.sort()
        keys = (n,tuple(K))
        if keys in memo:
            rv = memo[keys]
            return rv
        else: 
            rv = function(*args)
            memo[keys] = rv
            return rv
    return wrapper

@memoize_stationary
def stationary_invariants(n,K,t=2,method_theta='recursive',method_pcf = 'recursion'):

    r"""
    Returns the stationary invariant of the insertion tau_k1*...*tau_kn.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of integers K=[k1,...,kn] defining the insertion tau_k1*...*tau_kn.
        
    t: integer 
        Integer denoting the truncation of the power expansion of theta
        
    method_theta : string
        String denoting the method of computing the power expansion of theta. 

    method_pcf : string
        String denoting the method of computing the power expansion of the n-point correlation function. 
    
    EXAMPLES::

        sage: from admcycles.gromovwitten import stationary_invariants
        sage: stationary_invariants(2,[0,0])
        -G2^2 + 5/6*G4
        sage: stationary_invariants(3,[1,2,3])
        84*G2^6 + 121/3*G2^4*G4 - 907/21*G2^2*G4^2 - 283/72*G2^3*G6 + 325/28*G4^3 - 859/720*G2*G4*G6 + 539/4320*G6^2

    """


    T= PowerSeriesRing(R,n,"Z") #I think this is not needed
    FT = T.fraction_field()    #
    S=PowerSeriesRing(R,n,"z")  # 
    z = S.gens() #
    Z = T.gens() #
    FZ = FT.gens() #

    if method_pcf == 'determinant' or n==1: # we use the non recursive method for compution the n-point correlation function
        t = sum(K)+2*n+1
        FNew = det_point_correlation_function(n,t)

        solution = FNew.coefficients()
        term = prod(Z[i]**(K[i]+2) for i in range(n)) #term of F_n whose coefficient is the quasimodular form we need to compute

        return solution.get(term,0)

    else: #we use the recursive method for computing the n point correlation function

        t = sum(K)+2*n+1
        FNew = recursive_correlation_function(n,t)
        solution = FNew.coefficients()
        term = prod(Z[i]**(K[i]+2) for i in range(n)) #term of F_n whose coefficient is the quasimodular form we need to compute
        
        return solution.get(term,0)


            
var('alpha beta omega')



def ord_alpha_beta(K):
    r"""
    Returns a tuple of the form (sign, tau_k_i1(gamma_i1)*...*tau_k_in(gamma_in)) where k_i1<=....<=k_in and sign is the sign coming from ordering the insertion.

    INPUT:

    K : list
        List of integers K=[k1,...,kn] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n), where all gamma_i are all either alpha or beta class.

    """

    KK = [copy(k) for k in K] 
    KK.sort() # ordered the insertion
    KKK = [copy(k) for k in KK] # copy of the ordered list KK that we will use for computing the sign
    perm = []
    for k in K: # Now we compute the sign coming from ordering the insertion
        j = KKK.index(k)
        KKK[j]=0
        perm.append(j+1)
    perm = Permutation(perm) # permutation that maps K to KK.
    return perm.sign(), KK



def ord_ins(K):
    r"""
    Returns a tuple of the form (sign, tau_k_i1(gamma_i1)*...*tau_k_in(gamma_in)) where the insertion tau_k_i1(gamma_i1)*...*tau_k_in(gamma_in)
    is ordered by first the descendent insertion with evaluation class 1, followed by the ones with evaluation class alpha, next the beta classes 
    and finally the omega classes. Sign is the sign coming from reordering the insertion.

    INPUT:

    K : list
        List of integers K=[[k1,gamma_1],...,[kn,gamma_m]] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).

    """
    upto = 0 # exponent of -1 representing the sign
    ones = [] # list of descendent insertions with evaluation class 1
    alphas = [] # list of descendent insertions with evaluation class alpha
    betas = [] # list of descendent insertions with evaluation class beta
    omegas = [] # list of descendent insertions with evaluation class omega
    count_betas = 0 # we will count the number of beta classes before a descendent insertion inside K
    for des in K: # first, we split the insertion into the different evaluation class lists counting the signs
        if des[1] == 1:
            ones.append(des)
        elif des[1] == omega:
            omegas.append(des)
        elif des[1] == alpha:
            alphas.append(des)
            upto += count_betas # update the sign, since to isolate the alpha classes, we need to commute them with the beta classes before it in K.
        else:
            betas.append(des)
            count_betas+=1 # counts the betas that appears in the insertion until the current position
    ones.sort() # once we have isolated the descendent classes by their evaluation class we have to order them by their degrees
    omegas.sort()
    sign1 ,alphas = ord_alpha_beta(alphas)
    sign2 ,betas = ord_alpha_beta(betas)
    return (-1)**(upto)*sign1*sign2,ones+alphas+betas+omegas



def reduction2(n,K):
    r"""
    Returns the Gromov Witten invariant of the insertion without Hodge insertion reducing it to stationary invariants via the formula coming from the Virasoro operators.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [[k,gamma],..] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    """
    
    coeff , KK = ord_ins(K)
    ones = []
    alphas = []
    betas = []
    omegas = []
    
    for k in KK: # need to do a sum indexed in the partitions of the set {1,...,n} such that the product of the evaluation classes of each subset of the partition is omega
        if k[1] == 1:
            ones.append(tuple(k))
        elif k[1] == alpha:
            alphas.append(tuple(k))
        elif k[1] == beta:
            betas.append(tuple(k))
        else:
            omegas.append(tuple(k))
    
    if len(alphas)!=len(betas): # if the number of alphas classes is different to the nummber of beta classes no partition is valid so the formula is zero
        return 0
    
    else:
    
        result = 0
        S = SymmetricGroup(len(alphas)).list() #first we compute all the possible subsets of the form {tau_k(alpha),tau_l(beta)}
    
        for s in S: 

            coeff1 = s.sign()*(-1)**(int(len(alphas)*(len(alphas)-1)/2))
            comb = [[copy(i)] for i in omegas] #list of subsets of the partition
            s_dict = s.dict()

            for key in s_dict:
                comb.append([alphas[key-1],betas[s_dict[key]-1]]) #we add to the list of partition the subsets with the alpha and beta classes
            
            M = FiniteSetMaps(len(ones), len(comb)) # a map from ones to comb will represent how we distribute the 1 classes along the partition
            
            for m in M:

                comb2 = [copy(i) for i in comb]

                for i in range(len(ones)):
                    im = m[i]
                    comb2[im]= comb2[im]+[ones[i]] #we add the class to the respective subset of the partition
                new_K = [] #the respective stationary invariant to be computed

                comb_coeff= 1
                for prod in comb2: 

                    l = 1
                    sum_k = 0
                    for desc in prod:
                        l += desc[0]-1
                        sum_k+= desc[0]
                        comb_coeff = Rational((1,factorial(desc[0])))* comb_coeff

                    comb_coeff = comb_coeff* factorial(sum_k) #coeffitient of the formula without the sign
                    sta_inv =[l, omega] #new descendent insertion 
                    new_K.append(sta_inv) #we add the descendent insertion to the stationary invariant

                result += coeff*coeff1*comb_coeff*reduction_neg(len(new_K),new_K) #NOTE need yet the sign and the combinatorial number
        return result
                        

            
        
        
            

def reduction(n,K):

    r"""
    Returns the Gromov Witten invariant of the insertion without Hodge insertion reducing it to the stationay case applying recursively the Virasoro operatos.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    EXAMPLES::
        sage: from admcycles.gromovwitten import reduction  
        sage: var('alpha beta omega')
        (alpha, beta, omega)
        sage: reduction(3,[[2,1],[2,alpha],[2,beta]])
        15*G2^3 + 15/2*G2*G4 + 1/4*G6
        sage: reduction(4,[[3,1],[1,alpha],[2,beta],[6,omega]])
        -1001/5*G2^7 - 2506/5*G2^5*G4 - 1823/4*G2^3*G4^2 - 2093/40*G2^4*G6 + 4109/36*G2*G4^3 - 7389/440*G2^2*G4*G6 + 404411/15840*G4^2*G6 + 1189/900*G2*G6^2


    """

    if n == 0:
        return 1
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
    Returns the stationary invariant of the insertion without hodge insertions after applying the derivative by the descendent insertion tau.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    tau: list
        List of two element [k,gamma] denoting the descendent insertion tau_k(gamma)



    """

    result = 0 
    sign = 0
    for i in range(n):
        tau2 = K[i]
        if tau2 == tau:
            K1 = K[:i]+K[i+1:]
            result = result + (-1)**sign*reduction_neg(n-1,K1)
        if tau2[1] in [alpha,beta] and tau[1] in [alpha,beta]:
                sign+=1
    return result

def memoize_reduction_neg(function):

    memo = {}
    @wraps(function)
    def wrapper(*args):
        (n, K) = args
        sign, K1 = ord_ins(K)
        key_desc = [tuple(ev) for ev in K1 ]

        keys = (n,tuple(key_desc))
        if keys in memo:
            rv = memo[keys]
            return sign*rv
        else: #we have never computed the invariant
            rv = function(n,K1)
            memo[keys] = rv
            return sign*rv
    return wrapper

@memoize_reduction_neg
def reduction_neg(n,K):

    r"""
    Returns the stationary invariant of the insertion without hodge insertions after replaciong the negative descendents by the respective operators and 
    applying these operators.

    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    EXAMPLES::

        sage: from admcycles.gromovwitten import reduction_neg
        sage: var('alpha beta omega')
        (alpha, beta, omega)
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
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.


    """

    result = 0
    sign = 0
    if k>-1:
        for i in range(n):
            gamma = K[i][1]
            l = K[i][0]
            p = 0
            if gamma == alpha or gamma == omega:
                p = 1
            L=[[k+l,gamma]]+K[:i]+ K[i+1:] # the derivative of the operators are implemented just by removing the class from the insertion.
            sign2 = sign 
            if gamma in [omega,1]:
                sign2 = 0
            if k+l+p >= 0:#NOTE: check if this is required
                result = result +(-1)**sign2* binomial(k+l+p,k+1)*reduction_neg(n,L)
            if gamma in [alpha,beta]:
                sign+=1


    else:  #the operator for k=-1 changes
        for i in range(n):
            gamma = K[i][1]
            l = K[i][0]
            sign2 = sign
            if l >0: #this is the first fum of the operator
                L=[[l-1,gamma]]+ K[:i]+K[i+1:]
                if gamma in [1,omega]:
                    sign2 = 0
                result = result + (-1)**sign2*reduction_neg(n,L)
                if gamma in [alpha,beta]:
                    sign += 1
            else:
                if gamma == 1:
                    L=K[:i]+K[i+1:] #this is the first derivative of the formula
                    for j in range(n-1):
                        gamma2 = L[j][1]
                        l2 =L[j][0]
                        if gamma2 == omega and l2 == 0:
                            L2 = L[:j]+L[j+1:] # this is the second derivative
                            result = result + reduction_neg(n-2,L2)
                elif gamma == alpha:
                    L=K[:i]+K[i+1:]
                    sign3 = 0
                    for j in range(n-1):
                        gamma2 = L[j][1]
                        l2 =L[j][0]
                        if gamma2 == beta and l2 == 0:
                            L2 = L[:j]+L[j+1:]
                            result = result + (-1)**(sign+sign3)*reduction_neg(n-2,L2)
                        if gamma2 in [alpha,beta]:
                            sign3 += 1
                if gamma in [alpha,beta]:
                    sign+= 1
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
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.


    """

    result = 0
    sign = 0
    for i in range(n):
        gamma = K[i][1]
        l = K[i][0]
        if gamma == 1 or gamma ==beta:
            sign2 = 0
            p=0
            gamma_cup = alpha
            if gamma == beta:
                sign2 = sign
                p = 1
                gamma_cup = omega
            L=[[k+l,gamma_cup]]+K[:i]+K[i+1:]
            if k+l+p>= 0: #NOTE: check if this is required. It can be negative, but does this means that it has to be zero?
                result = result + (-1)**sign2 * binomial(k+l+p,k+1)*reduction_neg(n,L)
        if gamma in [alpha,beta]:
            sign += 1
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
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.
        
    """


    result = 0
    sign = 0
    for i in range(n):
        gamma = K[i][1]
        l = K[i][0]
        if gamma == 1 or gamma == alpha:
            p = 0
            gamma_cup = beta
            sign2 = 0
            if gamma == alpha:
                sign2 = sign
                p = 1
                gamma_cup = omega
            L=[(k+l,gamma_cup)]+K[:i]+K[i+1:]
            if k+l+p >= 0: #NOTE: check if this is required. It can be negative, but does this means that it has to be zero?
                result = result +(-1)**(p+sign2)* binomial(k+l+p,k+1)*reduction_neg(n,L)
        if gamma in [alpha,beta]:
            sign += 1
    return result


# #NOTE: correct this, the signs of the derivatives are wrong, however the other method is done------------------------------------------------------------------------------------------------------------------------------
# def varphi(k,n,K,H):

#     r"""
#     Returns the invariant of the insertion hodge insertions H after multiplying by varphi_k (it can be seen as an operator).

#     INPUT:

#     k : integer 
#         Integer representing the class varphi_k we are multiplying by.

#     n : integer 
#         Integer n of M_{g,n}(X,beta).

#     K : list
#         List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
#         k is an integer and gamma is an element of the basis of the cohomology.

#     H : the list of chern characters that the insertion has. 

#     """

#     result = (-1)**(k+1)* Hodge_reduction(n+1,[[k+1,1]]+K,H)
#     for i in range(k):
#         result = result + (-1)**i*(Hodge_reduction(n+2,[[i,1],[k-1-i,omega]]+K,H)-Hodge_reduction(n+2,[[i,alpha],[k-1-i,beta]]+K,H))
#     for i in range(n):
#         gamma = K[i][1]
#         l = K[i][0]
#         if l>= 0:
#             if gamma == 1:
#                 K1=[[k+l,1]]+ K[:i]+K[i+1:]
#                 result = result +(-1)**k*(Hodge_reduction(n,K1,H))
#             elif gamma == omega:
#                 K1= [[k+l,omega]]+K[:i]+K[i+1:]
#                 result = result -Hodge_reduction(n,K1,H)
#             elif gamma == alpha:
#                 K1= [[k+l,alpha]] + K[:i]+K[i+1:]
#                 result = result +(-1)**k*Hodge_reduction(n,K1,H)
#             elif gamma == beta:
#                 K1= [[k+l,beta]]+K[:i]+K[i+1:]
#                 result = result + Hodge_reduction(n,K1,H)
#     return bernoulli(k+1)/factorial(k+1)*result


#----------------NOTE: CHECK THIS------------------

# def Hodge_reduction(n,K,H):

#     r"""
#     Returns the invariant of the insertion with Hodge descendent H and descendent insertion K by recursively erasing the chern characters.
    
#     INPUT:

#     n : integer 
#         Integer n of M_{g,n}(X,beta).

#     K : list
#         List of tuples [k,gamma] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
#         k is an integer and gamma is an element of the basis of the cohomology.

#     H : the list of chern characters that the insertion has. 

#     EXAMPLES::

#         sage: from admcycles.gromovwitten import Hodge_reduction
#         sage: var('alpha beta omega')
#         (alpha, beta, omega)
#         sage: Hodge_reduction(3,[[-2,1],[3,1],[4,omega]],[3])
#         -7/432*G2^4 - 7/432*G2^2*G4 - 19/5184*G4^2 - 7/6480*G2*G6



#     """

#     if H == []:
#         return reduction_neg(n,K)
#     else:
#         for k in H:
#             if k%2==0:
#                 return 0
#         k = H[0]
#         H1=H[1:]
#         return varphi(k,n,K,H1)
#-----------------------------------------------------------------------------------------------------------------------------------------------------


def Hodge_reduction(n,K,H):
    r"""
    Returns the invariant of the insertion with Hodge descendent H (only of chern character) and descendent insertions K by recursively erasing the Chern characters 
    applying directly the operator Y_k.
    
    INPUT:

    n : integer 
        Integer n of M_{g,n}(X,beta).

    K : list
        List of tuples [[k,gamma],...] defining the insertion tau_k1(gamma_1)*...*tau_kn(gamma_n).
        k is an integer and gamma is an element of the basis of the cohomology.

    H : list
        List of integers [l1,...,lm] defining product of the Chern Characters ch_l1*...*ch_lm

    """


    if H == []: #if there is no hodge descendent we apply reduction_neg
        
        result = reduction_neg(n,K)
        return result

    else: #if we have Hodge descent, we have to reduce it to the case without them.

        for k in H: #if some cher character is even, the invariant is zero
            if k%2==0:
                return 0

        k = H[len(H)-1] #we begin with the last chern class
        H1=H[:len(H)-1]

        result = Hodge_reduction(n+1,[[k+1,1]]+K,H1) #first part of the formula of the operator Y_k

        sign1 = 0 #we need to keep the track of some sign due to the derivatives of the fomrulas

        for i in range(len(K)): #second part of the formula of the operator Y_k

            ins = K[i]
            new_K = [[k+ins[0],ins[1]]]+K[:i]+K[i+1:] #derivative of the corresponding insertion
            sign2 = sign1

            if ins[1] in [1,omega]: #if the class of the derivative has even degree, there is no sign
                sign2 = 0

            result += -(-1)**sign2*Hodge_reduction(n,new_K,H1)

            if ins[1] in [alpha,beta]: #the sign of the derivative comes from the number of odd degree classes before it
                sign1 += 1

        for i in range(k): # last part of the formula of the operator Y_k

            f1 =Hodge_reduction(n+2,[[i,1],[k-1-i,omega]]+K,H1)
            f2 = Hodge_reduction(n+2,[[i,alpha],[k-1-i,beta]]+K,H1)
            result += (-1)**i*(f1-f2)

        return bernoulli(k+1)/factorial(k+1)*result

def deg_ev_class(ev):
    if ev == 1:
        return 0
    elif ev == omega:
        return 2
    else:
        return 1







class descendent_GW_class_E(object):

    r"""
    
    Insertion formed by a Hodge descendent(which is a product of Chern characters and lambda classes) and a insertion (without Hodge class).

    
    Internally, it is represented by: 

        lambda_classes : list
                         List of positive integers [l_1,...l_k] representing the multiplication of lambda classes lambda_{l_1}...lambda_{l_k}
        
        Chern_char : list 
                      List of positive integers [m_1,...m_k'] representing the multiplication of Chern characters ch_{m_1}...ch_{m_k'}
        
        descendent_insertions : list
                                List of tuples [[k_1,gamma_1],...,[k_n,gamma_n]] representing the insertion tau_{k_1}(gamma_1)...tau_{k_n}(gamma_n)

    EXAMPLE::

    sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
    
    sage: I1 = descendent_GW_class_E([],[],[[1,omega],[1,alpha],[1,beta],[1,1]]);I1
    Descendent classes: [[1, omega], [1, alpha], [1, beta], [1, 1]]
    Lambda classes: []
    Chern characters: []

    sage: I2 = descendent_GW_class_E([1,2],[],[[1,alpha],[1,beta],[0,1]]);I2
    Descendent classes: [[1, alpha], [1, beta], [0, 1]]
    Lambda classes: [1, 2]
    Chern characters: []

    sage: I3 = descendent_GW_class_E([],[1,3],[[0,omega],[0,1]]);I3
    Descendent classes: [[0, omega], [0, 1]]
    Lambda classes: []
    Chern characters: [1, 3]


    """

    def __init__(self,lambda_classes, Chern_char, descendent_insertions):

        lambda_classes.sort()
        Chern_char.sort()

        self.lambda_classes = lambda_classes #lambda classes of the insertion
        self.Chern_char = Chern_char #chern characters of the insertion
        self.descendent_insertions = descendent_insertions #list of descendentinsertions 
        self.eval_classes = [ev[1] for ev in descendent_insertions]
        self.n_points = len(descendent_insertions) #number of marked points

    def __repr__(self):

        return 'Descendent classes: ' + repr(self.descendent_insertions) + '\n' + 'Lambda classes: '+ repr(self.lambda_classes)+'\n'+'Chern characters: '+repr(self.Chern_char)


    def odd_classes(self):

        k = 0
        for ev in  self.eval_classes:
            if ev == alpha:
                k += 1
            elif ev == beta:
                k += -1
        return k == 0
    

    def g(self):
        r"""
        Returns the genus of the insertion. It is fixed by the degree axiom.
        
        EXAMPLE:: 

            sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
            sage: I1 = descendent_GW_class_E([],[],[[1,omega],[1,alpha],[1,beta],[1,1]])
            sage: I1.g()
            2.0


        """
        
        deg = 2*(sum(self.lambda_classes)+sum(self.Chern_char))
        for des in self.descendent_insertions:
            deg += 2*des[0] + deg_ev_class(des[1])
        
        return 1/4*(4-2*len(self.descendent_insertions)+deg)


    def sort(self):
        r"""
        Returns a tuple (sign, I) where I is a descendent_GW_class_E class comming from reordering the descendent_insertions of self such that they are ordered as 
        [[k_1,1],..,[k_i,1],[k_{i+1},alpha],...,[k_j,alpha],[k_{j+1},beta],....,[k_l,beta],[k_{l+1},omega],...,[k_n,omega]] with k_1<...<k_i, k_{i+1}<...<k_j, 
        k_{j+1}<...<k_l, and k_{l+1}<...<k_n. On the other hand, sign is the sign appearing from reordering the odd classes.

            
        """

        desc_classes = self.descendent_insertions
        n = len(desc_classes)

        ones, alphas, betas, omegas = [],[],[],[]

        a_aux, b_aux = [], []
        a, b = 0, 0

        sign = 1
        num_betas = 0

        for i in range(n):
            if desc_classes[i][1] == 1:
                ones.append(desc_classes[i])
            elif desc_classes[i][1] == omega:
                omegas.append(desc_classes[i])
            elif desc_classes[i][1] == alpha:
                alphas.append(desc_classes[i])
                a_aux.append((desc_classes[i][0],a))
                a += 1
                sign = (-1)**num_betas *sign
            else:
                betas.append(desc_classes[i])
                b_aux.append((desc_classes[i][0],b))
                b += 1
                num_betas += 1
        
        ones.sort()
        omegas.sort()
        a_aux.sort()
        b_aux.sort()
        new_alphas, new_betas, p_a, p_b = [],[],[],[]

        for a in a_aux:
            p_a.append(a[1]+1)
            new_alphas.append(alphas[a[1]])

        for b in b_aux:
            p_b.append(b[1]+1)
            new_betas.append(betas[b[1]])

        p_a = Permutation(p_a)
        p_b = Permutation(p_b)
        sign = sign * p_a.signature()*p_b.signature()

        return sign, descendent_GW_class_E(self.lambda_classes,self.Chern_char,ones+new_alphas+new_betas+omegas)


    def check_string(self):
        r"""
        Returns whether we can apply the string equation in order to compute the invariant of self.
        
        """

        if len(self.eval_classes) <= 3 and int(self.g()) == 0:
            return False
        else:
            for des in self.descendent_insertions:
                if des == [0,1]:
                    return True
            return False


    def check_divisor(self):
        r"""
        Returns whether we can apply the divisor equation in order to compute the invariant of self.
        
        """
        if len(self.eval_classes) <= 3 and int(self.g())== 0:
            return False
        else:
            for des in self.descendent_insertions:
                if des == [0,omega]:
                    return True
            return False


    def check_dilation(self):
        r"""
        Returns whether we can apply the dilation equation in order to compute the invariant of self.
        
        """
        if len(self.eval_classes) <= 3 and int(self.g()) == 0:
            return False
        else:
            for des in self.descendent_insertions:
                if des == [1,1]:
                    return True
            return False


    def string(self):
        r"""
        Returns the invariant of self applying first the string equation. It assumes that we can apply the equation.

        EXAMPLE::
        sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[1,alpha],[1,beta],[1,1]])
        sage: I.string()
        -16*G2^2 + 20/3*G4

        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,omega],[1,1]])
        sage: I.string()
        -10*G2^3 + 5/6*G2*G4 + 7/24*G6

        """

        for i in range(len(self.descendent_insertions)):
            if self.descendent_insertions[i] == [0,1]:
                break
        desc = self.descendent_insertions[:i]+self.descendent_insertions[i+1:]
        result = 0
        for j in range(len(desc)):
            new_desc = [copy(t) for t in desc]
            if new_desc[j][0] > 0:
                new_desc[j][0] += -1
                new_class = descendent_GW_class_E([],[], new_desc)
                result += new_class.connected_invariant()
        return result 


    def dilation(self):
        r"""
        Returns the invariant of self applying first the dilation equation. It assumes that we can apply the equation.

        EXAMPLE::

        sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[1,alpha],[1,beta],[1,1]])
        sage: I.dilation()
        -16*G2^2 + 20/3*G4

        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,omega],[1,1]])
        sage: I.dilation()
        -10*G2^3 + 5/6*G2*G4 + 7/24*G6

        """

        for i in range(len(self.descendent_insertions)):
            if self.descendent_insertions[i] == [1,1]:
                break
        desc = self.descendent_insertions[:i]+self.descendent_insertions[i+1:]
        new_class = descendent_GW_class_E([],[], desc)
        coef = 2 * int(new_class.g())-2+len(desc)
        if coef == 0:
            return 0
        else:
            return coef* new_class.connected_invariant()



    def divisor(self):
        r"""
        Returns the invariant of self applying first the divisor equation. It assumes that we can apply the equation.

        EXAMPLE::

        sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[1,alpha],[1,beta],[1,1]])
        sage: I.divisor()
        -16*G2^2 + 20/3*G4

        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,omega],[1,1]])
        sage: I.divisor()
        -10*G2^3 + 5/6*G2*G4 + 7/24*G6

        """

        for i in range(len(self.descendent_insertions)):
            if self.descendent_insertions[i] == [0,omega]:
                break
        desc = self.descendent_insertions[:i]+self.descendent_insertions[i+1:]
        new_class = descendent_GW_class_E([],[], desc)
        result = Diff(new_class.connected_invariant())

        for j in range(len(desc)):
            new_desc = [copy(t) for t in desc]
            if new_desc[j][1] == 1 and new_desc[j][0] > 0:
                new_desc[j] = [new_desc[j][0]-1, omega]
                new_class = descendent_GW_class_E([],[], new_desc)
                result += new_class.connected_invariant()
        return result     
        


    def memoize_disconnected(function):

        memo = {}
        @wraps(function)
        def wrapper(*args):
            sign, new_GW_class = args[0].sort()
            key_desc = []
            for ev in new_GW_class.descendent_insertions:
                key_desc.append(tuple(ev))
            keys = (tuple(new_GW_class.lambda_classes),tuple(new_GW_class.Chern_char),tuple(key_desc))
            if keys in memo:
                rv = memo[keys]
                return sign*rv
            else: 
                rv = function(new_GW_class)
                memo[keys] = rv
                return sign*rv
        return wrapper

    @memoize_disconnected
    def disconnected_invariant(self):
        r"""
        Returns the disconnected invariant of self as a polynomial in the quasimodular forms G2, G4 and G6. 

        EXAMPLE::

        sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,omega],[1,1]])
        sage: I.disconnected_invariant()
        -15/2*G2^3 + 5/4*G2*G4 + 7/24*G6

        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,alpha],[1,1],[1,beta]])
        sage: I.disconnected_invariant()
        -36*G2^3 + 6*G2*G4 + 7/5*G6

        sage: I = descendent_GW_class_E([],[],[[0,omega],[1,omega],[3,alpha],[1,1],[1,beta]])
        sage: I.disconnected_invariant()
        1792/3*G2^5 - 448/9*G2^3*G4 - 5920/63*G2*G4^2 - 2024/45*G2^2*G6 + 532/27*G4*G6

        sage: I = descendent_GW_class_E([],[],[[1,omega],[2,omega],[3,alpha],[1,1],[1,beta]])
        sage: I.disconnected_invariant()
        3360*G2^6 + 4840/3*G2^4*G4 - 36280/21*G2^2*G4^2 - 1415/9*G2^3*G6 + 3250/7*G4^3 - 859/18*G2*G4*G6 + 539/108*G6^2

            
        """

        if not self.odd_classes():
            return 0
            
        lambdas = self.lambda_classes 

        if len(lambdas) == 0: #we do Hodge_reduction
            return Hodge_reduction(self.n_points,self.descendent_insertions,self.Chern_char)

        else: #else, we have to change the lambda classes by Chern characters

            end =len(lambdas)-1 #we apply induction on the lambda classes, starting by the biggest one
            l = lambdas[end]
            #NOTE:--------------------This can be moved to an auxiliar function------------------------
            #NOTE: also can put cache

            #we apply the formula the relates lambda classes and chern characters
            
            var = ['ch'+str(l) for l in range(1,l+1,2)] 
            HA = PolynomialRing(QQ,var) #polynomial ring of the chern characters
            PHA = PowerSeriesRing(HA, 't') #power series in one variable whose coefficients are polynomial in the chern characters
            ch =HA.gens()
            t = PHA.gens()

            p = 0
            for k in range(1,l+1,2): #exponent of the formula
                p+= factorial(k-1)*ch[int((k-1)/2)]*t[0]**(k)
            p = p.O(l+1)

            p_lambdas = p.exp() #power series of the formula
            dict_lambda =p_lambdas.dict()
            #-----------------------------------------------------------------------------------------

            #we replace the lambda class by it respected expression in term of the chern characters

            result = 0
            if l in dict_lambda: #NOTE: should not be needed, l should always be there, but just in case we check it

                lambda_l = dict_lambda[l].dict() #we replace the lambda class

                for key in lambda_l: #for each monomial of the expresion we apply recursion

                    coeff = lambda_l[key]

                    if type(key) == int:
                        key = (key,)

                    H_add = []
                    for j in range(len(key)): 
                        for jj in range(key[j]):
                            H_add.append(2*j+1)

                    Ins_new = descendent_GW_class_E(lambdas[:end],H_add+self.Chern_char,self.descendent_insertions) #the new insertion, now with a lambda class less. 
                    result += coeff*Ins_new.disconnected_invariant()

                return result
            else:
                return 0




#----------------------------might no me need old version--------------------------
    
    # def connected_invariant22(self):
    #     r"""
    #     Returns the connected invariant of self without Hodge classes, as a polynomial in the quasimodular forms G2, G4 and G6.

    #     """

    #     n = self.n_points
    #     if n == 1:
    #         return self.disconnected_invariant()
    #     else:
    #         signs = []
    #         desc_list = self.descendent_insertions
    #         lambdas = self.lambda_classes
    #         for i in range(n):
    #             if desc_list[i][1] == alpha or desc_list[i][1] == beta:
    #                 signs.append((i,1))
    #             else:
    #                 signs.append((i,0))
    #         partitions = SetPartitions(n).list()[1:]
    #         result = 0
    #         for part in partitions:
    #             copy_signs = [copy(l) for l in signs]
    #             inv = 1
    #             coeff = 1
    #             for subset in part:
    #                 New_descent_insertion = []
    #                 exp = 0
    #                 for i in subset:
    #                     New_descent_insertion.append(self.descendent_insertions[i-1])
    #                     #NOTE: one should only take care of the sign if the class is alpha or beta
    #                     if desc_list[i-1][1] == alpha or desc_list[i-1][1] == beta:
    #                         j = 0
    #                         cond = True
    #                         while j < len(copy_signs) and cond:#NOTE: this can be done more beautiful
    #                             if copy_signs[j][0]== i-1:
    #                                 cond = False
    #                             else:
    #                                 exp += copy_signs[j][1]
    #                                 j+=1
    #                         copy_signs = copy_signs[:j]+copy_signs[j+1:]
    #                 coeff = coeff*(-1)**(exp)
    #                 new_insertion = descendent_GW_class_E([],[],New_descent_insertion)
    #                 inv = inv*new_insertion.connected_invariant2()
    #             result += coeff * inv
    #         return self.disconnected_invariant() - result
    
#---------------------



    def connected_invariant2(self):
        r"""
        Returns the connected invariant of self without Hodge classes, as a polynomial in the quasimodular forms G2, G4 and G6.

        """

        n = self.n_points

        if not self.odd_classes(): # if the number of alpha classes is not equal to the number of beta classes the invariant is zero.
            return 0

        if n == 1:
            return self.disconnected_invariant()
        
        #apply string, divisor, or dilation equation if its possible 

        elif self.check_string():
            return self.string()
        elif self.check_dilation():
            return self.dilation()
        elif self.check_divisor():
            return self.divisor()

        else: #we move to disconnected invariants

            signs = [] #we need to keep track of the sign coming from odd classes
            desc_list = self.descendent_insertions

            for i in range(n):
                if desc_list[i][1] == alpha or desc_list[i][1] == beta:
                    signs.append((i,1))
                else:
                    signs.append((i,0))

            #we compute each term of the formula relating connected and disconnected invariants

            partitions = SetPartitions(n).list()[1:] #we forget about the trivial partition
            result = 0

            for part in partitions:

                copy_signs = [copy(l) for l in signs]
                inv = 1
                coeff = 1

                for subset in part: #for each subset we compute the invariant
                    New_descent_insertion = []
                    exp = 0
                    for i in subset:
                        New_descent_insertion.append(self.descendent_insertions[i-1])
                        #NOTE: one should only take care of the sign if the class is alpha or beta
                        if desc_list[i-1][1] == alpha or desc_list[i-1][1] == beta:
                            j = 0
                            cond = True
                            while j < len(copy_signs) and cond: #NOTE: this can be done more beautiful
                                if copy_signs[j][0]== i-1:
                                    cond = False
                                else:
                                    exp += copy_signs[j][1]
                                    j+=1
                            copy_signs = copy_signs[:j]+copy_signs[j+1:]

                    coeff = coeff*(-1)**(exp) #we construct the insertion and compute the invariant.
                    new_insertion = descendent_GW_class_E([],[],New_descent_insertion)
                    inv = inv*new_insertion.connected_invariant2()

                result += coeff * inv
            return self.disconnected_invariant() - result

    # ---------------------------------------------------------------



    def memoize_connected(function):
        r"""


        """
        memo = {}
        @wraps(function)
        def wrapper(*args):
            sign, new_GW_class = args[0].sort()
            key_desc = []
            for ev in new_GW_class.descendent_insertions:
                key_desc.append(tuple(ev))
            keys = (tuple(new_GW_class.lambda_classes),tuple(new_GW_class.Chern_char),tuple(key_desc))
            if keys in memo:
                rv = memo[keys]
                return sign*rv
            else: #we have never computed the invariant
                rv = function(new_GW_class)
                memo[keys] = rv
                return sign*rv
        return wrapper
    
    @memoize_connected
    def connected_invariant(self):
        r"""
        Returns the connected invariant of self when it has lambda classes (no chern characters), as a polynomial in the quasimodular forms G2, G4 and G6.

        EXAMPLE::

        sage: from admcycles.gromovwitten.descendent_invariants_E import descendent_GW_class_E,omega,alpha,beta
        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,omega],[1,1]])
        sage: I.connected_invariant()
        -10*G2^3 + 5/6*G2*G4 + 7/24*G6

        sage: I = descendent_GW_class_E([],[],[[0,omega],[0,1],[3,alpha],[1,1],[1,beta]])
        sage: I.connected_invariant()
        -48*G2^3 + 4*G2*G4 + 7/5*G6

        sage: I = descendent_GW_class_E([],[],[[0,omega],[1,omega],[3,alpha],[1,1],[1,beta]])
        sage: I.connected_invariant()
        2048/3*G2^5 - 256/9*G2^3*G4 - 320/3*G2*G4^2 - 2128/45*G2^2*G6 + 532/27*G4*G6

        sage: I = descendent_GW_class_E([],[],[[1,omega],[2,omega],[3,alpha],[1,1],[1,beta]])
        sage: I.connected_invariant()
        10240/3*G2^6 + 14720/9*G2^4*G4 - 5200/3*G2^2*G4^2 - 476/3*G2^3*G6 + 12500/27*G4^3 - 1295/27*G2*G4*G6 + 539/108*G6^2


        """

        if not self.odd_classes():
            return 0

        n = self.n_points
        if n == 1: #if n ==1 connected invariants are equal to the disconnected ones
            return self.disconnected_invariant()

        else: #if n!=1 we need to apply the formula that relates both types of invariants

            signs = [] # will keep track of signs while doing the partitions of the insertion
            desc_list = self.descendent_insertions
            lambdas = self.lambda_classes

            if len(lambdas) == 0: #no lambda classes, we can apply connected_invariant
                return self.connected_invariant2()

            for i in range(n): #we construct a list of the form (index, degree%2 of the class corresponding to the index)

                if desc_list[i][1] == alpha or desc_list[i][1] == beta:
                    signs.append((i,1))
                else:
                    signs.append((i,0))
            
            #we apply the formula

            partitions = SetPartitions(n).list()[1:] #first we take all non trivial partitions of {1,...,n} that indexed the first sum
            result = 0

            for part in partitions:
                copy_signs = [copy(l) for l in signs]

                lambda_part = []
                for j in range(len(lambdas)): #for each lambda, we have to compute all integer partitionsof the index of the class of the same length as the set partition. 
                    l = lambdas[j]
                    ord_part = IntegerVectors(l,len(part))
                    lambda_part.append([tuple(ordpart) for ordpart in ord_part])

                lambda_index = cartesian_product(lambda_part).list() #the cartesian product of the partitions of each lambda classes is the index of the second sum

                if len(lambda_index)==0: #if there is no partition possible it is zero
                    inv = 0

                for ll in lambda_index: 
                    inv = 1
                    coeff = 1
                    lambda_class = list(ll)

                    for s in range(len(part)):#for each subset of the partition, we create the new insertion and it's invariant

                        #we compute the lambda class of the new insertion corresponding to the current partition

                        lambda_ins = [] 
                        for lambda_comb in lambda_class:
                            if lambda_comb[s] > 0: #lambda 0 is 1
                                lambda_ins.append(lambda_comb[s])

                        #we creat the list of descendent insertions, computing the signs
                        subset = part[s]
                        New_descent_insertion = []
                        exp = 0 #exponent of (-1) that will determine the signs

                        for i in subset:
                            New_descent_insertion.append(self.descendent_insertions[i-1])

                            #computation of the sign coming from the movement of the insertions along the partition
                            j = 0
                            cond = True
                            while j < len(copy_signs) and cond:
                                if copy_signs[j][0]== i-1:
                                    cond = False
                                else:
                                    exp += copy_signs[j][1]
                                    j+=1
                            copy_signs = copy_signs[:j]+copy_signs[j+1:]

                        coeff = coeff*(-1)**(exp)

                        #we create the new insertion and compute the invariant

                        if len(lambdas) == 0:
                            new_insertion = descendent_GW_class_E([],[],New_descent_insertion)
                            inv = inv*new_insertion.connected_invariant2()

                        else:
                            new_insertion = descendent_GW_class_E(lambda_ins,[],New_descent_insertion)
                            inv = inv*new_insertion.connected_invariant()

                    result += coeff * inv
            return self.disconnected_invariant() - result


#-------------------------CHECK THIS NEW WAY OF COMPUTING CONNECTED INVARIANTS-------------
# it is not check yet. The idea is first move to stationary invariants in the connected frame and then move to disconnected invariants.
# At first sight the speed its the same. However, once we have implemented the divisor equation, this formula should be faster. The reason why 
# is because now we can apply the divisor equation before moving to the disconnected setting. 




    def connected_invariant3(self):

        lambdas = self.lambda_classes
        Hodge_char = self.Chern_char
        K = self.descendent_insertions
        n = len(K)

        if len(lambdas)>0 or len(Hodge_char)>0:
            return self.connected_invariant()
        else:

    
            coeff , KK = ord_ins(K)
            ones = []
            alphas = []
            betas = []
            omegas = []
            
            for k in KK: # need to do a sum indexed in the partitions of the set {1,...,n} such that the product of the evaluation classes of each subset of the partition is omega
                if k[1] == 1:
                    ones.append(tuple(k))
                elif k[1] == alpha:
                    alphas.append(tuple(k))
                elif k[1] == beta:
                    betas.append(tuple(k))
                else:
                    omegas.append(tuple(k))
            
            if len(alphas)!=len(betas): # if the number of alphas classes is different to the nummber of beta classes no partition is valid so the formula is zero
                return 0
            
            else:
            
                result = 0
                S = SymmetricGroup(len(alphas)).list() #first we compute all the possible subsets of the form {tau_k(alpha),tau_l(beta)}
            
                for s in S: 

                    coeff1 = s.sign()*(-1)**(int(len(alphas)*(len(alphas)-1)/2))
                    comb = [[copy(i)] for i in omegas] #list of subsets of the partition
                    s_dict = s.dict()

                    for key in s_dict:
                        comb.append([alphas[key-1],betas[s_dict[key]-1]]) #we add to the list of partition the subsets with the alpha and beta classes
                    
                    M = FiniteSetMaps(len(ones), len(comb)) # a map from ones to comb will represent how we distribute the 1 classes along the partition
                    
                    for m in M:

                        comb2 = [copy(i) for i in comb]

                        for i in range(len(ones)):
                            im = m[i]
                            comb2[im]= comb2[im]+[ones[i]] #we add the class to the respective subset of the partition
                        new_K = [] #the respective stationary invariant to be computed

                        comb_coeff= 1
                        for prod in comb2: 

                            l = 1
                            sum_k = 0
                            for desc in prod:
                                l += desc[0]-1
                                sum_k+= desc[0]
                                comb_coeff = Rational((1,factorial(desc[0])))* comb_coeff

                            comb_coeff = comb_coeff* factorial(sum_k) #coeffitient of the formula without the sign
                            sta_inv =[l, omega] #new descendent insertion 
                            new_K.append(sta_inv) #we add the descendent insertion to the stationary invariant
                        
                        descendents = []
                        
                        for t in range(len(new_K)):
                            tau = new_K[t]
                            desc_class = descendent_insertion(tau[1],formal_psi_class = [i,tau[0]])
                            descendents.append(desc_class)

                        new_class = descendent_GW_class_E([],[],descendents)
                        result += coeff*coeff1*comb_coeff*new_class.connected_invariant() #NOTE need yet the sign and the combinatorial number
                return result

def check_conjecture_lambda(g):
    r"""
    Returns whether the conjecture on <\lambda_{g-1}\tau_{g-1}(omega)> holds.

    INPUT:

    g : integer
        Integer representing the genus.

    EXAMPLE::

    sage: from admcycles.gromovwitten import  check_conjecture_lambda
    sage: check_conjecture_lambda(1)
    True
    sage: check_conjecture_lambda(2)
    True
    sage: check_conjecture_lambda(3)
    True
    """

    if g == 1:
        I = descendent_GW_class_E([],[],[[0,omega]])
        return I.connected_invariant() == factorial(g)/2**(g-1)*2/factorial(2*g)*G_poly(2*g)

    I = descendent_GW_class_E([g-1],[],[[g-1,omega]])
    return I.connected_invariant() == factorial(g)/2**(g-1)*2/factorial(2*g)*G_poly(2*g)



