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
from itertools import*
import time
#from sage.matrix.matrix1 import*
#from sage.matrix.matrix0 import*
from functools import wraps
from sage.combinat.subset import*


R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]

#NOTE: NEED CACHE FOR THETA

def Build_Theta_rec(trunc,m, method = 'recursive'):
    r"""
    Returns the Taylor expansion of theta whose coefficients are given as polynomials in G2, G4 and G6.
    The expansion is truncated by O(trunc).

    INPUT:

    trunc : integer 
        Integer trunc is the power of the truncation of the power expansion.

    m : integer
        Number of variables of the power series ring that theta will lie, despite theta be in one variable.
        
    method : string
        String denoting the method of computing the power expansion. 
    
    """
    R = PolynomialRing(QQ,['G2','G4','G6'])
    S=PowerSeriesRing(R,m,"z")
    z=S.gens()
    if method == 'recursive':
        B2=bernoulli(2)
        B4=bernoulli(4)
        B6=bernoulli(6)
        theta2 = z[0]
        theta2 = theta2.O(trunc)
        theta2 = theta2.quo_rem(z[0])[0]
        H_n = -G2/(6*B2)
        theta2 = theta2 + H_n*z[0]**(2)
        for k in range(4,trunc-1,2):
                H_n=(8*(((-4/B2*G2)**2-(-8/B4*G4))/12*(-B2/4)*H_n.derivative(G2)+(-4/B2*G2*(-8/B4*G4)-(-12/B6*G6))/3*(-B4/8)*H_n.derivative(G4)+(-4/B2*G2*(-12/B6*G6)-(-8/B4*G4)**2)/2*(-B6/12)*H_n.derivative(G6))-4/B2*G2*H_n)/(4*k*(k+1))
                theta2 = theta2 + H_n*z[0]**(k)
    else:
        exponent = G2*z[0]**2/2
        exponent = exponent.O(trunc-1)

        for k in range(3,trunc,2):
            exponent = exponent + G(k)*z[0]**k/factorial(k) #we repeat some computations every time we use G
        exponent = (-2)* exponent
        theta2 = exponent.exp()
        
    theta = z[0]*theta2
    return [theta, theta2]


def memoize(function):
    r"""

    Function for keeping a cache of point_correlation_function2.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        keys = args[0]
        if keys in memo:
            if memo[keys].prec()>args[1]:#we have already compute F_n with enough degree
                return memo[keys]
            else: #we have computed F_n before, but we didn't compute it with enough degree
                rv = function(*args)
                memo[keys]=rv
                return rv
        else: #we have never computed F_n yet
            rv = function(*args)
            memo[keys] = rv
            return rv
    return wrapper
#NOTE: error in case n = 5, t = 3. I think it's because it does not satisfies the minimum value of t
@memoize
def recursive_correlation_function(n,t):
    r"""
    Returns the n point correlation function truncated by t+1 and multiplied by the product of the n variables. The method for computing it is the recursive formula.

    INPUT:

    n : integer 
        Integer defining the n point correlation function

    t : integer 
        Integer that gives the truncation of the power expasion of the n-point correlation function.
        
    """
    R = PolynomialRing(QQ,['G2','G4','G6']) #ring of polynomials whose variable are the Quasi Modular forms G2, G4 and G6.

    if n == 1: #the case n = 1 has to be done appart since the ring of polynomials in one variable works differently as the one in several in SageMath

        T= PowerSeriesRing(R,n+1,"Z") #Power series ring where F_n will lie
        S=PowerSeriesRing(R,n+1,"z") #Power series ring where theta will lie
        z = S.gens()
        Z = T.gens()

        theta,theta2 = Build_Theta_rec(t+1,n+1)
        result = theta2**(-1)
        phi = S.hom([Z[0],Z[0]],T) #morphism that changes the variables from S to T

        return phi(result)

    else:

        T= PowerSeriesRing(R,n,"Z") #Power series ring where F_n will lie
        Z = T.gens()
        S=PowerSeriesRing(R,n,"z") #Power series ring where theta will lie
        z = S.gens()

        #commputation of theta, its derivatives and the previous point correlations function

        theta,theta2 = Build_Theta_rec(t+3,n) #NOTE: check if the truncation is the minimun one
        list_F = [] 
        check_list = []
        derivatives = []

        for i in range(n-1,-1,-1):
            derivatives = [theta.derivative(z[0],i+1)]+derivatives #computation of the derivatives of theta

            if i+1 < n: 
                t_new = t+3-n+i
                F_I = recursive_correlation_function(i+1,t_new).O(t_new+1) #recursion: we compute the previous point correlation functions
                list_F = [F_I]+list_F
                check_list = [[i+1,t_new,F_I.prec()]]+check_list
        
        derivatives = [theta]+derivatives

        #now compute the formula. First, the term related to F_0

        image = [Z[i] for i in range(0,n)]
        image[0] = sum(image[:n])
        phi = S.hom(image,T)
        theta_0 = phi(theta2**(-1)) #In the formula, this is the coefficient of F_n
        index = Subsets(Z[:n])
        image[0] = 0
        phi = S.hom(image,T)
        result = (-1)**(n-1)*phi(derivatives[n]).polynomial()*prod(Z[:n]) # F_0 term

        #Now we do the sum, indexed on the proper subsets of {1,...,n}
        #NOTE: paralelize the sum and check which part consume more time

        for subset in index:

            if len(subset)>0 and len(subset)<n:

                #we need to evaluate each term on the variables of the subset

                image[0] = sum(subset)
                phi2 = S.hom(image,T) #evaluation morphism for theta
                theta_der = phi2(derivatives[n-len(subset)]) 
                F_I = list_F[len(subset)-1]
                TT = F_I.parent()
                ZZ = TT.gens()

                if len(subset)==1:
                    image3 = list(subset)+[Z[0]]

                else:
                    image3 = list(subset)

                phi3 = TT.hom(image3,T) #evaluation morphism for point correlation function
                coeff = 1

                for p in Z[:n]:
                    if (p in subset) == False:
                        coeff = coeff*p

                F_I_subs = phi3(F_I) #evaluation of the n pooint correlation function

                #do the sum of the current term

                term = (-1)**(n-1-len(subset))*coeff*F_I_subs*theta_der 
                result += term

        result = theta_0*result
        result = result.quo_rem(sum(Z[:n])) #we have to divide by the product of the variables 
        return result[0]

#-----------------------------NOt working, it was the first try-----------------------------------


def deg_monom(t,n):
    R = PolynomialRing(QQ,['G2','G4','G6'])
    monom = []
    T= PowerSeriesRing(R,n,"Z")
    Z = T.gens()
    list_monom = []
    all_possibilities =  combinations_with_replacement(Z,t)
    for i in all_possibilities:
        list_monom.append(prod(i))
    return list_monom



def recursive_correlation_function2(n,t):
    t0 = time.time()
    R = PolynomialRing(QQ,['G2','G4','G6'])
    if n == 1:
        T= PowerSeriesRing(R,n+1,"Z")
        S=PowerSeriesRing(R,n+1,"z")
        z = S.gens()
        Z = T.gens()
        theta,theta2 = Build_Theta_rec(t+1,n+1)
        result = theta2**(-1)
        coeff_dict = result.dict()
        coeff = 0
        if (t,0) in coeff_dict:
            coeff = coeff_dict[(t,0)]*z[0]**t
        return result
    else:
        T= PowerSeriesRing(R,n,"Z")
        Z = T.gens()
        S=PowerSeriesRing(R,n,"z")
        z = S.gens()

        theta,theta2 = Build_Theta_rec(t+3,n)
        list_F = []
        check_list = []
        derivatives = []
        for i in range(n-1,-1,-1):
            derivatives = [theta.derivative(z[0],i+1)]+derivatives
            if i+1 < n:
                t_new = t+3-n+i

                F_I = recursive_correlation_function2(i+1,t_new).O(t_new+1)
                list_F = [F_I]+list_F
                check_list = [[i+1,t_new,F_I.prec()]]+check_list

        derivatives = [theta]+derivatives
        image = [Z[i] for i in range(0,n)]
        image[0] = sum(image[:n])
        phi = S.hom(image,T)
        theta_0 = phi(theta2**(-1))
        index = Subsets(Z[:n])
        image[0] = 0
        phi = S.hom(image,T)
        first_term = (-1)**(n-1)*phi(derivatives[n]).polynomial()*prod(Z[:n]) #NOTE: erased prec,keep only desired term
        list_monom = deg_monom(t+1,n)
        result = 0
        first_term_dict = first_term.dict()
        for monom in list_monom:
            deg = list(monom.dict().keys())[0]
            if deg in first_term_dict:
                result += monom*first_term_dict[deg]

        for subset in index:
            if len(subset)>0 and len(subset)<n:

                image[0] = sum(subset)
                phi2 = S.hom(image,T)
                theta_der = phi2(derivatives[n-len(subset)])

                F_I = list_F[len(subset)-1]
                TT = F_I.parent()
                ZZ = TT.gens()
                if len(subset)==1:
                    image3 = list(subset)+[Z[0]]
                else:
                    image3 = list(subset)
                phi3 = TT.hom(image3,T)
                coeff = 1
                for p in Z[:n]:
                    if (p in subset) == False:
                        coeff = coeff*p

                F_I_subs = phi3(F_I)

                term = (-1)**(n-1-len(subset))*theta_0*coeff*F_I_subs*theta_der
                term_dict = term.dict()
                for monom in list_monom:
                    deg = list(monom.dict().keys())[0]
                    if deg in term_dict:
                        result += monom*term_dict[deg]

        result = result.quo_rem(sum(Z[:n]))

        return result[0]



