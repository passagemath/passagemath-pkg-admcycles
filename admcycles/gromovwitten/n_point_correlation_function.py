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

from sage.arith.misc import* # bernulli
from sage.misc.functional import* #is_odd
from sage.functions.other import* #floor
from sage.groups.perm_gps.permgroup_named import* #symmetric group 
from sage.combinat.permutation import* #Permutation 
from sage.rings.fraction_field import* 
from sage.rings.fraction_field_element import*
from sage.rings.morphism import* 
from sage.matrix.constructor import* 
from sage.matrix.matrix2 import* 
from sage.calculus.var import* #variables
from functools import wraps
from itertools import*
from sage.combinat.subset import*


R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]



def G(k):
    r"""
    Returns the quasimodular form G_k as a polynomial on G2, G4 and G6.

    INPUT:

    k : integer 
        Integer k index of the quasimodular form G_k
        
    """
    if is_odd(k) or k<=0:
        return 0
    if k==2:
        return G2
    if k==4:
        return G4
    if k==6:
        return G6
    n=int(k/2)
    return Rational(( factorial(2*n-2), (n-3)*(2*n+1) ))*6*sum( Rational((1,factorial(2*p-2)*factorial(2*(n-p)-2) ))*G(2*p)*G(2*(n-p)) for p in range(2,n-1))



def Build_Theta(trunc,m, method = 'recursive'):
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
    
    EXAMPLES::
    
        sage: from admcycles.gromovwitten import Build_Theta
        sage: Build_Theta(5,3)
        [z0 + (-G2)*z0^3 + O(z0, z1, z2)^5, 1 + (-G2)*z0^2 + O(z0, z1, z2)^4]
    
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
            exponent = exponent + G(k)*z[0]**k/factorial(k)
        exponent = (-2)* exponent
        theta2 = exponent.exp()
        
    theta = z[0]*theta2
    return [theta, theta2]
    


def listperm(l):

    r"""
    Returns the list of permutation of S_l.

    INPUT: 

    l: integer 
    """

    G = SymmetricGroup(l)
    Glist=list(G)
    Perm = []
    for sigma in Glist:
        perm = Permutation(sigma)
        Perm.append(perm)
    return Perm


def memoize(function):
    r"""

    Function for keeping a cache of det_point_correlation_function.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        keys = args[0]
        if keys in memo:
            if memo[keys].prec()>args[1]:#we have already computed F_n with enough degree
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

@memoize
def det_point_correlation_function(n,t,method_theta='recursive'):

    r"""
    Returns the n point correlation function truncated at degree t+1. The computation is done using the non-recursive formula.


    INPUT:

    n : integer 
        Integer defining the n point correlation function.
        
    t : integer 
        Integer that gives the truncation of the power expasion.
        
    method_theta : string
        String denoting the method of computing the power expansion of theta. 

    EXAMPLES::
    
        sage: from admcycles.gromovwitten import det_point_correlation_function
        sage: det_point_correlation_function(2,5)
        1 + G2*Z0^2 + G2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z0^4 + (-G2^2 + 5/6*G4)*Z0^2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z1^4 + O(Z0, Z1)^5


    """

    T= PowerSeriesRing(R,n,"Z")
    FT = T.fraction_field()
    S=PowerSeriesRing(R,n,"z")
    z = S.gens()
    Z = T.gens()
    FZ = FT.gens()

    #Now we compute theta

    thetas = Build_Theta(t+1,n,method = method_theta)
    theta = thetas[0]
    theta2 = thetas[1]

    ##NOTE: I am relatively sure that things like PowerSeriesRing are UniqueRepresentation, i.e. if you create a version of this ring in the function Theta(..),
    ##build an element and return it to the current function, this element will naturally live in the version of the PowerSeriesRing that you created here



    Perm = listperm(n)

    Listvar= list(Z)
    Permvar = []
    for sigma in Perm:
        Permvar.append(sigma.action(Listvar)) #Permvar will be the list of all permutation of the variable required in the formula (3.1) of [1]


    linpoly = [Z[0]]
    factor1 = Z[0]
    for i in range(1,n):
        p = linpoly[i-1]+Z[i]
        factor1 = factor1*p # factor1 will be the multiplication z0*(z0+z1)*....*(z0+...+zn)
        linpoly.append(p) #linpoly is the list of linear polynomials of the form z0,z0+z1,...,z0+...+zn that we will used in the formula (3.1) of [1]
                          # this loop might be moved to earn time of computation

    #Now we compute the denominator of the first term of the expression (3.1) of [1]

    dem2 = 1
    image = [Z[0] for i in range(0,n)]
    for p in linpoly:
        image[0]=p
        phi = S.hom(image,T)
        dem2 = dem2*phi(theta2) # NOTE: try to  compute this directly as phi(theta2**(-1))

    #Now we compute the numerator of the expression (3.1) of [1], first building the matrix and then taking determinants

    M=[]
    derivatives = [theta] #the list of derivatives that we will use in some terms of the matrix
    for i in range(n):
        derivatives.append(theta.derivative(z[0],i+1)) #NOTE: again, this loop might be moved inside other loop
    term = derivatives[0]

    # contruction of the matrix

    for j in range(n):

        row = []
        for i in range(n):

            if j == n-1:
                image[0]=0
                phi = S.hom(image,T)
                term = derivatives[j-i+1]/factorial(j-i+1)
                row.append(phi(term))

            else:
                if j+1<i:
                    term = 0
                    row.append(0)

                else:
                    term = derivatives[j-i+1]
                    image[0]=linpoly[n-j-2]
                    phi = S.hom(image,T)
                    term = phi(term)/factorial(j-i+1)
                    row.append(term)

        M.append(row)

    mat = matrix(M)
    num = mat.determinant()

    Fterm = num/dem2 
    Fterm = make_element(FT, Fterm, factor1) #this is the first summand of the expression (3.1) of [1]

    #Now we have to compute the sum over the permutations of the expression(3.1) of [1]. This is the part where the programme spends most of the time. 

    F=0
    for varperm in Permvar:
        Phiperm =  FT.hom(varperm,FT)
        F = Phiperm(Fterm) + F


    # We have computed F, but as an element of the fractioln field FT. We need to find its expression as an element of 1/(z0*...*zn)R[z0,...,zn]
    # To do so, we compute the common factor between the denominator and the numerator of F_n. This can be done in a simpler way.

    Fnum = F.numerator()


    linpoly2 = linpoly[1:]
    factor = prod(linpoly2)
    productZ = prod(Z)
    commonfactor = productZ**(factorial(n-1)-1)

    for varperm in Permvar:
         Phiperm =  FT.hom(varperm,FT)
         commonfactor  = commonfactor * Phiperm(factor)

    Fnumdiv = Fnum.quo_rem(commonfactor)
    FNew = Fnumdiv[0]
    return FNew





def memoize2(function):
    r"""

    Function for keeping a cache of point_correlation_function2.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        keys = args[0]
        if keys in memo:
            if memo[keys].prec()>args[1]: #we have already compute F_n with enough degree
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
#NOTE: The truncation is not computed properly
@memoize2
def recursive_correlation_function(n,t): 
    r"""
    Returns the n point correlation function truncated by t+1 and multiplied by the product of the n variables. The method for computing it is the recursive formula.

    INPUT:

    n : integer 
        Integer defining the n point correlation function

    t : integer 
        Integer that gives the truncation of the power expasion of the n-point correlation function.
        
    EXAMPLE::

    sage: from admcycles.gromovwitten import recursive_correlation_function
    sage: recursive_correlation_function(2,5)
    1 + G2*Z0^2 + G2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z0^4 + (-G2^2 + 5/6*G4)*Z0^2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z1^4 + O(Z0, Z1)^6
    

    """
    R = PolynomialRing(QQ,['G2','G4','G6']) #ring of polynomials whose variable are the Quasi Modular forms G2, G4 and G6.

    if n == 1: #the case n = 1 has to be done appart since the ring of polynomials in one variable works differently as the one in several in SageMath

        T= PowerSeriesRing(R,n+1,"Z") #Power series ring where F_n will lie
        S=PowerSeriesRing(R,n+1,"z") #Power series ring where theta will lie
        z = S.gens()
        Z = T.gens()

        theta,theta2 = Build_Theta(t+1,n+1)
        result = theta2**(-1)
        phi = S.hom([Z[0],Z[0]],T) #morphism that changes the variables from S to T

        return phi(result)

    else:

        T= PowerSeriesRing(R,n,"Z") #Power series ring where F_n will lie
        Z = T.gens()
        S=PowerSeriesRing(R,n,"z") #Power series ring where theta will lie
        z = S.gens()

        #commputation of theta, its derivatives and the previous point correlations function

        theta,theta2 = Build_Theta(t+3,n) #NOTE: check if the truncation is the minimun one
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
        #NOTE: Try to improve the speed of this sum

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

                phi3 = TT.hom(image3,T) #evaluation morphism for the n point correlation function
                coeff = 1

                for p in Z[:n]:
                    if (p in subset) == False:
                        coeff = coeff*p
                if F_I.truncate() == 1+0*ZZ[0]:
                    F_I_subs = 1 + 0*Z[0]
                    F_I_subs = F_I_subs.O(1)
                else:
                    F_I_subs = phi3(F_I) #evaluation of the n point correlation function

                #do the sum of the current term

                term = (-1)**(n-1-len(subset))*coeff*F_I_subs*theta_der 
                result += term

        result = theta_0*result
        result = result.quo_rem(sum(Z[:n])) #we have to divide by the product of the variables 
        return result[0]




def memoize3(function):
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

@memoize3
def point_correlation_function(n,t,method = None):
    r"""
    Returns the n-point correlation function F_n multiplied by z1*...*zn as an element in Q[G2,G4,G6][[z1,...,zn]].

    INPUT:

    n : integer 
        Integer defining the n point correlation function.

    t : integer 
        Integer that gives the truncation of the power expasion of the n-point correlation function.
    
    method : NoneType
             NoneType object that if is not specified, it computes F_n using the recursive formula. If it is specified
             it computes F_n via the determinal formula.

    EXAMPLE::

        sage: from admcycles.gromovwitten import point_correlation_function
        sage: point_correlation_function(2,5)
        1 + G2*Z0^2 + G2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z0^4 + (-G2^2 + 5/6*G4)*Z0^2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z1^4 + O(Z0, Z1)^6
        sage: point_correlation_function(2,5,'det')
        1 + G2*Z0^2 + G2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z0^4 + (-G2^2 + 5/6*G4)*Z0^2*Z1^2 + (1/2*G2^2 + 1/12*G4)*Z1^4 + O(Z0, Z1)^6

        
    """

    if method != None or n == 1:
        return det_point_correlation_function(n,t)
        
    else:
        return recursive_correlation_function(n,t)















