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
import admcycles.diffstrata.generalisedstratum
from admcycles.diffstrata.sig import Signature
from admcycles.diffstrata.klevelgraph import KLevelGraph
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
#from sage.matrix.matrix1 import*
#from sage.matrix.matrix0 import*
from functools import wraps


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
        
    EXAMPLES::

        sage: G(12)
        1209600/13*G4^3 + 12600/13*G6^2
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

        sage: Build_Theta(5,3)
        [z0 + (-G2)*z0^3 + (1/2*G2^2 - 1/12*G4)*z0^5 + (-1/6*G2^3 + 1/12*G2*G4 - 1/360*G6)*z0^7 + (1/24*G2^4 - 1/24*G2^2*G4 - 5/2016*G4^2 + 1/360*G2*G6)*z0^9 + (-1/120*G2^5 + 1/72*G2^3*G4 + 5/2016*G2*G4^2 - 1/720*G2^2*G6 - 1/47520*G4*G6)*z0^11 + O(z0, z1, z2)^12, 1 + (-G2)*z0^2 + (1/2*G2^2 - 1/12*G4)*z0^4 + (-1/6*G2^3 + 1/12*G2*G4 - 1/360*G6)*z0^6 + (1/24*G2^4 - 1/24*G2^2*G4 - 5/2016*G4^2 + 1/360*G2*G6)*z0^8 + (-1/120*G2^5 + 1/72*G2^3*G4 + 5/2016*G2*G4^2 - 1/720*G2^2*G6 - 1/47520*G4*G6)*z0^10 + O(z0, z1, z2)^11]
        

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
        print("method 2")
        exponent = G2*z[0]**2/2
        exponent = exponent.O(trunc-1)

        for k in range(3,trunc,2):
            exponent = exponent + G(k)*z[0]**k/factorial(k) #we repeat some computations every time we use G
        exponent = (-2)* exponent
        theta2 = exponent.exp()
        
    theta = z[0]*theta2
    print(theta)
    return [theta, theta2]
    


def listperm(l):

    r"""
    Returns the list of permutation of S_l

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

    Function for keeping a cache of point_correlation_function.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        keys = args[0]
        if keys in memo:
            if memo[keys].prec()>sum(args[1])+2*args[0]:#we have already compute F_n with enough degree
                print("we have used cache")
                return memo[keys]
            else: #we have computed F_n before, but we didn't compute it with enough degree
                print("we have F_n, but not enough degree")
                rv = function(*args)
                memo[keys]=rv
                return rv
        else: #we have never computed F_n yet
            print("first time with n")
            rv = function(*args)
            print("new function",type(rv),rv)
            memo[keys] = rv
            return rv
    print(wrapper)
    return wrapper

@memoize
def point_correlation_function(n,K,t=2,method_theta='recursive'):

    r"""
    Returns the n point correlation function truncated. This truncation, if it's not specified by t, is computed to be the lowest required to compute the invariant K.


    INPUT:

    n : integer 
        Integer defining the n point correlation function

    K : list
        List of integers [k_1,...,k_n] representing the stationary invariant 
        
    t : integer 
        Integer that gives the truncation of the power expasion of theta.
        
    method_theta : string
        String denoting the method of computing the power expansion of theta. 
        
    EXAMPLES::

        sage: 

    """

    T= PowerSeriesRing(R,n,"Z")
    FT = T.fraction_field()
    S=PowerSeriesRing(R,n,"z")
    print(T,FT)

    z = S.gens()
    Z = T.gens()
    FZ = FT.gens()

    trunc = max(n,sum(K)+2+2*n,t)         #trunc takes the maximun betwee the given trunctation and the lower truncation possible.

    #Now we compute theta

    thetas = Build_Theta(trunc,n,method = method_theta)
    theta = thetas[0]
    theta2 = thetas[1]
    
    print("Theta has been computed")

    ##Note: I am relatively sure that things like PowerSeriesRing are UniqueRepresentation, i.e. if you create a version of this ring in the function Theta(..),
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
        dem2 = dem2*phi(theta2)

    print("The denominator has been computed")

    #Now we compute the numerator of the expression (3.1) of [1], first building the matrix and then taking determinants

    M=[]
    derivatives = [theta] #the list of derivatives that we will used in some terms of the matrix
    for i in range(n):
        derivatives.append(theta.derivative(z[0],i+1)) #again, this loop might be moved inside other loop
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

    print("The numerator has been computed")

    Fterm = num/dem2
    Fterm = make_element(FT, Fterm, factor1) #this is the first summand of the expression (3.1) of [1]

    #Now we have to compute the sum over the permutations of the expression(3.1) of [1]. This is the part where the programme spends most of the time. 

    F=0

    for varperm in Permvar:
        Phiperm =  FT.hom(varperm,FT)
        F = Phiperm(Fterm)+ F


    print("F_n has been computed")

    # We have computed F, but as an element of the fractioln field FT. We need to find its expression as an element of 1/(z0*...*zn)R[z0,...,zn]
    # To do so, we compute the common factor between the denominator and the numerator of F_n. This can be done in a simpler way.

    Fnum = F.numerator()
    Fdem = F.denominator()


    linpoly2 = linpoly[1:]
    factor = prod(linpoly2)
    productZ = prod(Z)
    commonfactor = productZ**(factorial(n-1)-1)

    for varperm in Permvar:
         Phiperm =  FT.hom(varperm,FT)
         commonfactor  = commonfactor * Phiperm(factor)

    Fnumdiv = Fnum.quo_rem(commonfactor)
    print("Fnumdiv",Fnumdiv[1])
    FNew = Fnumdiv[0]
    print(FNew)
    return FNew














