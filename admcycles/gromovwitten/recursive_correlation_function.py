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
#from sage.matrix.matrix1 import*
#from sage.matrix.matrix0 import*
from functools import*
from sage.combinat.subset import*


R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]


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
            exponent = exponent + G(k)*z[0]**k/factorial(k) #we repeat some computations every time we use G
        exponent = (-2)* exponent
        theta2 = exponent.exp()
        
    theta = z[0]*theta2
    return [theta, theta2]


def recursive_correlation_function(n,t):
    if n == 0:
        return 1
    else:
        R = PolynomialRing(QQ,['G2','G4','G6'])
        if n ==1:
            T= PowerSeriesRing(R,n+1,"Z")
            S=PowerSeriesRing(R,n+1,"z")
            z = S.gens()
            Z = T.gens()
            theta,theta2 = Build_Theta_rec(t,n+1)
            
        else: 
            T= PowerSeriesRing(R,n,"Z")
            Z = T.gens()
            S=PowerSeriesRing(R,n,"z")
            z = S.gens()
            theta,theta2 = Build_Theta_rec(t,n)
        

        list_F = []
        derivatives = []
        for i in range(n):
            derivatives.append(theta.derivative(z[0],i))
            list_F.append(recursive_correlation_function(i,t))
        if n ==1:
            image = [Z[i] for i in range(0,n)]+[Z[0]]
        else:
            image = [Z[i] for i in range(0,n)]
        image[0] = sum(image)
        phi = S.hom(image,T)
        theta_0 = phi(theta2)
        index = Subsets(Z[:n])
        result = -1

        for subset in index:
            if len(subset)>0 and len(subset)<n:
                image[0] = sum(subset)
                phi2 = S.hom(image,T)
                theta_der = phi2(derivatives[n-len(subset)])
                F_I = list_F[len(subset)]
                TT = F_I.parent()
                ZZ = TT.gens()
                if len(subset)==1:
                    image3 = list(subset)+[Z[0]]
                else:
                    image3 = list(subset)
                phi3 = TT.hom(image3,T)

                F_I_subs = phi3(F_I)
                result += (-1)**(n-1-len(subset))*prod(subset)*F_I_subs*theta_der
        result = theta_0*result
        return result
       
print(recursive_correlation_function(1,6))
print(recursive_correlation_function(2,6))
print(recursive_correlation_function(3,6))
print(recursive_correlation_function(4,6))

hola

        

