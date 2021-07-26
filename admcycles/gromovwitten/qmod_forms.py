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
#from sage.matrix.matrix1 import*
#from sage.matrix.matrix0 import*
from functools import wraps



R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]

S = PowerSeriesRing(QQ,1,"q")
Q = S.gens()
q = Q[0]


def sigma(k,n):
    result = 0 
    for d in range(1,n+1):
        if n%d == 0:
            result += d**(k-1)
    return result

def G(k,h):
    S = PowerSeriesRing(QQ,1,"q")
    Q = S.gens()
    q = Q[0]
    result =0* q.O(h+1)
    result += -bernoulli(k)/(2*k)+0*q
    for i in range(1,h+1):
        result += sigma(k,i)*q**i
    return result.O(h+1)


def coeff_series(h,p):
    R = PolynomialRing(QQ,'G2,G4,G6') 
    gens = R.gens()
    G2 = gens[0]
    G4 = gens[1]
    G6 = gens[2]

    S = PowerSeriesRing(QQ,1,"q")
    Q = S.gens()
    q = Q[0]  

    phi = R.hom([G(2,h),G(4,h),G(6,h)],S)
    
    new_p = phi(p)


    return new_p.dict()[h]

def coeff_series_delta(h,p):
    R = PolynomialRing(QQ,'G2,G4,G6') 
    gens = R.gens()
    G2 = gens[0]
    G4 = gens[1]
    G6 = gens[2]

    S = PowerSeriesRing(QQ,1,"q")
    Q = S.gens()
    q = Q[0]  
    phi = R.hom([G(2,h),G(4,h),G(6,h)],S)

    disc_form = Rational(1/1728)*((240*G(4,h+1))**3-(-504*G(6,h+1))**2)
    new_p = disc_form.quo_rem(q)[0].inverse()*phi(p)
    d = new_p.dict()

    if d == {}:
        return 0
    return new_p.dict()[h]

# print(G(2,10))
# print(G(2,0))

# print(coeff_series_delta(0,G2))
# hola
# print(coeff_series(10,G2**2))
# hola

# S = PolynomialRing(QQ,'q,r')
# qr = S.gens()
# q = qr[0]
# r = qr[1]

# def sigma(k,n):
#     result = 0 
#     for d in range(1,n+1):
#         if n%d == 0:
#             result += d**(k-1)
#     return result

# def G(k,h):
#     S = PolynomialRing(QQ,'q,r')
#     qr = S.gens()
#     q = qr[0]
#     r = qr[1]
#     result = -bernoulli(k)/(2*k)
#     for i in range(1,h+1):
#         result += sigma(k,i)*q**i
#     return result


# def coeff_series(h,p):
#     R = PolynomialRing(QQ,'G2,G4,G6') 
#     gens = R.gens()
#     G2 = gens[0]
#     G4 = gens[1]
#     G6 = gens[2]

#     S = PolynomialRing(QQ,'q,r')
#     qr = S.gens()
#     q = qr[0]
#     r = qr[1]    

#     phi = R.hom([G(2,h),G(4,h),G(6,h)],S)
    
#     new_p = phi(p)


#     return new_p.monomial_coefficient(q**h)

