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
from sage.arith.misc import* #for bernulli
from sage.misc.functional import* #for is_odd
from sage.functions.other import* #floor
from sage.rings.fraction_field import* 
from sage.rings.fraction_field_element import*
from sage.rings.morphism import* 
from sage.calculus.var import* #variables
from functools import wraps



R = PolynomialRing(QQ,'G2,G4,G6') #algebra of quasimodular forms with G2, G4, and G6 as generators
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]

R1 = PolynomialRing(QQ,'C2,C4,C6') #algebra of quasimodular forms with C2, C4, and C6 as generators
C = R1.gens()
C2 = C[0]
C4 = C[1]
C6 = C[2]

R2 = PolynomialRing(QQ,'E2,E4,E6') #algebra of quasimodular forms with E2, E4, and E6 as generators
E = R2.gens()
E2 = E[0]
E4 = E[1]
E6 = E[2]

RR = PolynomialRing(QQ,'G2,G4,G6,Delta_inv') #algebra 1/Delta Q[G2,G4,G6]
GG = RR.gens()
GG2 = GG[0]
GG4 = GG[1]
GG6 = GG[2]
Delta_G = GG[3]

RR1 = PolynomialRing(QQ,'C2,C4,C6,Delta_inv') #algebra 1/Delta Q[C2,C4,C6]
CC = RR1.gens()
CC2 = CC[0]
CC4 = CC[1]
CC6 = CC[2]
Delta_C = CC[3]

RR2 = PolynomialRing(QQ,'E2,E4,E6,Delta_inv') #algebra 1/Delta Q[E2,E4,E6]
EE = RR2.gens()
EE2 = EE[0]
EE4 = EE[1]
EE6 = EE[2]
Delta_E = EE[3]



def Diff2(poly):
    r"""
    Returns the element of R resulting from applying the differential operator q diff/diff(q) to poly. poly is assumed to lie in 
    the polynomial algebra Q[G2,G4,G6].

    INPUT:

    poly : element of the ring R.

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import Diff,G2,G4,G6,Delta
        sage: Diff(G2)
        -2*G2^2 + 5/6*G4
        sage: Diff(G2*G4*Delta+G6*Delta)
        14*G2^2*G4*Delta + 2435/42*G4^2*Delta + 127/10*G2*G6*Delta


    """

    R = PolynomialRing(QQ,'G2,G4,G6') 
    G = R.gens()
    G2 = G[0]
    G4 = G[1]
    G6 = G[2]

    #we construct the derivation corresponding to the differential operator

    Im1 = Rational(-1/(24*12))*(  (-24*G2)**2- (240*G4))
    Im2 = Rational(1/(240*3))*((-24*G2)*(240*G4) - (-504*G6))
    Im3 = Rational(1/(-504*2))* ((-24*G2)*(-504*G6) - (240*G4)**2 )
    image = [ Im1,Im2 , Im3]
    D = R.derivation(image) #this is the differential operators q \partial/\partial q

    return D(poly) 

def Diff(poly):
    r"""
    Returns the element of R resulting from applying the differential operator q diff/diff(q) to poly. poly is assumed to lie in 
    the algebra 1/Delta Q[G2,G4,G6].

    INPUT:

    poly : element of the ring RR.

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import Diff,G2,G4,G6,Delta
        sage: Diff(G2)
        -2*G2^2 + 5/6*G4
        sage: Diff(G2*G4*Delta+G6*Delta)
        14*G2^2*G4*Delta + 2435/42*G4^2*Delta + 127/10*G2*G6*Delta


    """

    R = PolynomialRing(QQ,'G2,G4,G6,Delta_inv') 
    G = R.gens()
    G2 = G[0]
    G4 = G[1]
    G6 = G[2]
    Delta = G[3]

    #we construct the derivation corresponding to the differential operator

    Im1 = Rational(-1/(24*12))*(  (-24*G2)**2- (240*G4))
    Im2 = Rational(1/(240*3))*((-24*G2)*(240*G4) - (-504*G6))
    Im3 = Rational(1/(-504*2))* ((-24*G2)*(-504*G6) - (240*G4)**2 )
    Im4 = 24*G2*Delta
    image = [ Im1,Im2 , Im3 , Im4]
    D = R.derivation(image) #this is the differential operators q \partial/\partial q

    return D(poly) 



def normalization(p, To):
    r"""
    Returns the change of variables of p to the variable settled by To.

    INPUT: 

    p : element of R, R1, R2, RR, RR1, or RR2
        element of the polynomial rings R, R1, R2, RR, RR1, or RR2.
    
    To : string
         string representing the variable we are changing to. 
          - If To = "G" we change p to G2, G4, and G6.
          - If To = "C" we change p to C2, C4, and C6.
          - If To = "E" we change p to E2, E4, and E6.
         If To is not one of the above, it returns p.
    
    """
    
    ring = p.parent()
    
    if type(p) == int:
        return p

    if ring == R or ring == RR:
        if To == 'E':
            return from_G_to_E(p)
        elif To == 'C':
            return from_G_to_C(p)
        else:
            return p

    elif ring == R1 or ring == RR1:
        if To == 'E':
            return from_C_to_E(p)
        elif To == 'G':
            return from_C_to_G(p)
        else:
            return p

    elif ring == R2 or ring == RR2:
        if To == 'C':
            return from_E_to_C(p)
        elif To == 'G':
            return from_E_to_G(p)
        else:
            return p



def from_G_to_E(p):
    r"""
    Returns the change of variables of p to E2, E4, and E6. I assumes p is in the variables G2, G4, and G6.
    """

    ring = p.parent()
    if len(ring.gens()) == 3:
        image = [-1/24*E2,1/240*E4,-1/504*E6]
        phi = R.hom(image,R2)
    elif len(ring.gens()) == 4:
        image = [-1/24*EE2,1/240*EE4,-1/504*EE6,Delta_E]
        phi = RR.hom(image,RR2)
    return phi(p)

def from_E_to_G(p):
    r"""
    Returns the change of variables of p to G2, G4, and G6. I assumes p is in the variables E2, E4, and E6.
    """

    ring = p.parent()
    if len(ring.gens()) == 3:
        image = [-24*G2,240*G4,-504*G6]
        phi = R2.hom(image,R)
    elif len(ring.gens()) == 4:
        image = [-24*GG2,240*GG4,-504*GG6,Delta_G]
        phi = RR2.hom(image,RR)
    return phi(p)

def from_G_to_C(p):
    r"""
    Returns the change of variables of p to C2, C4, and C6. I assumes p is in the variables G2, G4, and G6.
    """

    ring = p.parent()
    if len(ring.gens()) == 3:
        image = [C2,factorial(4)/2*C4,factorial(6)/2*C6]
        phi = R.hom(image,R1)
    elif len(ring.gens()) == 4:
        image = [CC2,factorial(4)/2*CC4,factorial(6)/2*CC6,Delta_C]
        phi = RR.hom(image,RR1)
    return phi(p)

def from_C_to_G(p):
    r"""
    Returns the change of variables of p to G2, G4, and G6. I assumes p is in the variables C2, C4, and C6.
    """

    ring = p.parent()
    if len(ring.gens()) == 3:
        image = [G2,2/factorial(4)*G4,2/factorial(6)*G6]
        phi = R1.hom(image,R)
    elif len(ring.gens()) == 4:
        image = [GG2,2/factorial(4)*GG4,2/factorial(6)*GG6,Delta_G]
        phi = RR1.hom(image,RR)

    return phi(p)

def from_C_to_E(p):
    r"""
    Returns the change of variables of p to E2, E4, and E6. I assumes p is in the variables C2, C4, and C6.
    """

    return from_G_to_E(from_C_to_G(p))

def from_E_to_C(p):
    r"""
    Returns the change of variables of p to C2, C4, and C6. I assumes p is in the variables E2, E4, and E6.
    """

    return from_G_to_C(from_E_to_G(p))



S = PowerSeriesRing(QQ,1,"q")
Q = S.gens()
q = Q[0]


def sigma(k,n):
    result = 0 
    for d in range(1,n+1):
        if n%d == 0:
            result += d**(k-1)
    return result

def G_poly(k):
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
    return Rational(( factorial(2*n-2), (n-3)*(2*n+1) ))*6*sum( Rational((1,factorial(2*p-2)*factorial(2*(n-p)-2) ))*G_poly(2*p)*G_poly(2*(n-p)) for p in range(2,n-1))


def G(k,h):
    r"""
    Returns the power series of the quasimodular form G_k truncated at h+1.

    INPUT:

    k : integer 
        Integer k index of the quasimodular form G_k
    
    h : integer 
        Integer h denoting the truncation of the power series.
        
    """


    S = PowerSeriesRing(QQ,1,"q")
    Q = S.gens()
    q = Q[0]
    result =0* q.O(h+1)
    result += -bernoulli(k)/(2*k)+0*q
    for i in range(1,h+1):
        result += sigma(k,i)*q**i
    return result.O(h+1)


def coeff_series(h,p):
    r"""
    Returns the coefficient of q^h of the power series of the quasimodular form p. It assumes that p is an element of Q[G2,G4,G6].
    """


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
    d = new_p.dict()

    if h not in d:
        return 0
    return d[h]

def coeff_series_delta(h,p):
    r"""
    Returns the coefficient of q^h of the power series of p, where p is an element of 1/Delta Q[G2,G4,G6].
    """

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

    if h not in d:
        return 0
    else:
        return d[h]

