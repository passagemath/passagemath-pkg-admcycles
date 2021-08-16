from __future__ import absolute_import
# from _typeshed import Self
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


#--------------------------------------Cohomology ring of S----------------------------------------------

gamma_i_list = ['gamma'+str(i+1) for i in range(0,20)]

def list_consolidate(L):
    if len(L) == 0:
        return ('1',0)
    L2 = [i[1] for i in L]
    return (L[0][0],sum(L2))

def sum_list(T1,C1,T2,C2):
    terms = []
    coeff = []
    for i in range(len(T1)):
        ev1 = T1[i]
        if ev1 in T2:
            j = T2.index(ev1)
            terms.append(ev1)
            coeff.append(C1[i]+C2[j])
            T2 = T2[:j]+T2[j+1:]
            C2 = C2[:j]+C2[j+1:]
        else: 
            terms.append(ev1)
            coeff.append(C1[i])
    for i in range(len(T2)):
        terms.append(T2[i])
        coeff.append(C2[i])
    return terms,coeff

def mul_classes(ev1,ev2):
    if ev1 == '1':
        return [ev2,1]
    elif ev2 == '1':
        return [ev1,1]
    elif ev1 == 'p' or ev2 == 'p':
        return ['1',0]
    elif ev1 == 's':
        if ev2 == 's':
            return ['p',-2]
        elif ev2 == 'f':
            return ['p',1]
        else:
            return ['1',0]
    elif ev1 == 'f':
        if ev2 == 's':
            return ['p',1]
        else:
            return ['1',0]
    else:
        if ev1 == ev2:
            return['p',1]
        else:
            return ['1',0]

    
class K3_coh_class(object):
    r"""

    Cohomology class on H^*(S) writen in terms of the basis {1,s,f,delta1,...delta20,p} 
    Internally, it is represented by:

    terms : list
            List  [gamma_1,...,gamma_n] where gamma_i is one of the following strings:
            -'1': represent the unit.
            -'s': represent the class of a section.
            -'f': represent the class of a fiber.
            -'delta1',...,'delta20': represent the rest of the elements of the basis of H^2(S).
            -'p': represent the class of a point.    
    
    coeff : list
            List [c_1,...,c_n] of rational numbers of the same length as terms.

    These two lists represent the cohomologi  class c_1*gamma_1+...+c_n*gamma_n.

    EXAMPLE::


    
    """




    def __init__(self,terms, coeff):

        self.terms = terms
        self.coeff = coeff

    def __repr__(self):
        result = ''
        for i in range(len(self.terms)):
            if i != len(self.terms)-1:
                result += repr(self.coeff[i]) + '*' + self.terms[i] + ' + '
            else:
                result += repr(self.coeff[i]) + '*' + self.terms[i]
        return result 

    def consolidate(self): #NOTE: it returns a new class, I should change it to return the same class but changed.
        r"""
        Returns a new cohomology class resulting from sum the terms with same elements of the basis.
        """

        ones ,sections, fibers, points = [],[],[],[]
        gammas = {i+1:[] for i in range(20)}

        for i in range(len(self.terms)):
            ev = self.terms[i] 
            coeff = self.coeff[i]
            if ev == '1':
                ones.append((ev,coeff))
            elif ev == 'p':
                points.append((ev,coeff))
            elif ev == 's':
                sections.append((ev,coeff))
            elif ev == 'f':
                fibers.append((ev,coeff))
            elif ev in gamma_i_list:
                gammas[int(ev[5])].append((ev,coeff))
        one = list_consolidate(ones)
        section = list_consolidate(sections)
        fiber = list_consolidate(fibers)
        point = list_consolidate(points)
        terms = []
        coeff = []
        if one[1] != 0:
            terms.append(one[0])
            coeff.append(one[1])

        if section[1] != 0:
            terms.append(section[0])
            coeff.append(section[1])

        if fiber[1] != 0:
            terms.append(fiber[0])
            coeff.append(fiber[1])

        for i in gammas:
            gammai = list_consolidate(gammas[i])
            if gammai[1] != 0:
                terms.append(gammai[0])
                coeff.append(gammai[1])
        if point[1] != 0:
            terms.append(point[0])
            coeff.append(point[1])
        return K3_coh_class(terms,coeff)     

    def __add__(self,other): 
        new_self = self.consolidate()
        other_self = other.consolidate()
        if other.coeff == 0:
            return new_self 
        else:
            new_terms , new_coeff = sum_list(new_self.terms,new_self.coeff,other_self.terms,other_self.coeff)
            result = K3_coh_class(new_terms,new_coeff)
            return result.consolidate()

    def __mul__(self,other):
        if isinstance(other,K3_coh_class):
            new_term = []
            new_coeffs = []
            for i in range(len(self.terms)):
                for j in range(len(other.terms)):
                    (ev,coeff) = mul_classes( self.terms[i], other.terms[j])
                    new_coeff = coeff*self.coeff[i]*other.coeff[j]
                    if new_coeff != 0:
                        new_term.append(ev)
                        new_coeffs.append(new_coeff)
            new_class = K3_coh_class(new_term,new_coeffs)
            return new_class.consolidate()

        else:
            return self.__rmul__(other)
            

    def __rmul__(self,other):

        if isinstance(other,K3_coh_class):
            return self.__mul__(other)
        else:

            new_coeff = [c*other for c in self.coeff]
 
            new_class = K3_coh_class(self.terms,new_coeff)

            return new_class.consolidate()
    
    def __neg__(self):
        return(-1)*self

    def __sub__(self,other):
        return self + (-1)*other

    def __pow__(self,exponent):
        if isinstance(exponent,Integer) or isinstance(exponent,Rational) or isinstance(exponent,int):
            return prod(exponent*[self])
        
    def evaluate(self):
        r"""
        Returns the integral of self over S.

        EXAMPLE::


        """
        result = 0
        for i in range(len(self.terms)):
            if self.terms[i] == 'p':
                result += self.coeff[i]
        return result




#-------------------------------------------Cohomology ring of E-----------------------------------------




def mul_classes_E(ev1,ev2):
    if ev1 == '1':
        return [ev2,1]
    elif ev2 == '1':
        return [ev1,1]
    elif ev1 == 'omega' or ev2 == 'omega':
        return ['1',0]
    elif ev1 == 'alpha':
        if ev2 == 'beta':
            return ['omega',1]
        else:
            return ['1',0]
    elif ev1 == 'beta':
        if ev2 == 'alpha':
            return ['omega',-1]
        else:
            return ['1',0]


    
class E_coh_class(object):
    r"""

    Cohomology class on H^*(E) writen in terms of the basis {1,alpha,beta,omega} 
    Internally, it is represented by:

    terms : list
            List  [gamma_1,...,gamma_n] where gamma_i is one of the following strings:
            -'1': represent the unit.
            -'alpha': represent the class alpha.
            -'beta': represent the class beta.
            -'omega': represent the class of a point.    
    
    coeff : list
            List [c_1,...,c_n] of rational numbers of the same length as terms.

    These two lists represent the cohomologi  class c_1*gamma_1+...+c_n*gamma_n.

    EXAMPLE::


    
    """


    def __init__(self,terms, coeff):

        self.terms = terms
        self.coeff = coeff

    def __repr__(self):
        result = ''
        for i in range(len(self.terms)):
            if i != len(self.terms)-1:
                result += repr(self.coeff[i]) + '*' + self.terms[i] + ' + '
            else:
                result += repr(self.coeff[i]) + '*' + self.terms[i]
        return result 

    def consolidate(self):
        r"""
        Returns a new cohomology class resulting from sum the terms with same elements of the basis.
        """

        ones ,alphas, betas, points = [],[],[],[]

        for i in range(len(self.terms)):
            ev = self.terms[i] 
            coeff = self.coeff[i]
            if ev == '1':
                ones.append((ev,coeff))
            elif ev == 'omega':
                points.append((ev,coeff))
            elif ev == 'alpha':
                alphas.append((ev,coeff))
            elif ev == 'beta':
                betas.append((ev,coeff))

        one = list_consolidate(ones)
        alpha = list_consolidate(alphas)
        beta = list_consolidate(betas)
        point = list_consolidate(points)
        terms = []
        coeff = []
        if one[1] != 0:
            terms.append(one[0])
            coeff.append(one[1])

        if alpha[1] != 0:
            terms.append(alpha[0])
            coeff.append(alpha[1])

        if beta[1] != 0:
            terms.append(beta[0])
            coeff.append(beta[1])

        if point[1] != 0:
            terms.append(point[0])
            coeff.append(point[1])

        return E_coh_class(terms,coeff)     

    def __add__(self,other): 
        new_self = self.consolidate()
        other_self = other.consolidate()
        if other.coeff == 0:
            return new_self 
        else:
            new_terms , new_coeff = sum_list(new_self.terms,new_self.coeff,other_self.terms,other_self.coeff)
            result = E_coh_class(new_terms,new_coeff)
            return result.consolidate()

    def __mul__(self,other):
        if isinstance(other,E_coh_class):
            new_term = []
            new_coeffs = []
            for i in range(len(self.terms)):
                for j in range(len(other.terms)):
                    (ev,coeff) = mul_classes_E( self.terms[i], other.terms[j])
                    new_coeff = coeff*self.coeff[i]*other.coeff[j]
                    if new_coeff != 0:
                        new_term.append(ev)
                        new_coeffs.append(new_coeff)
            new_class = E_coh_class(new_term,new_coeffs)
            return new_class.consolidate()

        else:
            return self.__rmul__(other)
            

    def __rmul__(self,other):

        if isinstance(other,E_coh_class):
            return self.__mul__(other)
        else:

            new_coeff = [c*other for c in self.coeff]
 
            new_class = E_coh_class(self.terms,new_coeff)

            return new_class.consolidate()
    
    def __neg__(self):
        return(-1)*self

    def __sub__(self,other):
        return self + (-1)*other

    def __pow__(self,exponent):
        if isinstance(exponent,Integer) or isinstance(exponent,Rational) or isinstance(exponent,int):
            return prod(exponent*[self])
        
    def evaluate(self):
        r"""
        Returns the integral of self over S.

        EXAMPLE::


        """
        result = 0
        for i in range(len(self.terms)):
            if self.terms[i] == 'omega':
                result += self.coeff[i]
        return result




#-------------------------------------------Cohomology ring of P1xE-----------------------------------------




def mul_classes_E(ev1,ev2):
    if ev1 == '1':
        return [ev2,1]
    elif ev2 == '1':
        return [ev1,1]
    elif ev1 == 'omega' or ev2 == 'omega':
        return ['1',0]
    elif ev1 == 'alpha':
        if ev2 == 'beta':
            return ['omega',1]
        else:
            return ['1',0]
    elif ev1 == 'beta':
        if ev2 == 'alpha':
            return ['omega',-1]
        else:
            return ['1',0]


    
class P1xE_coh_class(object):
    r"""

    Cohomology class on H^*(P^1xE) writen in terms of the basis resulting from tensoring the bases 
    {1,p} and {1,alpha,beta,omega} of P^1 and E respectively. Internally, it is represented by:

    terms_P1 : list
            List  [gamma_1,...,gamma_n] where gamma_i is one of the following strings:
            -'1': represent the unit.
            -'p': represent the class of a point. 

    terms_E : list
            List  [gamma_1',...,gamma_n'] where gamma_i is one of the following strings:
            -'1': represent the unit.
            -'alpha': represent the class alpha.
            -'beta': represent the class beta.
            -'omega': represent the class of a point.    
    
    coeff : list
            List [c_1,...,c_n] of rational numbers of the same length as terms.

    These two lists represent the cohomologi  class c_1*gamma_1xgamma_1'+...+c_n*gamma_nxgamma_n'.

    EXAMPLE::


    
    """


    def __init__(self,terms_P1,terms_E, coeff):

        self.terms_P1 = terms_P1
        self.terms_E = terms_E
        self.terms = [(terms_P1[i],terms_E[i]) for i in range(len(terms_P1))]
        self.coeff = coeff


    def __repr__(self):
        result = ''
        for i in range(len(self.terms)):
            if i != len(self.terms)-1:
                result += repr(self.coeff[i]) + '*' + repr(self.terms[i]) + ' + '
            else:
                result += repr(self.coeff[i]) + '*' + repr(self.terms[i])
        return result 


    def consolidate(self):
        r"""
        Returns a new cohomology class resulting from sum the terms with same elements of the basis.
        """

        ones ,alphas, betas, points = [],[],[],[]

        for i in range(len(self.terms)):
            ev = self.terms[i] 
            coeff = self.coeff[i]
            if ev == '1':
                ones.append((ev,coeff))
            elif ev == 'omega':
                points.append((ev,coeff))
            elif ev == 'alpha':
                alphas.append((ev,coeff))
            elif ev == 'beta':
                betas.append((ev,coeff))

        one = list_consolidate(ones)
        alpha = list_consolidate(alphas)
        beta = list_consolidate(betas)
        point = list_consolidate(points)
        terms = []
        coeff = []
        if one[1] != 0:
            terms.append(one[0])
            coeff.append(one[1])

        if alpha[1] != 0:
            terms.append(alpha[0])
            coeff.append(alpha[1])

        if beta[1] != 0:
            terms.append(beta[0])
            coeff.append(beta[1])

        if point[1] != 0:
            terms.append(point[0])
            coeff.append(point[1])

        return E_coh_class(terms,coeff)     

    def __add__(self,other): 
        new_self = self.consolidate()
        other_self = other.consolidate()
        if other.coeff == 0:
            return new_self 
        else:
            new_terms , new_coeff = sum_list(new_self.terms,new_self.coeff,other_self.terms,other_self.coeff)
            result = E_coh_class(new_terms,new_coeff)
            return result.consolidate()

    def __mul__(self,other):
        if isinstance(other,E_coh_class):
            new_term = []
            new_coeffs = []
            for i in range(len(self.terms)):
                for j in range(len(other.terms)):
                    (ev,coeff) = mul_classes_E( self.terms[i], other.terms[j])
                    new_coeff = coeff*self.coeff[i]*other.coeff[j]
                    if new_coeff != 0:
                        new_term.append(ev)
                        new_coeffs.append(new_coeff)
            new_class = E_coh_class(new_term,new_coeffs)
            return new_class.consolidate()

        else:
            return self.__rmul__(other)
            

    def __rmul__(self,other):

        if isinstance(other,E_coh_class):
            return self.__mul__(other)
        else:

            new_coeff = [c*other for c in self.coeff]
 
            new_class = E_coh_class(self.terms,new_coeff)

            return new_class.consolidate()
    
    def __neg__(self):
        return(-1)*self

    def __sub__(self,other):
        return self + (-1)*other

    def __pow__(self,exponent):
        if isinstance(exponent,Integer) or isinstance(exponent,Rational) or isinstance(exponent,int):
            return prod(exponent*[self])
        
    def evaluate(self):
        r"""
        Returns the integral of self over S.

        EXAMPLE::


        """
        result = 0
        for i in range(len(self.terms)):
            if self.terms[i] == 'omega':
                result += self.coeff[i]
        return result

