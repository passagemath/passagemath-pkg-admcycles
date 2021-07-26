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
from admcycles.admcycles import*
from admcycles.stable_graph import*
from admcycles.stable_graph import StableGraph
from sage.rings.power_series_ring import*
from sage.rings.power_series_ring import PowerSeriesRing
from sage.rings.multi_power_series_ring import MPowerSeriesRing_generic
from sage.rings.multi_power_series_ring_element import*
from itertools import*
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
from sage.combinat.cartesian_product import*
from sage.categories.cartesian_product import*
from sage.combinat.subset import*
from sage.combinat.set_partition_ordered import* #.OrderedSetPartition
from sage.combinat.combination import Combinations #combinations
from sage.rings.derivation import*
# from admcycles.gromovwitten.invariants_elliptic_curve import insertion
# from admcycles.gromovwitten.invariants_elliptic_curve import descent_insertion
from admcycles.gromovwitten.invariants_elliptic_curve import*
from admcycles.gromovwitten.tau_GW_invariants import*
from admcycles.gromovwitten.qmod_forms import*
import time
#from sage.matrix.matrix1 import*
#from sage.matrix.matrix0 import*
from functools import wraps
from sage.combinat.subset import*


#define the symbolic variable representing the basis of the cohomology of S.
var('s f gamma1 gamma2 gamma3 gamma4 gamma5 gamma6 gamma7 gamma8 gamma9 gamma10')
var('gamma11 gamma12 gamma13 gamma14 gamma15 gamma16 gamma17 gamma18 gamma19 gamma20')


#---------------Computation of the pushforward of  psi_infty as tautological class-------

def memoize1(function):
    r"""

    Function for storing a cache of DR_cycle_memory.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        g = args
        if g in memo: 
            return memo[g]
        else: 
            rv = function(*args)
            memo[g] = rv
            return rv
    return wrapper


@memoize1
def DR_cycle_memory(g):
    r"""
    Returns the DR cycle DR_g(1,-1) with g > 0. Once it computes it, it stores the answer in the memory

    INPUT:

    g : integer 
        Integer g>0 representing the genus of overline(M)_{g,2}

    EXAMPLE::

        sage: DR_cycle_memory(1)
        Graph :      [1] [[1, 2]] []
        Polynomial : 1/2*psi_1^1

        Graph :      [1] [[1, 2]] []
        Polynomial : 1/2*psi_2^1

        Graph :      [0] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : (-1/24)*
        sage: DR_cycle_memory(2)
        Graph :      [2] [[1, 2]] []
        Polynomial : 1/8*psi_1^2

        Graph :      [2] [[1, 2]] []
        Polynomial : 1/4*psi_1^1 psi_2^1

        Graph :      [2] [[1, 2]] []
        Polynomial : 1/8*psi_2^2

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : (-1/4)*psi_2^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : (-1/8)*psi_4^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : (-1/4)*psi_1^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : (-1/8)*psi_5^1

        Graph :      [1] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : 1/240*psi_4^1

        Graph :      [1] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : (-1/48)*psi_1^1

        Graph :      [1] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : (-1/48)*psi_2^1

        Graph :      [0, 1] [[5, 2, 7], [6, 1, 8]] [(5, 6), (7, 8)]
        Polynomial : 1/60*

        Graph :      [0, 1] [[5, 1, 7], [6, 2, 8]] [(5, 6), (7, 8)]
        Polynomial : 1/60*

        Graph :      [0, 1] [[5, 1, 2, 7], [6, 8]] [(5, 6), (7, 8)]
        Polynomial : (-1/240)*

        Graph :      [0, 1] [[5, 6, 2, 7], [1, 8]] [(5, 6), (7, 8)]
        Polynomial : 1/48*

        Graph :      [0, 1] [[5, 6, 1, 7], [2, 8]] [(5, 6), (7, 8)]
        Polynomial : 1/48*

        Graph :      [0] [[5, 6, 7, 8, 1, 2]] [(5, 6), (7, 8)]
        Polynomial : 1/1152*


    """

    A = vector((1,-1))
    if g >= 1:
        return DR_cycle(g,A)

def memoize(function):
    memo = {}
    @wraps(function)
    def wrapper(*args):
        g = args
        if g in memo:
            return memo[g]
        else: 
            rv = function(*args)
            memo[g] = rv
            return rv
    return wrapper


@memoize
def DR_list(g):
    r"""
    Returns a list whose elements are the DR cycles DR_{g'}(1,-1) for 0<g'<= g

    INPUT:
    g : integer 
        Integer g>0 representing the genus of overline(M)_{g,2}

    """
    #A = vector((1,-1))
    result = []
    if g == 1:
        result.append(DR_cycle_memory(1))
    else:
        result_aux  = DR_list(g-1)
        result = [DR for DR in result_aux]
        result.append(DR_cycle_memory(g))
    return result


def psi_infty(k,g):
    r"""
    Returns the virtual pushforward of the class psi_{infty}**k from M_{g,k}(P^1/0,infty,1) to M_{g,k+2} as a tautological class.
    
    INPUT:
    g : integer 
        Integer g>0 representing the genus of overline(M)_{g,2}
    
    k : integer 
        Integer k >= 0 representing the exponent of the class psi_{infty}

    EXAMPLES::

            
        sage: from admcycles.gromovwitten.invariants_k3_surface import psi_infty
        sage: psi_infty(0,1)
        Graph :      [1] [[1, 2]] []
        Polynomial : 1/2*psi_1^1

        Graph :      [1] [[1, 2]] []
        Polynomial : 1/2*psi_2^1

        Graph :      [0] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : (-1/24)*
        sage: psi_infty(1,2)
        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : 1/8*psi_1^1 psi_2^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : 1/8*psi_2^1 psi_5^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : 1/8*psi_1^1 psi_4^1

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : 1/8*psi_4^1 psi_5^1

        Graph :      [0, 1] [[5, 6, 2, 7], [1, 8]] [(5, 6), (7, 8)]
        Polynomial : (-1/96)*psi_1^1

        Graph :      [0, 1] [[5, 6, 2, 7], [1, 8]] [(5, 6), (7, 8)]
        Polynomial : (-1/96)*psi_8^1

        Graph :      [0, 1] [[5, 6, 1, 7], [2, 8]] [(5, 6), (7, 8)]
        Polynomial : (-1/96)*psi_2^1

        Graph :      [0, 1] [[5, 6, 1, 7], [2, 8]] [(5, 6), (7, 8)]
        Polynomial : (-1/96)*psi_8^1

        Graph :      [0, 0] [[8, 9, 2, 10], [6, 7, 1, 11]] [(6, 7), (8, 9), (10, 11)]
        Polynomial : 1/1152*


    """
    
    A = vector((1,-1))

    if k ==0:  #IF k == 0 the class is the DR cycle. Base case of the recursion
        return DR_cycle_memory(g)

    elif k >= g: #if k >= g the class is directly zero.
        result = 0 * psiclass(1,g,k)
        result.simplify()
        return result

    else:
        DRs = DR_list(g) #compute all the DR cycles for lower genus.
        result = 0 * psiclass(1,g,k) #set the answer to be zero at first.
        result.simplify()

        for g1 in range(1,g): #we apply recursion to compute the current case.

            G = StableGraph([g1,g-g1],[[1,3],[2,4]],[(3,4)]) #construct the stable graph
            rec = psi_infty(k-1,g-g1).simplify() #we compute a case lower in the recursion
            term =  2*g1*G.boundary_pushforward([DRs[g1-1],rec]) #we do the pushforward through the gluing morphism

            term.simplify()
            result = result + term #we update the result
            result.simplify()

        return 1/(2*g)*result


#------------------Computation of the class J_g(k,n) as tautological class---------------------

def J_loc(g,n):
    r"""
    Returns the class J_g(k,k) as a tautological class inside M_{g,k+2}. Recall that J_g(k,k) is defined as the virtual pushforward 
    of the class ev_1(pt)...ev_k(pt) from M_{g,k}(P^1/0,1) to M_{g,k+2}. The implementation is done by using the localization formula.


    INPUT:
    g : integer 
        Integer g>0 representing the genus of  M_{g,k}(P^1/0,1)

    k : integer 
        Integer k>0 representing the markings of  M_{g,k}(P^1/0,1)
    
    EXAMPLES::

        sage: from admcycles.gromovwitten.invariants_k3_surface import J_loc
        sage: J_loc(0,4)
        Graph :      [0] [[1, 2, 3, 4, 5]] []
        Polynomial : 1*psi_1^2
        sage: J_loc(2,1)
        Graph :      [2] [[1, 2]] []
        Polynomial : (-1/12)*(kappa_1^1 )_0

        Graph :      [2] [[1, 2]] []
        Polynomial : 13/12*psi_1^1

        Graph :      [2] [[1, 2]] []
        Polynomial : 1/12*psi_2^1

        Graph :      [0, 2] [[1, 2, 4], [5]] [(4, 5)]
        Polynomial : (-1/12)*

        Graph :      [1, 1] [[4], [1, 2, 5]] [(4, 5)]
        Polynomial : (-1/12)*

        Graph :      [1, 1] [[2, 4], [1, 5]] [(4, 5)]
        Polynomial : (-1/12)*

        Graph :      [1] [[4, 5, 1, 2]] [(4, 5)]
        Polynomial : (-1/24)*


    """

    result = 0*psiclass(1,g,n) #set the result to be the zero class

    for g1 in range(g+1): #We applythe localization formula
        g2 = g-g1

        if 2*g2-2+n+1 > 0 and g1 == 0 : #case 1 for computing the euler class of the normal bundles.

            #we have to pick the degree zero term of the expresion resulting from localization. 

            for j in range(g2+1): #possible choices of lambda class
                l = n + g2 -2 -j #possible choice of exponent of psi_{n+1}

                if l <= 3*g2-3+n+1 and l >= 0: #by dimension reason outisde these conditions psi_{n+1}^l = 0.

                    tau_class = psiclass(1,g2,n+1)**l*lambdaclass(j,g2,n+1) #we create the class

                    result = result + (-1)**(g2+n+l)*tau_class #we update the class


        elif 2*g2-2+n+1 > 0 and g1 > 0 : #second case for the computation of the euler class of the normal bundle.

            for j in range(g2 + 1): #possible choices of lambda class

                for l in range(3*g2 - 2 + n): #possible choice of exponent of psi_{n+1}
                    k = n + g2 - 3 - j - l #possible choice of exponent of psi_{infty}

                    if k >= 0 and k <= 2*g1 - 1: #by dimension reason outisde these conditions psi_{n+1}^k = 0.

                        #we build now the tautological class coming from the term of the localization

                        tau_class1 = psiclass(n+1,g2,n+1)**l *lambdaclass(j,g2,n+1) #first side of the tensor product
                        psi_inf = psi_infty(k,g1) #second side of the tensor product

                        H2 = [i+1 for i in range(n)]+[n+3]
                        G = StableGraph([g1,g2],[[n+1,n+2],H2],[(n+2,n+3)])
                        tau_class2 = G.boundary_pushforward([psi_inf,tau_class1]) # do the pushforward through the gluing morphism

                        result = result + (-1)**(g2+n+l)*tau_class2 #update the class

    return result


# def J0_loc(g): #NOTE: THis might not be needed

#     r"""
#     Returns the class J_g(0,0) as a tautological class inside M_{g,2}.

#     INPUT:
#     g : integer 
#         Integer g>0 representing the genus of  M_{g,0}(P^1/0,1)


#     """


#     n = 0

#     result = 0*lambdaclass(0,g,n+1) 

#     for g1 in range(g+1):

#         g2 = g-g1

#         if 2*g2-2+n+1 > 0 and g1 == 0 :

#             for j in range(g2+1):
#                 l = n + g2 -2 -j

#                 if l <= 3*g2-3+n+1 and l >= 0:

#                     tau_class = psiclass(1,g2,n+1)**l*lambdaclass(j,g2,n+1)

#                     result = result + (-1)**(g2+n+l)*tau_class


#         elif 2*g2-2+n+1 > 0 and g1 > 0 :

#             for j in range(g2 + 1):

#                 for l in range(3*g2 - 2 + n):
#                     k = n + g2 - 3 - j - l

#                     if k >= 0 and k <= 2*g1 - 1:

#                         tau_class1 = psiclass(n+1,g2,n+1)**l *lambdaclass(j,g2,n+1)
#                         psi_inf = psi_infty(k,g1)
#                         H2 = [i+1 for i in range(n)]+[n+3]
#                         G = StableGraph([g1,g2],[[n+1,n+2],H2],[(n+2,n+3)])
#                         tau_class2 = G.boundary_pushforward([psi_inf,tau_class1])
#                         result = result + (-1)**(g2+n+l)*tau_class2

#     return result



def J_class(g,k,n):
    r"""
    Returns the class J_g(k,n) as a tautological class inside M_{g,n+2}. Recall that J_g(k,n) is defined as the virtual pushforward 
    of the class ev_1(pt)...ev_k(pt)ev_{k+1}(1)...ev_{n}(1) from M_{g,n}(P^1/0,1) to M_{g,n+2}. 


    INPUT:
    g : integer 
        Integer g>0 representing the genus of  M_{g,n}(P^1/0,1).

    n : integer 
        Integer n>=0 representing the markings of  M_{g,n}(P^1/0,1).

    k : integer 
        Integer k>=0 and k<n representing the number of evaluation classes that are the class of a point.   

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import J_class
        sage: J_class(0,4,5)
        Graph :      [0] [[1, 2, 3, 4, 5, 11]] []
        Polynomial : 1*psi_1^2

        Graph :      [0, 0] [[2, 3, 4, 5, 12], [1, 11, 13]] [(12, 13)]
        Polynomial : (-1)*psi_12^1
        sage: J_class(1,2,2)
        Graph :      [1] [[1, 2, 3]] []
        Polynomial : (-1/12)*(kappa_1^1 )_0

        Graph :      [1] [[1, 2, 3]] []
        Polynomial : 13/12*psi_1^1

        Graph :      [1] [[1, 2, 3]] []
        Polynomial : 1/12*psi_2^1

        Graph :      [1] [[1, 2, 3]] []
        Polynomial : 1/12*psi_3^1

        Graph :      [0, 1] [[2, 3, 5], [1, 6]] [(5, 6)]
        Polynomial : (-1/12)*

        Graph :      [0, 1] [[1, 3, 5], [2, 6]] [(5, 6)]
        Polynomial : (-1/12)*

        Graph :      [0, 1] [[1, 2, 5], [3, 6]] [(5, 6)]
        Polynomial : (-1/12)*

        Graph :      [0, 1] [[1, 2, 3, 5], [6]] [(5, 6)]
        Polynomial : (-1/12)*

        Graph :      [0] [[5, 6, 1, 2, 3]] [(5, 6)]
        Polynomial : (-1/24)*
    

    """

    if g == 0 and n > 1:
        if k < 2:
            return 0*psiclass(1,g,n+1)
        
    if k == 0: 
        J0 = J_loc(g,0)  #it might just be J_loc(g,0)
        result = 0*lambdaclass(0,g,n+1)
        for dec in J0.terms:
            i = max(dec.gamma.leglist())
            new_taut = tautclass([dec])
            legs = [i+j+1 for j in range(i,n-k+i)]
            result= result + new_taut.forgetful_pullback(legs)
        
        return result 
    
    else: 

        if g+k-2 < 0 or g+k-2 > 3*g-3+n+1: #if k does not satisfy this conditions the class is directly zero.
            return 0*psiclass(1,g,n+1)

        Jk = J_loc(g,k) #we need to pullback J_g(k,k) to get J_g(k,n)
        result = 0*lambdaclass(0,g,n+1)
        for dec in Jk.terms: #We go term by term to aboud problems with the graphs
            i = max(dec.gamma.leglist())
            new_taut = tautclass([dec])
            legs = [i+j+1 for j in range(i,n-k+i)]
            result= result + new_taut.forgetful_pullback(legs) #do the pullback
        
        return result 



def rename(J):
    r"""
    Returns the tautological class J with a new labeling of its decorated stratum classes
    such that the markings are the first n legs and the rest of the lags are the h
    half edges. This new labeling is 1,..., number of legs.

    INPUT:
    tau_class: tautclass object
        tautclass object from admcycles.


    """

    dec_list = J.terms
    new_decs = []
    for dec in dec_list:#we change the labelling term by term
        legs = list(dec.gamma.halfedges()) #list of half edges
        legs.sort()
        markings = list(dec.gamma.list_markings()) #list of markings
        markings.sort()
        n = len(markings)
        label = {markings[i]:i+1 for i in range(n)} #new_labeling
        for i in range(len(legs)):
            label[legs[i]] = i+n+1 #add the half edges to the labelling
    
        new_dec = dec.rename_legs(label) #rename the legs
        new_decs.append(new_dec)
    return tautclass(new_decs)


#--------------------Relative invariants on P1xE-----------------

var('alpha beta omega') #symbolic variables representing the basis of the cohomology of E.
var('p') #Symbolic variable representing the class of a point in the cohomology of P1 or S. 
         # Note that in E, the class of a point is omega not p.

def deg_eval_P1xE(ev_class):
    r"""
    Returns the real cohommological degree of a cohomology class of E or P1.


    """
    if ev_class == 1:
        return 0
    elif ev_class == p or ev_class == omega:
        return 2
    else:
        return 1

class rel_class_P1xE(object):
    r"""
    
    Relative Gromov Witten class on M_{g,n}(P^1xE/0xE,1) formed by the evaluation classes and a tautological class. The relative evaluation class is assumed to be omega.

    
    Internally, it is represented by:

    g : integer 
        Integer g>0 representing the genus of  M_{g,n}(P^1xE/0xE,1).

    n : integer 
        Integer n>0 representing the number of marked points of  M_{g,n}(P^1xE/0xE,1).
    
    eval_class_P1: list
        List of length n whose elements are elements of the basis {1,p} of the cohomology of P^1.

    eval_class_E: list
        List of length n whose elements are elements of the basis {1,alpha,beta,omega} of the cohomology of E. 
    
    tau_class: tautclass object
        tautclass object from admcycles representing the pullback of the tautological class to M_{g,n}(P^1xE/0xE,1).

    The eval_class_P1 and eval_class_E together represent the evaluation classes ev_i(gamma) = eval_class_P1[i-1] \otimes eval_class_E[i-1].

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import rel_class_P1xE,p,omega
        sage: from admcycles import psiclass
        sage: I = rel_class_P1xE(0,1,[p],[1]); I
        Evaluation classes: [(p, 1)]
        Tautological class: 1
        sage: I = rel_class_P1xE(1,3,[p,1,p],[omega,1,1],psiclass(1,1,3)); I
        Evaluation classes: [(p, omega), (1, 1), (p, 1)]
        Tautological class: Graph :      [1] [[1, 2, 3]] []
        Polynomial : 1*psi_1^1


    """


    def __init__(self,g,n, eval_class_P1,eval_class_E, tau_class = None,reorder = None):

        self.eval_class_P1 = eval_class_P1
        self.eval_class_E = eval_class_E
        self.rel_eval_class = [(1,omega)]
        self.eval_classes = [( eval_class_P1[i],eval_class_E[i]) for i in range(n)]

        if tau_class == None or tau_class == 1:

            if 2*g-2+n+1 <= 0:
                self.tau_class = 1
                self.decstratum = [1]
            else:
                self.tau_class = unit_tautring(g,n+1)
                self.decstratum = self.tau_class.terms 
        
        else:
            if reorder != None:
                d = {i+1:i+2 for i in range(n)}
                d[n+1] = 1
                tau_class.rename_legs(d)

            self.tau_class = tau_class
            self.decstratum = tau_class.terms

        self.genus = g
        self.marked_points = n


    def __repr__(self):

        return 'Evaluation classes: ' + repr(self.eval_classes) + '\n' + 'Tautological class: '+ repr(self.tau_class)

    def dimension_filter(self):
        r"""

        Returns a new  GW_class_K3 class resulting from erasing from self all the terms whose degree is not equal to the  virtual dimension g+n+1.

        """

        g = self.genus
        n = self.marked_points
        ev_P1 = self.eval_class_P1
        ev_E = self.eval_class_E
        decs = self.decstratum


        vdim = g + n +1 #virtual dimension
        
        deg_ev = 0 #we compute the degree comming from the evaluation classes

        for i in range(n):
            ev1 = ev_P1[i]
            ev2 = ev_E[i]
            deg_ev +=  deg_eval_P1xE(ev1)+deg_eval_P1xE(ev2)
        
        d = 2*vdim - deg_ev - 2 #the difference between twice the virtual dimension and the real degree 
                                #of the evaluation classes and the relative condition must be 
                                #equal to twice the real degree of the tautological class.

        if d % 2 != 0: #if it's odd it vanishes
            return 0 

        if decs == [1]: #case with 2g-2+n <= 0
            
            if d == 0:
                return self
            
            else:
                return  rel_class_P1xE(g,n,ev_P1,ev_E,tautclass([]))
        
        else:
            
            new_decstr_list = []

            for i in range(len(decs)): #on each term of tau, take the degree d/2 part of d¡the decstratum class
                new_dec = decs[i].degree_part(d/2)

                if  new_dec.poly.monom != []:
                    new_decstr_list.append(new_dec)

            new_tau_class = tautclass( new_decstr_list) #build the new relative GW class
            new_GW_class = rel_class_P1xE(g,n,self.eval_class_P1,self.eval_class_E,new_tau_class)

            return new_GW_class



    def invariant(self):
        r"""
        Returns the relative invariant of self as a polynomial in the quasimodular forms G2, G4 and G6. 

        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import rel_class_P1xE,p,omega
            sage: from admcycles import psiclass
            sage: I = rel_class_P1xE(2,2,[p,1],[omega,omega],psiclass(2,2,3))
            sage: I.invariant()
            16*G2^4 - 20*G2^2*G4 + 7/6*G2*G6
            sage: I = rel_class_P1xE(1,2,[p,1],[omega,1],psiclass(1,1,3))
            sage: I.invariant()
            -2*G2^2 + 5/6*G4
   
        """

        new_GW_class = self.dimension_filter() #erase the terms not satisfying the degree axiom.

        if len(new_GW_class.decstratum ) == 0:
            return 0

        eval_P1 = new_GW_class.eval_class_P1

        k = 0 

        for evclass in eval_P1: #comptue the number of classes of points
            if evclass == p:
                k += 1

        n = new_GW_class.marked_points
        g = new_GW_class.genus

        if g == 0 and n==0: #First base case where we can't apply the product formula.
            return 1

        if g == 0 and n==1: #Second base case where we can't apply the product formula.

            if eval_P1[0] != p or eval_E[0] != 1:
                return 0

            else:
                return 1 
        
        #NOTE: add conditional with the degree axiom
        if k+g-2 < 0:
            return 0

        J_kn = J_class(g,k,n) #compute J_g(k,n) and relabel the legs.
        J_kn2 = rename(J_kn)

        tauclass = new_GW_class.tau_class
        tau_class = tauclass  * J_kn2 #new tautological class to insert in the product formula

        if len(tau_class.terms) == 0:
            return 0
        # we apply the product formula to reduce the invariant to an invariant on E.

        class_E = GW_class_E(new_GW_class.genus,new_GW_class.marked_points+1,[omega]+new_GW_class.eval_class_E,tau_class)
    
        return class_E.invariant()


#------------------Ionel-Getzler vanishing---------------------

def check_row(row):
    r"""
    Returns True if the tuple row is only zeros or False otherwise

    INPUT:
    row: tuple
         Tuple of rational numbers.
    """
    result = True 
    i = 0 
    while result and i<len(row):
        if row[i] != 0:
            result = False
        i+=1
    return result 

def erased_zeros(M):
    r"""
    Returns a new matrix resulting from erasing the zero rows of M before the first non zero row.

    INPUT:
    M: Rational matrix
       Matrix over the field of rational numbers.
    """
    m = 0
    Zero_rows = [] #list of zero rows
    cond = True

    while cond and m<len(M.column(0)): #add zero rows to Zero_rows until you find a non zero row.
        if check_row(M.row(m)):
            Zero_rows.append(m)
            m += 1
        else:
            cond = False

    M1 = M.delete_rows(Zero_rows) #Delete the zero rows.
    return M1

def is_trivial_graph(G): 
    r"""
    Returns True if the stable graph G is a trivial graph or False otherwise.

    INPUT:
    G: Stable Graph:
       StableGraph object from admcycle

    """
    return len(G._edges) == 0 and len(G._genera) == 1


def memoize_echelon(function):
    r"""

    Function for storing a cache of DR_cycle_memory.

    """
    memo = {}
    @wraps(function)
    def wrapper(*args):
        k = args
        if k in memo: 
            return memo[k]
        else: 
            rv = function(*args)
            memo[k] = rv
            return rv
    return wrapper

@memoize_echelon
def echelon_form_taut_rel(g,n,r):
    r"""
    Returns the echelon form of the matrix resulting from erasing the zero rows of the matrix
    of tautological relations FZreconstruct(g,n,r).

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import echelon_form_taut_rel
        sage: echelon_form_taut_rel(2,1,1)
        [    1    -1  -7/5 -1/10]
        sage: echelon_form_taut_rel(1,2,1)
        [    1     0     0    -1 -1/12]
        [    0     1     0    -1 -1/24]
        [    0     0     1    -1 -1/24]

    """


    M1 = FZreconstruct(g,n,r)
    M2 = erased_zeros(M1)
    M = M2.echelon_form()
    return M 


def express_as_boundary(t):
    r"""
    Returns the same tautological class t but represented by decstratum classes whose stable graphs are 
    not trivial. It is assume that t is just a decstratum class and that deg(t) >= g such that the 
    Ionel-Getzler vanishing holds.

    INPUT:
    t : tautclass
       tautclass object from admcycles representing a tautological class.

    EXAMPLES::

        sage: from admcycles.gromovwitten.invariants_k3_surface import express_as_boundary
        sage: from admcycles import psiclass,kappaclass
        sage: t = psiclass(1,1,1)
        sage: express_as_boundary(t)
        Graph :      [0] [[3, 4, 1]] [(3, 4)]
        Polynomial : 1/24*
        sage: t = psiclass(1,2,1)*kappaclass(1,2,1)
        sage: express_as_boundary(t)
        Graph :      [1, 0, 1] [[4], [1, 5, 6], [7]] [(4, 5), (6, 7)]
        Polynomial : 21/10*

        Graph :      [0, 1] [[4, 1, 6], [5, 7]] [(4, 5), (6, 7)]
        Polynomial : 3/10*

        Graph :      [0, 1] [[4, 5, 6], [1, 7]] [(4, 5), (6, 7)]
        Polynomial : (-1/240)*

        Graph :      [0, 1] [[4, 5, 1, 6], [7]] [(4, 5), (6, 7)]
        Polynomial : 17/80*

        Graph :      [0] [[4, 5, 6, 7, 1]] [(4, 5), (6, 7)]
        Polynomial : 1/192*

    """

    decs = t.terms[0]

    g = decs.gamma.g()
    n = decs.gamma.n()
    e = decs.gamma.num_edges() #we compute the degree of the class
    d = decs.poly.deg()
    r = e+d 

    gens = tautgens(g,n,r)

    l = 0

    for tau in gens:
        if len(tau.terms[0].gamma._genera) == 1 and len(tau.terms[0].gamma._edges) == 0:
            l += 1
        else:
            break 

    M = echelon_form_taut_rel(g,n,r) #compute the echelon form of FZreconstruct(g,n,r)


    v = t.toTautbasis() #rewrite the t in terms of the generators.
    index = generating_indices(g,n,r)

    new_decs = [] 

    for i in range(len(v)):
        if v[i] != 0:
            j = index[i]
            if j >= l:#if the graph of the decstratum is not trivial add it 
                new_decs.append(v[i]*gens[j])

            else: #if it's trivial rewrite it in terms of the boundary
                rowj = M.row(j)

                for m in range(j+1,len(rowj)):
                    if rowj[m] != 0:
                        new_decs.append(-v[i]*rowj[m]*gens[m])

    return sum(new_decs)

#------------------------1/Delta QMOD = 1/Delta Q[G2,G4,G6]----------------

# we define now the algebra 1/Delta QMOD = 1/Delta Q[G2,G4,G6].

R = PolynomialRing(QQ,'G2,G4,G6,Delta') 
G = R.gens()
G2 = G[0]
G4 = G[1]
G6 = G[2]
Delta = G[3] #The variable Delta denotes 1/Delta.

def Diff(poly):
    r"""
    Returns the element of R resulting from applying the differential operator q diff/diff(q) to poly.

    INPUT:

    poly : element of the ring R.

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import Diff,G2,G4,G6,Delta
        sage: Diff(G2)
        -2*G2^2 + 5/6*G4
        sage: Diff(G2*G4*Delta+G6*Delta)
        14*G2^2*G4*Delta + 2435/42*G4^2*Delta + 127/10*G2*G6*Delta


    """

    R = PolynomialRing(QQ,'G2,G4,G6,Delta') 
    G = R.gens()
    G2 = G[0]
    G4 = G[1]
    G6 = G[2]
    Delta = G[3]

    #we construct the derivation corresponding to the differential operator

    Der = R.derivation_module() 
    Im1 = Rational(-1/(24*12))*(  (-24*G2)**2- (240*G4))
    Im2 = Rational(1/(240*3))*((-24*G2)*(240*G4) - (-504*G6))
    Im3 = Rational(1/(-504*2))* ((-24*G2)*(-504*G6) - (240*G4)**2 )
    Im4 = 24*G2*Delta
    image = [ Im1,Im2 , Im3 , Im4]
    D = R.derivation(image) #this is the differential operators q \partial/\partial q

    return D(poly) 




def Yau_Zaslow_for(g):
    r"""
    Returns the Yau Zaslow formula for a given integer g. This is an element of the algebra Delta QMod, so it returns a polinomial in Delta, G2, G4 and G6.


    INPUT:
    g : integer 
        Integer g>0 representing the genus of  M_{g,g}(S,s+hf).
  
    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import Yau_Zaslow_for
        sage: Yau_Zaslow_for(0)
        Delta
        sage: Yau_Zaslow_for(2)
        4*G2^4*Delta - 10/3*G2^2*G4*Delta + 25/36*G4^2*Delta
        sage: Yau_Zaslow_for(4)
        16*G2^8*Delta - 80/3*G2^6*G4*Delta + 50/3*G2^4*G4^2*Delta - 125/27*G2^2*G4^3*Delta + 625/1296*G4^4*Delta


    """
    
    R = PolynomialRing(QQ,'G2,G4,G6,Delta') 
    G = R.gens()
    G2 = G[0]
    G4 = G[1]
    G6 = G[2]
    Delta = G[3]
    return Delta * (Diff(G2))**g



#------------------------- check the graphs---------------------


def no_marking_loop_graph(G):
    r"""
    Returns the prestable graph resulting from erasing all marked legs, self loops and repeated edges. 

    INPUT:

    G : Stable Graph.
        StablGraph object from admcycles
    
    EXAMPLE::


        sage: from admcycles.gromovwitten.invariants_k3_surface import no_marking_loop_graph
        sage: from admcycles import StableGraph
        sage: G = StableGraph([2,2],[[1,2,6,7],[3,4,5,8,9,10,11]],[(6,8),(7,9),(10,11)])
        sage: no_marking_loop_graph(G)
        [2, 2] [[6], [8]] [(6, 8)]
        sage: G = StableGraph([1,1,1],[[1,2,6,7,12],[3,4,8,9,10,11,13],[5,14,15]],[(6,8),(7,9),(10,11),(12,14),(13,15)])
        sage: no_marking_loop_graph(G)
        [1, 1, 1] [[6, 12], [8, 13], [14, 15]] [(6, 8), (12, 14), (13, 15)]


    """

    legs = G.legs()
    edges = G.edges()

    for i in range(len(legs)): #first we erased the markings and the edges that are loops

        markings = G.list_markings(v=i)
        loops = G.edges_between(i,i)

        for n in markings: #remove the markings
            legs[i].remove(n)

        for h in loops: #remove the loops
            legs[i].remove(h[0])
            legs[i].remove(h[1])
            edges.remove(h)

    for i in range(len(G._genera)): #remove repeated edges between different verteces 
        for j in range(i+1,len(G._genera)):
            edge_ij = G.edges_between(i,j)
            for k in range(1,len(edge_ij)):
                if edge_ij[k] in edges:
                    edges.remove(edge_ij[k])
                else:
                    edges.remove((edge_ij[k][1],edge_ij[k][0]))
                legs[i].remove(edge_ij[k][0])
                legs[j].remove(edge_ij[k][1])

    GG = StableGraph(G._genera,legs,edges)
    return GG

def weight(G,i):
    r"""
    Returns the weigth of the vertex i of the Stable Graph G. If g(i) is 0 the weight is 0. If g(i) is 1 the 
    weight is 1. Otherwise the weight is 2
    """
    if G._genera[i] == 0:
        return 0
    elif G._genera[i] == 1:
        return 1
    else:
        return 2

def edge_vertex(G,v):
    r"""
    Returns the list edges_v of the form [(h1,h2),...] representing the set of edges around the vertex v in 
    the stable graph G suhc that h1 is a half edge at v.
    
    INPUT:

    G : Stable Graph.
        StablGraph object from admcycles

    v : integer.
        Integer 0 <= v <= len(G._genera) representing the vertex v of G.

    """
    edges_v = []
    for l in G._legs[v]:
        for edge in G._edges:
            if edge[0] == l:
                edges_v.append(edge)
            elif edge[1] == l:
                edges_v.append((l,edge[0]))
    return edges_v

def check_total_genus(w,g1,g2):

    if w < 4:  
        return True
    elif g1 >= 2 and g2 == 0 and w-g1+2<4:
        return True 
    elif g1 >= 1 and g2 > 0 and w-g1-2*g2+3<4:
        return True
    else:
        return False


def graph_filter(G):
    r"""
    Returns False if there is a path inside G not repeating vertex and edges with weight >= 4. Otherwise 
    it returns True.  The weight of a path is defined as the sum of the weights of the verteces of the path.

    G : Stable Graph.
        StablGraph object from admcycles

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import graph_filter
        sage: from admcycles import StableGraph
        sage: G = StableGraph([2,2],[[1,2,4,5],[3,6,7,8,9]],[(6,4),(7,5),(8,9)])
        sage: graph_filter(G)
        False
        sage: G = StableGraph([1,1,1],[[1,2,6,7,12],[3,4,8,9,10,11,13],[5,14,15]],[(6,8),(7,9),(10,11),(12,14),(13,15)])
        sage: graph_filter(G)
        True
        sage: G = StableGraph([0,0,1,1,1,1,1,1],[[1,2,3],[6,7,8],[4],[5],[9,10],[11],[12,13],[14]],[(2,4),(3,5),(6,1),(8,9),(10,11),(12,7),(13,14)])
        sage: graph_filter(G)
        False
        sage: G = StableGraph([0,0,1,1,1,1,1,0],[[1,2,3],[6,7,8],[4],[5],[9,10],[11],[12,13],[14,15,16]],[(2,4),(3,5),(6,1),(8,9),(10,11),(12,7),(13,14)])
        sage: graph_filter(G)
        True



    """
    #NOTE: mabybe we should do no_marking_loop_graph(G) from the beginning.
    GG = no_marking_loop_graph(G)
    genera = GG._genera 
    num_big_g = 0 #number of vertices with genus >= 2
    extreme_g = 0 #number of extreme verteces with genus 1
    extreme_g2 = 0 #number of exxtreme verteces with genus >= 2
    total_weight = 0 #total weight of the graph, i.e. sum of the weights of all verteces
    good_vertex = [] #list of verteces with more that 2 edges around them

    for i in range(len(genera)): #compute the above numbers
        if genera[i] >=2:
            num_big_g += 1
            total_weight+=2
            if len(GG._legs[i])==1:
                extreme_g2 +=1
        if num_big_g >= 2: #if there are two verteces with genus >= 2, there exist such a path.
            return False
        elif genera[i] >=1:
            total_weight += 1
            if len(GG._legs[i])==1:
                extreme_g += 1
        if len(GG._legs[i]) > 2:
            good_vertex.append(i)

    if check_total_genus(total_weight,extreme_g,extreme_g2): # if GG satisfy this condition there is no such a path
        return True    

    else:

        m = len(good_vertex)
        good_vertex2 = [(len(G._legs[i]),G._genera[i],good_vertex[i]) for i in range(m)] #NOTE: maybe sum genus and genera
        good_vertex2.sort() #we want to start looking for paths from the vertex with more edges and genera around.

        if m == 0: #if there is no vertex with more that two edges around the total weight is the maximum 
                   #weight a path can reach  and it's reached
            return False

        else:

            for i in range(m): #we have to look on each vertex until we found one path
                               # we fix a vertex and check if there is a path of weight >= 4 passing through that vertex.
                v0 = good_vertex2[len(good_vertex)-1-i][2]

                p_edges = GG.edges() #edges we can use for paths
                p_vertices = [i for i in range(len(GG.genera()))] #verteces we can use for paths
                p_vertices.remove(v0) #erase the vertex where we start
                
                weight_path = found_paths(G,v0,v0,p_edges,p_vertices,0,True) #find the path through v0 recursively
            
                if not weight_path: #if a path was found return False
                    return weight_path

            return True

def found_paths(G,v0,v1,p_edges,p_vertices,w,one_side):
    r"""
    Returns False is there is a path of weight >= 4 connecting v0 and v1. 
    It recursively move from vertex to vertex building the possible path. 

    INPUT:

    G : Stable Graph
        StableGraph object from admcycle. We assume it has no marking legs, self loops or repeated edges.
    
    v0 : integer.
        Integer 0 <= v0 <= len(G._genera) representing the vertex v0 of G.

    v1 : integer.
        Integer 0 <= v1 <= len(G._genera) representing the vertex v1 of G.

    p_edges : List
        list of the form [(h1,h2),...] where (h1,h2) is an edge of G. It represent the edges of G that 
        we can use to continue the path
    
    p_vertices: List
        list of integers [v,...] representing the vertices of G that we can use for building the path.

    w : integer
        integer representing the weight achieved so far in the path.

    one_side : Boolean:
        boolean True-False that represent if we have already go back to the begining of the path and continue 
        in the opposite direction. For calling found_path at first one have to fix a starting vertex v0 = v1. 
        It will follow a path starting at this vertex. One it's finished, we have to check if it can continue 
        the path from v0 in other direction.


    """
    
    if one_side or v0 != v1: #if it's the first time at v0 or v1 is not v0 we update the weight of the path
        w += weight(G,v1)

    if w > 3: #if the weight is greater than 3 we found the path
        return False 

    edges_v = edge_vertex(G,v1)

    for edge in edges_v: #for each possible edge around v1 we apply recursion

        v2 = G.vertex(edge[1])

        if v2 in p_vertices:

            p_edges_aux = copy(p_edges) #erase the next vertex and the edge
            p_vertices_aux = copy(p_vertices)
            p_vertices_aux.remove(v2)
            if edge in p_edges_aux:
                p_edges_aux.remove(edge)
            else:
                p_edges_aux.remove((edge[1],edge[0]))

            result = found_paths(G,v0,v2,p_edges_aux,p_vertices_aux,w,one_side)

            if not result:

                return False 

    if one_side: #if we have not go back to v0 yet we go back

        return found_paths(G,v0,v0,p_edges,p_vertices,w,False)

    return True




#--------------------------------Combinations for splitting axioms--------------------



def is_zero_on_S(L,v0,v):
    r"""
    Returns the boolean True if v = v0, if len(L) < 2, or if the integral of the classes 
    in the list L on S is not zero. Otherwise it returns False.

    INPUT: 

    L : list.
        List of symbolic variables representing the basis of H^{2}(S).
    v0 : integer
         Integer representing the vertex of the stable graph where in the splitting
         formula the reduced class lie.
    v : integer
        Integer representing the vertex of the stable graph where we want to compute the contribution
        inside the splitting formula and where we want to compute the integral on S.

    """
    if v == v0:
        return True
    elif len(L) == 1 or len(L) == 0:
        return True

    elif L == [f,f]:
        return False

    elif L == [s,s] or  L == [s,f] or L == [f,s] or L[0] == L[1]:
        return True
    else:
        return False 


def list_class(n):
    r"""
    Returns the list of generators of the cohommology group H^2(S)
    """
    
    return [s, f, gamma1, gamma2, gamma3, gamma4, gamma5, gamma6, gamma7, gamma8, gamma9, gamma10,gamma11, gamma12, gamma13, gamma14, gamma15, gamma16 ,gamma17, gamma18, gamma19, gamma20]
        
def list_class_pairs(n):
    r"""
    Returns the list of tuples [(gmm_1,gmm_2),...] of tuple of elements of the basis of the cohomology of
    S such that  gmm_1 * gamma_2 = p.
    """

    result = [(1,p),(p,1),(s,f),(f,s),(f,f)]
    L = list_class(n)
    for i in range(2,22):
        result.append((L[i],L[i]))
    return result 



def edge_weight(n):
    r"""
    Returns the weight of an edge, where this weight is defined as 0 if the as 0 if the edge has associated
    class (0,p), one if the class is (gmm_1,gmm_2) for gmm_i in H^2(S), and two if the associated class
    is (p,0).
    """
    if n == 0:
        return 2
    elif n == 1:
        return 1
    else:
        return 0

def cond_stop(i,d0,w,d1,l0,l1):

    if i > d0 or w > d1:
        return False 
    else:
        if l0 == 0 and d0 != i:
            return False 
        elif l1 == 0 and d1 != w:
            return False 
        else:
            return True

def edges_combinations(v,e,d_deg,v_classes,d_edges,left_edges,comb,L_comb):
    r"""
    Returns the list [d,...] of dictionary where each dictionary is of the form 
    {h: ev} where h is a half edge of an edge between two different vertices, and ev 
    is an evaluation class associated to the half edge. The function use recursion, 
    moving from edge to edge until if found all possible distributions of the diagonal
    class along the edges.

    INPUT 

    e : tuple
        tuple (h1,h2) of integers representing an edge of te stable graph.

    d_deg : dictionary 
            dictionary of the form {v: deg,...} where v runs along the vertices of 
            the stable graph and deg is the degree left to fill to reach the respective 
            virtual/reduced dimension.
    
    d_edges : dictionary 
              dictionary of the form {v:[edge,..],...} associating to the vertex v the
              list edges (h1,h2) with h1 leg of v that have not associated evaluation 
              class yet.
    
    left_edges : dictionary
                 dictionary of the form {(h1,h2):(v1,v2),..} whose key are the edges 
                 (h1,h2) with associated evaluation class yet. The value of the dictionary 
                 for (h1,h2) is the tuple (v1,v2) of vertices with h_i half edge of v_i.

    comb : dictionary 
           dictionary of the form {h:eval, ...} where the keys are half edges of the 
           stable graph and the value is the evaluation class associated to the half edge.

    L_comb : List 
             list of dictionaries of the form comb. Each of these dictionaries represent
             a possible distribution of the diagonal class along the edges.

    """
    
    v0 = left_edges[e][0]
    v1 = left_edges[e][1]
    d0 =d_deg[v0]
    d1 = d_deg[v1]

    left_edges2 = copy(left_edges)



    del left_edges2[e] #erase the current edge from the ones we have to analize

    #fix the next edge to analize

    L = [( d_deg[left_edges2[edge][0]]+d_deg[left_edges2[edge][1]]  ,edge ) for edge in left_edges2]
    L.sort()

    #remove the edges form d_edges

    d_edges2 = {v2: [copy(edge) for edge in d_edges[v2]]  for v2 in d_edges}
    d_edges2[v0].remove(e)
    d_edges2[v1].remove((e[1],e[0]))


    for i in [0,1,2]: # i = 0 represent the choice (0,p), i = 2 represent the choice (p,0)
                      # i = 1 represent the choice of (gmm1,gmm2) with both classes in H^2(S)
        w = edge_weight(i)

        l0 = len(d_edges2[v0])
        l1 = len(d_edges2[v1])

        cond = cond_stop(i,d0,w,d1,l0,l1) #check if the current choice fits with the degree axiom at each vertex

        if cond: 
            #update the degree of the vertices
            d_deg2 = copy(d_deg)
            
            d_deg2[v0] = d0 - i 
            d_deg2[v1] = d1 - w

            comb2 = [copy(comb[0]),copy(comb[1])]
            # L_comb2 = copy(L_comb)#NOTE: not using this
            if len(left_edges2) > 0: #if there are more edges, continue recursion

                e2 = L[0][1] #next edge to study

                #update the combination and apply recursion 

                if i == 0:
                    comb2[0][e[0]] = 1
                    comb2[0][e[1]] = p

                    L_comb = L_comb + edges_combinations(v,e2,d_deg2,v_classes,d_edges2,left_edges2,comb2,[])

                elif i == 2:
                    comb2[0][e[0]] = p 
                    comb2[0][e[1]] = 1

                    L_comb = L_comb + edges_combinations(v,e2,d_deg2,v_classes,d_edges2,left_edges2,comb2,[])
                
                else:
                    LL = list_class_pairs(1)[2:]
                    for gmm in LL: #if the choice is i = 1, there are 22 possible choices
                        v_classes2 = {key:copy(v_classes[key]) for key in v_classes}
                        comb3 = [copy(comb[0]),copy(comb[1])]
                        comb3[0][e[0]] = gmm[0]
                        comb3[0][e[1]] = gmm[1]
                        v_classes2[v0].append(gmm[0])
                        v_classes2[v1].append(gmm[1])

                        if gmm == (f,f):
                            comb3[1] = comb3[1] * 2
                        
                        if is_zero_on_S(v_classes2[v0],v0,v) and is_zero_on_S(v_classes2[v1],v1,v):
                            L_comb = L_comb + edges_combinations(v,e2,d_deg2,v_classes2,d_edges2,left_edges2,comb3,[])
                        
            else: #if there are no more edges, we finish the recursion
                #uodate the distribution comb2 and add it to the list of possible distributions
                if i == 0:
                    comb2[0][e[0]] = 1
                    comb2[0][e[1]] = p

                    for vv in v_classes:
                        if v_classes[vv] == [s,s] and vv != v:
                            comb2[1] = comb2[1] * (-2)
                    L_comb.append(comb2)

                    return L_comb

                elif i == 2:
                    comb2[0][e[0]] = p 
                    comb2[0][e[1]] = 1
                    for vv in v_classes:
                        if v_classes[vv] == [s,s] and vv != v:
                            comb2[1] = comb2[1] * (-2)
                    L_comb.append(comb2)

                    return L_comb

                else:

                    LL = list_class_pairs(1)[2:]

                    for gmm in LL:

                        v_classes2 = {key:copy(v_classes[key]) for key in v_classes}
                        comb3 = [copy(comb[0]),copy(comb[1])]
                        comb3[0][e[0]] = gmm[0]
                        comb3[0][e[1]] = gmm[1]
                        v_classes2[v0].append(gmm[0])
                        v_classes2[v1].append(gmm[1])

                        if gmm == (f,f):
                            comb3[1] = comb3[1] * 2
                
                        if is_zero_on_S(v_classes2[v0],v0,v) and is_zero_on_S(v_classes2[v1],v1,v):

                            for vv in v_classes2:
                                if v_classes2[vv] == [s,s] and vv!= v:
                                    comb3[1] = comb3[1] * (-2)

                            L_comb.append(comb3)

                    return L_comb

    return L_comb



def half_edge_dict(G):
    r"""
    Returns the dictionay {h:v,...} where h is a leg of G and v is the vertex where h lies
    """
    return {h:G.vertex(h) for h in G.leglist()}



def eval_vertex(I,v):
    r"""
    Returns the dictionary {l:ev,...} where l is a marked leg and ev is the corresponding 
    evaluation class
    """
    G = I.decstratum_list[0].gamma 

    d = I.eval_dictionary()
    list_markings_v = G.list_markings(v)

    return {l:d[l] for l in list_markings_v}



def kppoly_class_vertex(kpp,G,v):
    r"""
    Returns the tautological corresponding to the part of kpp of the vertex v of G.

    INPUT

    kpp : KappaPsiPolynomial 
          KappaPsiPolynomial object
    
    G : Stable Graph
        StableGraph object

    v : integer
        Integer representing the vertex v of G.

    EXAMPLE::


        sage: from admcycles.gromovwitten.invariants_k3_surface import kppoly_class_vertex
        sage: from admcycles import StableGraph
        sage: from admcycles.admcycles import KappaPsiPolynomial
        sage: G = StableGraph([1,1,1],[[1,2,3],[4,5,6],[7,8]],[(3,4),(6,7)])
        sage: poly = KappaPsiPolynomial([([[1],[1],[]],{1:1,4:1,8:2})],[2])
        sage: kppoly_class_vertex(poly,G,0)
        Graph :      [1] [[1, 2, 3]] []
        Polynomial : 1*(kappa_1^1 )_0 psi_1^1
        sage: kppoly_class_vertex(poly,G,1)
        Graph :      [1] [[1, 2, 3]] []
        Polynomial : 1*(kappa_1^1 )_0 psi_1^1
        sage: kppoly_class_vertex(poly,G,2)
        Graph :      [1] [[1, 2]] []
        Polynomial : 1*psi_2^2

    
    """

    edges_v = G._legs[v]
    edges_v.sort() 

    # we will need to rename the legs from 1 to n(v)
    rename = {edges_v[i]:i+1 for i in range(len(edges_v))}
    new_legs = [rename[key] for key in rename]

    # build the tautological class

    kappas = kpp.monom[0][0][v]
    psi = kpp.monom[0][1]
    coeff = kpp.coeff[0]
    new_psi = {}
    for i in edges_v:
        if i in psi:
            new_psi[rename[i]] = psi[i]
        else:
            new_psi[rename[i]] = 0
    
    new_kpp = KappaPsiPolynomial([([kappas],new_psi)],[1])

    # build the respective trivial stable graph

    new_G = StableGraph([G._genera[v]],[new_legs],[])

    return tautclass([decstratum(new_G,poly = new_kpp)])



def splitting_vertex(I,v,d_deg,d_loop):
    r"""
    Returns the invariant corresponding to the term of the reduced splittinng/reduction axiom for which
    the reduced virtual class lies in the vertex v. We are assuming the the tautological class
    of I has only one decstratum class and its stable graph is not trivial.

    INPUT

    I : GW_class_K3
        GW_class_K3 object representing the GW class which invariant we are applying the axioms
    
    v : Integer
        Integer representing the vertex v of the stable graph of I
    
    d_deg : dictionary
        dictionary {v:(rdeg,vdeg1,vdeg2)...} of the type of the function dimension_filter() of 
        GW_class_K3.
    
    d_loop : dictionary
             dictionary of the form {v:[(h1,h2),...]} of the type of the function loops.
    """


    G = I.decstratum_list[0].gamma 
    # d_degv = {v1:d_deg[v1][2] for v1 in d_deg} #NOTE This is wrogn use the commented aprt below
    # d_degv[v] = d_deg[v][0]
    edges_dict = half_edge_dict(G)

    d_degv = {}

    for v1 in d_deg:
        if v1 == v:
            d_degv[v] = d_deg[v][0]
        else:
            if G._genera[v1] == 0:
                d_degv[v1] =  d_deg[v1][2]
            elif G._genera[v1] == 1:
                d_degv[v1] = d_deg[v1][2]
            else:
                d_degv[v1] = -1

    # new_classes keep the track of the evaluation classes and tautological classes already 
    # assigned to each vertex

    new_classes = {v1:(G._genera[v1],len(G._legs[v1]),eval_vertex(I,v1) ,kppoly_class_vertex(I.decstratum_list[0].poly,G,v1)) for v1 in range(len(G._genera))}

    coeff = 1
    for vv in new_classes:
        if vv!=v:
            coeff = coeff* new_classes[vv][3].evaluate()

    # We compute now the possible choices of classes for the self loops 

    loop_list = []
    for v1 in d_loop:
        loop_list = loop_list + [(v1,loop) for loop in d_loop[v1]]

    L = list_class_pairs(1)
    cart_product = [L for loop in loop_list]

    loop_comb_list = list(cartesian_product(cart_product)) #lsit of possible combintions
    loop_comb =[] #we want to rewrite each combination as a dictionary {half edge: evaluation class}
    
    for comb in loop_comb_list:
        d_loop_comb = [{},1]
        is_zero = True
        for i in range(len(comb)):
            e0 = loop_list[i][1][0]
            e1= loop_list[i][1][1]
            d_loop_comb[0][e0] = comb[i][0]
            d_loop_comb[0][e1] = comb[i][1]
            if (comb[i][0],comb[i][1]) == (f,f):
                if loop_list[i][0] != v:
                    is_zero = False
                    break
                d_loop_comb[1] = d_loop_comb[1] * 2

        if is_zero:
            loop_comb.append(d_loop_comb)

    # now we compute the possible choices of evaluation classes for edges between different vertices
    left_edges = {} #dictionary of the form {(h1,h2):(v1,v2),..} with h_i half edge at v_i
    d_edges = {v1:[] for v1 in range(len(G._genera))} #dictionary of the form {v:[edge,..],...} 

    for e in G._edges: # complete the above dictionary

        v0 = G.vertex(e[0])
        v1 = G.vertex(e[1])

        if v0 != v1:
            left_edges[e] = (v0,v1)
            d_edges[v0].append(e)
            d_edges[v1].append((e[1],e[0]))

    #compute all the possibilities for edges between different vertices
    if len(left_edges) != 0:
        e = list(left_edges)[0]
        v_classes = {}
        for key in d_degv:
            odd_v = []
            for leg in new_classes[key][2]:
                if deg_ev_class(new_classes[key][2][leg]) == 1:
                    odd_v.append(new_classes[key][2][leg])
            v_classes[key] = odd_v

        cond = True
        for vv in v_classes:
            if not is_zero_on_S(v_classes[vv],vv,v):
                cond = False 
                break
        if cond:
           
            
            edge_comb = edges_combinations(v,e,d_degv,v_classes,d_edges,left_edges,[{},1],[])
        else:
            edge_comb = []
    else: 
        edge_comb = [[{},1]]

    L2 = [i for i in range(len(edge_comb))]
    L1 = [i for i in range(len(loop_comb))]
    #compute all the possible combinations

    total_combination = list(cartesian_product([L1,L2]))

    if len(total_combination) == 0:
        return 0
    
    #for each possible combination build the corresponding GW class and compute the invariants

    result = 0

    for comb in total_combination:
        
        #update new_classes 

        d_loop_comb = loop_comb[comb[0]][0]
        d_edges = edge_comb[comb[1]][0]

        for h in d_loop_comb:

            v1 = edges_dict[h]
            new_classes[v1][2][h] = d_loop_comb[h]
        for h in d_edges:

            v1 = edges_dict[h]
            new_classes[v1][2][h] = d_edges[h]
        
        term = loop_comb[comb[0]][1]*edge_comb[comb[1]][1]

        #build the invarinats

        for v1 in range(len(G._genera)):

            if v1 ==v: #the reduced invariant
                ev_classes_v = [(new_classes[v][2][h],0) for h in G._legs[v]] #NOTE: we assume that the legs of G._legs[v] are ordered
                new_GW_class =  GW_class_K3(new_classes[v][0], new_classes[v][1],ev_classes_v, new_classes[v][3])

                term = term * new_GW_class.invariant()

            else: #the virtual invariants 
               
                if G._genera[v1] == 0:
                    term = term * new_classes[v1][3].evaluate()
                else:
                    term = term *24* new_classes[v1][3].evaluate()

        result += term 
    return result



def deg_formula_term(n1,n2,g1,g2,eval_P1,eval_E,eval_S,tau_class):

    r"""
    Returns the product the two relative invariants on P1xE and S relative to E. The relative invariant on P1xE is the 
    corresponding to n1,g1,eval_P1,eval_E, and the spliting of the tautological class tau_class. The relative invariant on S is the 
    corresponding to n2,g2,eval_S, and the spliting of the tautological class tau_class.

    INPUT:
    g1 : integer 
        Integer g1 >= 0 representing the genus of  M_{g1,n1}(P^1xE/0xE,s+hf).

    n1 : integer 
        Integer n1>=0 representing the markings of  M_{g1,n1}(P^1xE/0xE,s+hf).

    g2 : integer 
        Integer g2>=0 representing the genus of  M_{g2,n2}(S/E,s+hf).

    n2 : integer 
        Integer n2>=0 representing the markings of  M_{g2,n2}(S/E,s+hf).

    eval_class_P1: list
        List of length n whose elements are elements of the basis {1,p} of the cohomology of P^1.

    eval_class_E: list
        List of length n whose elements are elements of the basis {1,alpha,beta,omega} of the cohomology of E. 
    
    eval_class_S: list
        List of length n whose elements are elements of the basis {1,s,f,p,gamma_1,...,gamma_20} of the cohomology of S. 
    
    tau_class: tautclass object
        tautclass object from admcycles representing the pullback of the tautological class to M_{g,n}(P^1xE/0xE,1).


    """


    result = 0

    if 2*g1-2+n1+1 <= 0: #unstable case in P1xE, we have to pullback tautological classes through the forgetful morphism

        if tau_class == 1:
            new_tau_class = None 
        
        else:
            if n1 == 0:
                new_tau_class = tau_class.forgetful_pullback([n2+1])
            else:
                new_tau_class = tau_class
        if (g1,n1) == (0,1):
            return 0

        #build the relative Gromov Witten classes
        PxE_class = rel_class_P1xE(g1,n1,eval_P1,eval_E)    
        S_rel_class = rel_GW_class_K3(g2,n2,eval_S,1,new_tau_class,reorder = None)

        #compute the relative invariants

        return  PxE_class.invariant() * S_rel_class.rel_invariant()
    
    elif 2*g2-2+n2+1 <= 0: #unstable case in S
        
        if tau_class == 1:
            new_tau_class = None 
        else:
            if n2 == 0:
                new_tau_class = tau_class.forgetful_pullback([n1+1])
            else:
                new_tau_class = tau_class

        #build the relative classes and compute the relative invariants

        PxE_class = rel_class_P1xE(g1,n1,eval_P1,eval_E,new_tau_class,reorder = True)
        S_rel_class = rel_GW_class_K3(g2,n2,eval_S,1)

        return  PxE_class.invariant() * S_rel_class.rel_invariant()

    # if non of the sides are unstable, we have to pullback through gluing morphisms
    # We construct the stable graph
    
    H1 = [i+1 for i in range(n1)]+[n1+n2+1]
    H2 = [i+1+n1 for i in range(n2)]+[n1+n2+2]
    G = StableGraph([g1,g2],[H1,H2],[(n1+n2+1,n1+n2+2)])

    # Do the pullback through the gluing morphism

    new_tau_class = G.boundary_pullback(tau_class)
    new_tau_list = new_tau_class.terms


    # Compute the relative invariants for each decstratum of the pullback
    
    for term in new_tau_list:
        new_tau_class1  = tautclass([term[0]])
        new_tau_class2 = tautclass([term[1]])
        PxE_class = rel_class_P1xE(g1,n1,eval_P1,eval_E,new_tau_class1,reorder = True)
        S_rel_class = rel_GW_class_K3(g2,n2,eval_S,1,new_tau_class2,reorder = None)

        result +=  PxE_class.invariant() * S_rel_class.rel_invariant()

    return result

def loops(G):
    r"""
    Returns the dictionary {v:[(h1,h2),...]} where v are the vertices of the stable graph G, and 
    [(h1,h2),...] is the list of edges that end and begins at v.


    EXAMPLE::
    
        sage: from admcycles.gromovwitten.invariants_k3_surface import loops
        sage: from admcycles import StableGraph
        sage: G = StableGraph([1,1,1],[[1,2,3],[4,5,6],[7,8,9,10,11]],[(1,2),(3,4),(6,7),(8,9),(10,11)])
        sage: loops(G)
        {0: [(1, 2)], 1: [], 2: [(8, 9), (10, 11)]}

    """

    d_loop = {}
    for v in range(len(G._genera)):
        d_loop[v] = G.edges_between(v,v)
    
    return d_loop




def is_unit_dec(dec):
    r"""
    Returns the Boolean True if the decorated stratum class dec is the unit, or False otherwise. 
    
    """
    result = False
    G = dec.gamma
    kpp = dec.poly
    if len(G._genera) == 1 and len(G._edges) == 0:
        kappas = kpp[0][0][0]
        psi = kpp[0][1]
        for key in psi:
            if psi[key] != 0:
                return False
        for k in kappas:
            if k != 0:
                return False 
        result = True 
            
    return result
        


def is_unit_taut(taut):
    r"""
    Returns the Boolean True if the tautological class taut is the unit, or False otherwise. 

    """


    if taut == 1:
        return True
    elif len(taut.terms) == 1 and is_unit_dec(taut.terms[0]):
        return True      
    return False



def unit_tautring(g,n):
    r"""
    Returns the unit of the tautoligcal ring if 2g-2+n>0 and 1 if 2g-2+n <= 0.

    INPUT:
    g : integer 
        Integer g >= 0 representing the genus of  M_{g,n}.

    n : integer 
        Integer n >= 0 representing the markings of  M_{g,n}.


    """

    if 2*g-2+n <= 0:
        return 1

    else:
        return lambdaclass(0,g,n)
 
def kppoly_deg_vertex(kpp,edges_v, v):
    r"""
    Returns the degree of the part of kpp corresponding to the vertex v.
    
    INPUT

    kpp : KappaPsiPolynomial
          KappaPsiPolynomial object from admcycles.

    edges_v : List
             List of integers representing the legs of the vertex v.
    
    v : integer
        integer representing a vertex of the stable graph of a decstratum whose kppoly is kpp.


    """

    deg = 0

    kappas = kpp.monom[0][0][v]
    psi = kpp.monom[0][1]

    for i in edges_v:
        if i in psi:
            deg += psi[i]
    
    for i in range(len(kappas)):
        deg += (i+1)* kappas[i]
    
    return deg 



 ###Now we define the symbolic variables that denote the basis of the cohomology of S. 
 ### 's' is the class of the section, 'f' the class of the fiber and gamma1,...,gamma20 are the rest of the generators of H^2(S). 
 ### For the unit we will use the integer 1.
 ### For the class of a point we will use the symbolic variable 'p' defined previously

var('s f gamma1 gamma2 gamma3 gamma4 gamma5 gamma6 gamma7 gamma8 gamma9 gamma10')
var('gamma11 gamma12 gamma13 gamma14 gamma15 gamma16 gamma17 gamma18 gamma19 gamma20')


def split_decstratum(dec):
    r"""
    Returns the list of terms of the decorated stratum class dec. 

    EXAMPLE:

        sage: from admcycles.gromovwitten.invariants_k3_surface import split_decstratum
        sage: from admcycles import StableGraph
        sage: from admcycles.admcycles import KappaPsiPolynomial,decstratum
        sage: G = StableGraph([1,1,1],[[1,2,3],[4,5,6],[7,8]],[(3,4),(6,7)])
        sage: kpp = KappaPsiPolynomial([([[1],[1],[]],{1:1,4:1,8:2}),([[],[],[2]],{3:1,4:1,5:2,8:1})],[2,3])
        sage: dec = decstratum(G,poly = kpp)
        sage: split_decstratum(dec)
        [Graph :      [1, 1, 1] [[1, 2, 3], [4, 5, 6], [7, 8]] [(3, 4), (6, 7)]
        Polynomial : 2*(kappa_1^1 )_0 (kappa_1^1 )_1 psi_1^1 psi_4^1 psi_8^2 ,
        Graph :      [1, 1, 1] [[1, 2, 3], [4, 5, 6], [7, 8]] [(3, 4), (6, 7)]
        Polynomial : 3*(kappa_1^2 )_2 psi_3^1 psi_4^1 psi_5^2 psi_8^1 ]
        
    
    """
    result = []
    poly = dec.poly

    for term in poly:
        kp = KappaPsiPolynomial([(term[0],term[1])],[term[2]])
        new_dec = decstratum(dec.gamma, poly = kp)
        result.append(new_dec)

    return result

def deg_ev_class(ev):
    r"""
    Returns the complex degree of a class of the basis of the cohomology of S.

    INPUT:
    ev: symbolic variable
        Symbolic variable denoting a cohomology class 1,s,f,gamma1,...,gamma20,p.

    """
    if ev == 1:
        return 0

    elif ev == p:
        return 2
    
    else:
        return 1

def is_degree_one_class(L):
    r"""
    Returns the boolean True or False whether there is in the list L a evaluation class
    of degree 2. 
    """

    for ev in L:
        if deg_ev_class(ev) == 1:
            return True
    return False


def is_degree_zero_class(L):
    r"""
    Returns the boolean True or False whether there is in the list L a evaluation class
    of degree 0. 
    """

    for ev in L:
        if deg_ev_class(ev) == 0:
            return True
    return False


# def order_descendent_classes(L):
#     ones = []
#     section = []
#     fiber = []
#     gammas = []
#     points = []
#     for tau in L:
#         if tau[0] == 1:
#             ones.append([tau[1],tau[0]])
#         elif tau[0] == s:
#             section.append([tau[1],tau[0]])
#         elif tau[0] == f:
#             fiber.append([tau[1],tau[0]])
#         elif tau[0] == p:
#             points.append([tau[1],tau[0]])
#         else:
#             gammas.append([tau[1],tau[0]])
#     ones.sort()
#     section.sort()
#     fiber.sort()
#     gammas.sort()
#     points.sort()
#     L1 = ones+section+fiber+gammas+points
#     return [ [tau[1],tau[0]] for tau in L1]

class GW_class_K3(object):
    r"""
    
    Gromov Witten class on M_{g,n}(S,--) formed by the evaluation classes and a tautological class. 

    
    Internally, it is represented by:

    g : integer 
        Integer g>0 representing the genus of M_{g,n}(S,--).

    n : integer 
        Integer n>0 representing the number of marked points of M_{g,n}(S,--).
    
    descendent_classes : list
        List of length n whose i-th element is a tuples (delta_i,k_i) where k_i is a non negative integer and delta_i is one of the symbolic 
        variables 1,s,f,gamma_1,...,gamma_20,p. Each of these tuples represent the descendent class tau_{k_i}(delta_i):=psi_i^{k_i}ev_i*(delta_i). 
    
    tau_class : tautclass object
        tautclass object from admcycles representing the pullback of the tautological class to M_{g,n}(S.--).
    
    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import GW_class_K3,s,f,p
        sage: from admcycles import psiclass, kappaclass
        sage: I = GW_class_K3(0,3,[[s,0],[f,0],[1,0]]); I
        Descendent classes:[[s, 0], [f, 0], [1, 0]]
        Tautological class:Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        sage: I = GW_class_K3(2,3,[[s,0],[f,0],[p,0]],psiclass(3,2,3)*kappaclass(1,2,3)); I
        Descendent classes:[[s, 0], [f, 0], [p, 0]]
        Tautological class:Graph :      [2] [[1, 2, 3]] []
        Polynomial : 1*(kappa_1^1 )_0 psi_3^1


    
    """

    def __init__(self, g, n, descendent_classes, tau_class = None ):
        # descendent_classes_ordered = order_descendent_classes(descendent_classes)
        descendent_classes_ordered = descendent_classes
        self.eval_classes = [desc[0] for desc in descendent_classes_ordered]
        self.psi_K3 = [desc[1] for desc in descendent_classes_ordered]
        self.descendent_classes = descendent_classes_ordered

        if tau_class == None:

            if 2*g-2+n <= 0:
                self.tau_class = 1
                self.decstratum_list = [1]

            else:
                self.tau_class = unit_tautring(g,n)
                self.decstratum_list = self.tau_class.terms
        else:
            if tau_class == 1:
                if 2*g-2+n <= 0:
                    self.tau_class = 1
                    self.decstratum_list = [1]

                else:
                    self.tau_class = unit_tautring(g,n)
                    self.decstratum_list = self.tau_class.terms
            else:
                self.tau_class = tau_class.dimension_filter()
                self.decstratum_list = tau_class.terms
        
        self.genus = g
        self.marked_points = n

    
    def __repr__(self):

        return 'Descendent classes: ' + repr(self.descendent_classes) + '\n' + 'Tautological class: '+ repr(self.tau_class)




    def dimension_filter(self):
        r"""

        Returns a new  GW_class_K3 class resulting from erasing from self all the terms whose degree is not equal to the reduced virtual dimension g+n.

        """

        g = self.genus
        n = self.marked_points
        des_classes = self.descendent_classes
        decs = self.decstratum_list

        vdim = g+n  #reduced dimension
        
        deg_ev = 0 #we now compute degree coming from evaluation classes

        for i in range(n):

            ev,k = des_classes[i]
            deg_ev += deg_ev_class(ev)+k
        
        d = vdim - deg_ev #the difference should be the degree coming from the tautological class

        if decs == [1]:  #case without tautological class
            
            if d == 0:
                return self
            
            else:
                return GW_class_K3(g,n,des_classes,tautclass([]))
        
        else:  #case wiht tautological class

            new_decstr_list = []

            for i in range(len(decs)): #we check the degree of each decstratum of the tautological class
                new_dec = decs[i].degree_part(d)

                if  new_dec.poly.monom != []:
                    new_decstr_list.append(new_dec)
            
            #build the new Gromov Witten class

            new_tau_class = tautclass( new_decstr_list)
            new_GW_class = GW_class_K3(g,n,self.descendent_classes,new_tau_class)

            return new_GW_class




    def eval_dictionary(self):
        r"""
        Returns the dictionary {i:ev} where i are the markings of the first decstratum of self, and ev is
        the respective evaluation class. It assume that self.tau_class.terms has only one decstramtum class.
        """
        decs = self.decstratum_list[0] 
        ev_classes = self.eval_classes
        G = decs.gamma 

        L_markings = list(G.list_markings())
        L_markings.sort()
        d = {L_markings[i]:ev_classes[i] for i in range(len(L_markings))}

        return d


    def deg_dict(self):
        r"""
        Returns the  dictionary {v:(rdeg,vdeg1,vdeg2)} where v are the vertices of the stable graph of the first decstratum 
        class of self. For each vertex v, rdeg is the reduced dimension of v minus the degree of the tautological class and the evaluation
        classes correcponding to v. Similarly, vdeg1 is 3g(v)-3+n(v) minus the degree of the tautological class
        corresponding to the vertex v (if g(v) >= 0, it is fixed to be -1). Similarly, vdeg2 is -1 if g(v)>=2, 
        0 minus the degree of the evaluation classes corresponding to v if g(v) = 1, or 2 minusminus the degree of the evaluation classes 
        corresponding to v if g(v) = 0.

        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import  GW_class_K3,s,f,p,gamma1
            sage: from admcycles import StableGraph
            sage: from admcycles.admcycles import KappaPsiPolynomial,decstratum,tautclass
            sage: G = StableGraph([2,1,0],[[1,2,3],[4,5,6],[7,8,9]],[(3,4),(6,7)])
            sage: kpp = KappaPsiPolynomial([([[],[1],[]],{1:1,6:1,8:0})],[1])
            sage: dec = decstratum(G,poly = kpp)
            sage: I = GW_class_K3(3,4,[[s,0],[s,0],[f,0],[gamma1,0],[1,0]],tautclass([dec]))
            sage: I.deg_dict()
            {0: (2, -1, -1), 1: (1, 1, -1), 2: (2, 0, 1)}
            sage: I = GW_class_K3(3,4,[[s,0],[s,0],[1,0],[gamma1,0],[1,0]],tautclass([dec]))
            sage: I.deg_dict()
            {0: (2, -1, -1), 1: (2, 1, 0), 2: (2, 0, 1)}




        """


        decs = self.decstratum_list[0]
        G = decs.gamma
        d_deg = {v:(0,0,0) for v in range(len(G._genera))} #set the initial values of the dictionary
        
        ev_classes = self.eval_classes 
        
        p = decs.poly 
        d_eval = self.eval_dictionary()

        for v in d_deg: #compute the value for each vertex

            deg_eval = 0
            markings_v = G.list_markings(v) 

            for leg in markings_v: #compute the degree associated to evaluation classes 
                deg_eval += deg_ev_class(d_eval[leg])
            
            deg_taut = kppoly_deg_vertex(p,G._legs[v],v) #compute the degree associated to the tautological class

            if G._genera[v] > 1: #compute the virtual dimensions 
                vd1 = -1
                vd2 = -1
            else:
                vd1 = 3*G._genera[v]-3+len(G._legs[v])-deg_taut 
                if G._genera[v] == 0:
                    vd2 = 2-deg_eval 
                else:
                    vd2 = -deg_eval 

            d_deg[v] = (G._genera[v]+G.num_legs(v)-deg_taut-deg_eval,vd1,vd2 ) #update the value

        return d_deg
            


    def splitting(self):
        r"""
        Returns the invariant resulting after applying the splitting/reduced axiom to self. It assumes that
        self.tau_class.terms has only one decstratum class whose Kppoly has only one term and the respective
        stable graph is not trivial.

        """

        G = self.tau_class.terms[0].gamma
        coeff = self.tau_class.terms[0].poly.coeff[0]
        d_deg = self.deg_dict()

        d_loop = loops(G) #each loop add degree 2 to the degree of each vertex

        for v in d_deg: #update d_deg with the degrees comming from loops
            l = 2*len(d_loop[v])
            d_deg[v] = (d_deg[v][0]-l,d_deg[v][1],d_deg[v][2]-l)
        
        A1 = [] #list of vertices with virtual part zero by degree reasons
        B1 =[] #list of vertices with reduced part zero by degree reasons
        B2 = [] #list of vertices not in B2

        for v in d_deg: #fill the above lists
            if d_deg[v][0] < 0:
                B1.append(v)
            else:
                B2.append(v)
            if d_deg[v][1] != 0 and G._genera[v] == 0:
                A1.append(v)
            
            elif d_deg[v][2] < 0 and G._genera[v] == 1:
                A1.append(v)
        if len(A1) > 1: #there are two vertices with virtual part zero, the invariant is zero
            return 0

        elif len(A1) == 1: #if one vertex has virtual part zero it must be in B2, otherwise the invariant vanishes

            if A1[0] in B1:
                return 0
            else: #only one vertex must contribute with the reduced invariant.
                return coeff*splitting_vertex(self,A1[0],d_deg,d_loop) 

        else: #More than one vertex contribute with reduced invariants

            result = 0
            for v in B2:
                result += splitting_vertex(self,v,d_deg,d_loop) #do the respective term of the splitting axiom with reduced contribution on v
            return coeff* result 
            


        
    # def memoize_invariant_K3(function):
    #     r"""

    #     Function for storing a cache of DR_cycle_memory.

    #     """
    #     memo = {}
    #     @wraps(function)
    #     def wrapper(*args):
    #         g = args
    #         if g in memo: 
    #             return memo[g]
    #         else: 
    #             rv = function(*args)
    #             memo[g] = rv
    #             return rv
    #     return wrapper

    # @memoize_invariant_K3
    def invariant(self,h = None):
        r"""
        
        Returns Gromov Witten invariant of self as an element of 1/Delta QMod = 1/Delta Q[G2,G4,G6].
        
        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import GW_class_K3,s,f,p,gamma1
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: I = GW_class_K3(0,0,[])
            sage: I.invariant()
            Delta
            sage: I = GW_class_K3(0,3,[[s,0],[f,0],[s,0]])
            sage: I.invariant()
            528*G2^2*Delta - 48*G2*Delta + 20*G4*Delta + Delta
            sage: I = GW_class_K3(0,3,[[s,0],[f,0],[s,0]])
            sage: I.invariant()
            528*G2^2*Delta - 48*G2*Delta + 20*G4*Delta + Delta
            sage: I = GW_class_K3(1,1,[[1,0]],psiclass(1,1,1)**2)
            sage: I.invariant()
            0
            sage: I = GW_class_K3(1,1,[[s,0]],kappaclass(1,1,1))
            sage: I.invariant()
            44*G2^2*Delta - 2*G2*Delta + 5/3*G4*Delta
            sage: I = GW_class_K3(2,1,[[p,0]],psiclass(1,2,1))
            sage: I.invariant()
            -8/3*G2^3*Delta + 4/3*G2*G4*Delta - 7/360*G6*Delta
            sage: G = StableGraph([1,0,0],[[1,5],[2,6,7],[3,8,4]],[(5,6),(7,8)])
            sage: t = G.boundary_pushforward()
            sage: I = GW_class_K3(1,4,[[1,0],[s,0],[f,0],[s,0]],t)
            sage: I.invariant()
            0
            sage: G = StableGraph([1,0,0],[[1,5],[2,6,7],[3,8,4]],[(5,6),(7,8)])
            sage: t = G.boundary_pushforward()
            sage: I = GW_class_K3(1,4,[[s,0],[s,0],[f,0],[1,0]],t)
            sage: I.invariant()
            -40*G2^3*Delta + 2*G2^2*Delta + 10*G2*G4*Delta - 5/6*G4*Delta + 7/12*G6*Delta

            
        
        """


        R = PolynomialRing(QQ,'G2,G4,G6,Delta') 
        G = R.gens()
        G2 = G[0]
        G4 = G[1]
        G6 = G[2]
        Delta = G[3]

        if h != None:
            gen_series = self.invariant().quo_rem(Delta)[0]
            return coeff_series_delta(h,gen_series)

            
        GW_class = self.dimension_filter() #erased the terms not satisfying the degree axiom

        g = GW_class.genus
        n = GW_class.marked_points
        ev_classes =  GW_class.eval_classes
        des_classes = GW_class.descendent_classes
        tau_class  = GW_class.tau_class
        decstratum_list = GW_class.decstratum_list



        if len(decstratum_list) == 0:
            return 0 

        #We first deal with the base cases of the induction

        elif (g,n) == (g,g) and ev_classes == [p for i in range(n)]: #In this case, we can apply the Yau-Zaslow formula

            return Yau_Zaslow_for(g)

        elif (g,n) ==(0,1): #Apply divisor/string/dilation equation

            desc = des_classes[0]

            if desc[0] == 1 and desc[1] == 1:
                return -2*Yau_Zaslow_for(0)

            elif desc[0] == s and desc[1] == 0:
                return - Yau_Zaslow_for(0) + Diff(Yau_Zaslow_for(0))

            elif desc[0] == f and desc[1] == 0:
                return Yau_Zaslow_for(0)

            else:

                return 0

        elif (g,n) == (0,2): #Apply divisor/string/dilation equation
            desc1 = des_classes[0]
            desc2 = des_classes[1]

            if desc1 == (1,1) or desc2 ==(1,1):

                if desc1 == (1,1) and desc2 ==(1,1):
                    return 2*Yau_Zaslow_for(0)

                else:
                    if desc1[0] == 0:
                        new_desc_list = [desc1]

                    else:
                        new_desc_list =[desc2]

                    new_GW_class =  GW_class_K3(0,1, new_desc_list,tau_class = None)
                    return -new_GW_class.invariant()
                

            elif desc1 == (1,0) or desc2 == (1,0):
                if desc1 == (1,0):
                    new_desc = desc2
                
                else:
                    new_desc = desc1
                
                if new_desc[0] == p or new_desc[1] == 0:
                    return 0
                else:
                    new_GW_class =  GW_class_K3(0,1, [(new_desc[0],0)],tau_class = None)
                    return new_GW_class.invariant()

            elif desc1[1] == 0 and desc2[1] == 0:

                if desc1[0] == p or desc2[0] == p:
                    return 0

                else:
                    if desc1[0] == s and desc2[0] == s:
                        return  -(- Yau_Zaslow_for(0) + Diff(Yau_Zaslow_for(0)))+Diff(- Yau_Zaslow_for(0) + Diff(Yau_Zaslow_for(0)))

                    elif desc1[0] == s and desc2[0] == f:
                        return -Yau_Zaslow_for(0) + Diff(Yau_Zaslow_for(0))
                    
                    elif desc1[0] == f and desc2[0] == s:
                        return -Yau_Zaslow_for(0) + Diff(Yau_Zaslow_for(0))
                    
                    elif desc1[0] == f and desc2[0] == f:
                        return Yau_Zaslow_for(0)

                    else:
                        return 0
        
        elif (g,n) == (0,3): # apply the divisor equation
            i = 0
            cond =  True 
            while i<len(ev_classes) and cond:
                if ev_classes[i] != 1 or ev_classes[i] != p:
                    cond = False 
                i += 1
            if ev_classes[i] == f:
                new_class = GW_class_K3(g,n-1,des_classes[:i]+des_classes[i+1:])
                return new_class.invariant()
            
            elif ev_classes[i] == s:
                new_class = GW_class_K3(g,n-1,des_classes[:i]+des_classes[i+1:])
                inv = new_class.invariant()
                return -inv+Diff(inv)
            
            else:
                return 0
        
        elif (g,n) == (1,0):
            return 0

        elif is_unit_taut(tau_class) and is_degree_zero_class(ev_classes):
            return 0

        elif is_unit_taut(tau_class) and is_degree_one_class(ev_classes):
            return GW_class.divisor_eq()

        else:

            i = 0 
            stop = True

            while i < n and stop:
                if ev_classes[i] == p:
                    stop = False
                i += 1
            
            if stop: #apply Ionel-Getzler vanishing
                return self.G_I_vanishing()

            else: #apply degeneration formula
                result = 0 
                for dec in decstratum_list:
                    list_dec = split_decstratum(dec)
                    for dec2 in list_dec:
                        new_class =  GW_class_K3(g,n,GW_class.descendent_classes,tautclass([dec2]))
                        if is_trivial_graph(dec.gamma) or dec2.poly.deg()+len(dec2.gamma._legs)<g:
                            result += new_class.degeneration_for()
                        else:                         
                            result += new_class.G_I_vanishing()
                return result


    def divisor_eq(self):
        r"""
        Returns the invariant resulting from applying first the divisor equatiation to go down 
        in the recursion. Its assume that the tautological class of self is the unit and
        one of the evaluation classes has degree 2.

        EXAMPLE:: 

            sage: from admcycles.gromovwitten.invariants_k3_surface import GW_class_K3,s,f,p,gamma1
            sage: I = GW_class_K3(0,3,[[s,0],[f,0],[s,0]])
            sage: I. divisor_eq()
            528*G2^2*Delta - 48*G2*Delta + 20*G4*Delta + Delta
            sage: I = GW_class_K3(0,4,[[1,0],[f,0],[s,0],[p,0]])
            sage: I. divisor_eq()
            0
            sage: I = GW_class_K3(1,2,[[gamma1,0],[p,0]])
            sage: I. divisor_eq()
            0
            sage: I = GW_class_K3(1,3,[[s,0],[f,0],[p,0]])
            sage: I. divisor_eq()
            -40*G2^3*Delta + 2*G2^2*Delta + 10*G2*G4*Delta - 5/6*G4*Delta + 7/12*G6*Delta


        """

        ev_classes = self.eval_classes
        des_classes = self.descendent_classes
        coeff = 1
        if self.tau_class != 1:
            coeff = self.tau_class.terms[0].poly.coeff[0]

        for i in range(len(ev_classes)):

            if  deg_ev_class(ev_classes[i]) == 1:
                new_class = GW_class_K3(self.genus,self.marked_points-1,des_classes[:i]+des_classes[i+1:])

                if ev_classes[i] ==  s:
                    return coeff*(-new_class.invariant()+Diff(new_class.invariant()))
                elif ev_classes[i] == f:
                    return coeff*new_class.invariant()
                else:
                    return 0
        return 0 
        

        


    def G_I_vanishing(self):
        r"""
        Returns the invariant of self applying the Ionel -Getzler vanishing to the decorated statum 
        classes with trivial stable graph and then the splitting/reduced axiom to reduced the invariant
        to invariants lower in the recursion. 

        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import GW_class_K3,s,f,p,gamma1
            sage: from admcycles import psiclass, kappaclass,StableGraph
            sage: I = GW_class_K3(0,4,[[1,0],[s,0],[s,0],[f,0]],psiclass(1,0,4))
            sage: I. G_I_vanishing()
            528*G2^2*Delta - 48*G2*Delta + 20*G4*Delta + Delta
            sage: I = GW_class_K3(1,1,[[s,0]],kappaclass(1,1,1))
            sage: I. G_I_vanishing()
            44*G2^2*Delta - 2*G2*Delta + 5/3*G4*Delta
            sage: G = StableGraph([1,0,0],[[1,5],[2,6,7],[3,8,4]],[(5,6),(7,8)])
            sage: t = G.boundary_pushforward()
            sage: I = GW_class_K3(1,4,[[s,0],[1,0],[p,0],[1,0]],t)
            sage: I. G_I_vanishing()
            -40*G2^3*Delta + 2*G2^2*Delta + 10*G2*G4*Delta - 5/6*G4*Delta + 7/12*G6*Delta
            sage: I = GW_class_K3(2,1,[[f,0]],psiclass(1,2,1)*kappaclass(1,2,1))
            sage: I. G_I_vanishing()
            10*G2^2*Delta + 5/6*G4*Delta



        """

        result = 0
        tau_class = self.tau_class
        dec_list = tau_class.terms 

        for dec in dec_list: #we have to deal with each decstratum individually
            G = dec.gamma 
            tau_1 = tautclass([dec])
            if len(G._genera)== 1 and len(G._edges) == 0: #if the stable graph is trivial we express it in terms of the boundary

                tau_2 = express_as_boundary(tau_1)

                new_GW_class = GW_class_K3(self.genus,self.marked_points,self.descendent_classes,tau_2)
                result += new_GW_class.G_I_vanishing()
            
            else: #we apply the reduced versions of the spliting/reduced axioms
                if graph_filter(G): #Check if the invariant is directly zero by the looking at the graph
                    for t in dec.poly : #we have to treat each term of the Kppoly of the decstratum class individualy

                        kpp = KappaPsiPolynomial( [(t[0],t[1])], [t[2]])
                        new_dec = decstratum(G,poly = kpp)
                        taut = tautclass([new_dec])
                        new_GW_class = GW_class_K3(self.genus,self.marked_points,self.descendent_classes,taut)
                        result += new_GW_class.splitting() #apply the splitting/reduced axiom
        return result 

        
    def degeneration_for(self):
        r"""
        
        Returns Gromov Witten invariant of self using the degeneration formula assuming that (g,n)>(0,2) and some evaluation class is the class of a point.. 
        
        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import GW_class_K3,s,f,p,gamma1
            sage: from admcycles import psiclass, kappaclass,StableGraph
            sage: I = GW_class_K3(0,4,[[1,0],[1,0],[s,0],[p,0]],psiclass(1,0,4))
            sage: I.degeneration_for()
            0
            sage: I = GW_class_K3(1,1,[[p,0]])
            sage: I.degeneration_for()
            -2*G2^2*Delta + 5/6*G4*Delta
            sage: I = GW_class_K3(2,1,[[p,0]],psiclass(1,2,1))
            sage: I.degeneration_for()
            -8/3*G2^3*Delta + 4/3*G2*G4*Delta - 7/360*G6*Delta
            sage: I = GW_class_K3(1,2,[[f,0],[p,0]])
            sage: I.degeneration_for()
            -2*G2^2*Delta + 5/6*G4*Delta
            sage: I = GW_class_K3(2,2,[[s,0],[p,0]],psiclass(1,2,2))
            sage: I.degeneration_for()
            -72*G2^4*Delta + 4*G2^3*Delta + 40/3*G2^2*G4*Delta - 5/3*G2*G4*Delta + 25/18*G4^2*Delta + 7/6*G2*G6*Delta

        
        """


        result = 0

        n = self.marked_points
        g = self.genus
        eval_classes = self.eval_classes
        tau_class = self.tau_class

        eval_S = [] #list of evaluation classes that must lie in S.
        eval_P1 = [] #list of evaluation classes that must lie in P1xE (the part of P1).
        eval_E = [] #list of evaluation classes that must lie in P1xE.
        eval_unfix = [] #list of evaluation classes that are not fixed.
        new_order_P1xE = {}
        new_order_S = {}
        new_order_unfix = {}
        dict_unfix = {}

        j1 = 1
        j2 = 1
        j3 = 1
        for i in range(len(eval_classes)): #fill the above lists
            evclass = eval_classes[i]

            if evclass == f:
                new_order_P1xE[i+1] = j1
                j1 += 1

                eval_P1.append(p)
                eval_E.append(1)

            elif evclass == p:
                new_order_P1xE[i+1] = j1
                j1 += 1
                eval_P1.append(p)
                eval_E.append(omega)

            elif evclass == s or evclass == 1:
                new_order_unfix[i+1] = j3
                dict_unfix[j3] = i+1
                j3 += 1
                eval_unfix.append(evclass)

            else:
                new_order_S[i+1] = j2
                j2 += 1
                eval_S.append(evclass)

        l = len(eval_unfix)
       
        new_order = copy(new_order_P1xE)
        if l == 0:
            tau_class1 = deepcopy(tau_class)
            new_order1 = copy(new_order)
            for key in new_order_S:
                new_order1[key] = new_order_S[key] + len(eval_P1)
            tau_class1.rename_legs(new_order1)

        new_order2 = copy(new_order)
        for key in new_order_unfix:
            new_order2[key] = new_order_unfix[key] + len(eval_P1)
        for key in new_order_S:
            new_order2[key] = new_order_S[key] + len(eval_P1) + l
        tau_class2 = deepcopy(tau_class)
        tau_class2.rename_legs(new_order2)

        new_order3 = copy(new_order)
        for key in new_order_S:
            new_order3[key] = new_order_S[key] + len(eval_P1) 
        for key in new_order_unfix:
            new_order3[key] = new_order_unfix[key] + len(eval_P1) +len(eval_S)
        tau_class3 = deepcopy(tau_class)
        tau_class3.rename_legs(new_order3)

                
        for g1 in range(0,g+1): #we begin with the degeneration formula. Split the genus.

            g2 = g-g1
             #NOTE this part can go outside the for loop
            new_eval_P1 = copy(eval_P1)
            new_eval_E = copy(eval_E)
            new_eval_S = copy(eval_S)

            for ev in eval_unfix:
                new_eval_S.append(ev)
                if ev == 1:
                    new_eval_P1.append(1)
                    new_eval_E.append(1)                        

                else:
                    new_eval_P1.append(1)
                    new_eval_E.append(omega)  
            
            #we begin with the splitting of of the evaluation classes.
            
            
            n1 = len(new_eval_P1)
            n2 = len(new_eval_S)

            if l == 0: #Case where all evaluation classes are fixed
                result += deg_formula_term(n1,n2,g1,g2,eval_P1,eval_E,eval_S,tau_class1)
            
            else:
                
                #First we have to do the cases where all the unfix classes goes to one side
                term =  deg_formula_term(n1,len(eval_S),g1,g2,new_eval_P1,new_eval_E,eval_S,tau_class2)

                result += term 

                term = deg_formula_term(len(eval_P1),n2,g1,g2,eval_P1,eval_E,new_eval_S,tau_class3)

                result += term

                if l > 1: 
                    S = OrderedSetPartitions(l,2) #we do the partitions of length two of the list of unfixed classes 

                    for S1,S2 in S: #for each partition split the classes
                        
                        new_order4 = copy(new_order)
                        SS1 = list(S1)
                        for k1 in range(len(SS1)):
                            new_order4[dict_unfix[SS1[k1]]] = k1+1 + len(eval_P1)
                        
                        l2 = len(new_order4)
                        for k2 in new_order_S:
                            new_order4[k2] = l + new_order_S[k2]

                        SS2 = list(S2)
                        l3 = len(new_order4)
                        for k3 in range(len(SS2)):
                            new_order4[dict_unfix[SS2[k3]]] = k3 +1+ l3 
                        tau_class4 = deepcopy(tau_class)
                        tau_class4.rename_legs(new_order4)
                        
                        new_eval_P1 = copy(eval_P1)
                        new_eval_E = copy(eval_E)

                        for i in S1:
                            if eval_unfix[i-1] == 1:
                                new_eval_P1.append(1)
                                new_eval_E.append(1)                        

                            else:
                                new_eval_P1.append(1)
                                new_eval_E.append(omega)  

                        new_eval_S = eval_S +[eval_unfix[j-1] for j in S2]

                        n1 = len(new_eval_P1) 
                        n2 = len(new_eval_S)

                        #construct the two insertions and multiply the invariants
                        term = deg_formula_term(n1,n2,g1,g2,new_eval_P1,new_eval_E,new_eval_S,tau_class4)

                        result += term

        return result




class rel_GW_class_K3(object):
    r"""
    
    Relative Gromov Witten class on M_{g,n}(S/E,(1),--) formed by the evaluation classes, the relative evaluation class and a tautological class. 

    
    Internally, it is represented by:

    g : integer 
        Integer g>0 representing the genus of  M_{g,n}(S/E,(1),--).

    n : integer 
        Integer n>0 representing the number of marked points of M_{g,n}(S/E,(1),--).
    
    eval_classes : list
        List of length n whose elements are elements of the basis {1,s,f,p,gamma_1,...,gamma_20} of the cohomology of S.
    
    rel_eval_class : symbolic variable
        Simbolic variable between 1,alpha,beta,omega, representing an element of the basis {1,alpha,beta,omega} of the cohomology of E.
    
    tau_class : tautclass object
        tautclass object from admcycles representing the pullback of the tautological class to M_{g,n}(S.--).
    
    reorder : NoneType
              NoneType denoting whether the markings of the tautological class are properly ordered
              (the first marking is the corresponding to the relative marking) or not. If not, it rename 
              the legs to be properly ordered.

    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_k3_surface import rel_GW_class_K3,s,f,p,gamma1
        sage: from admcycles import psiclass, kappaclass,StableGraph
        sage: I = rel_GW_class_K3(0,0,[],1); I
        evaluation classes: []
        relative evaluation class: 1
        Tautological class: 1
        sage: I = rel_GW_class_K3(1,1,[s],1,psiclass(1,1,2)); I
        evaluation classes: [s]
        relative evaluation class: 1
        Tautological class: Graph :      [1] [[1, 2]] []
        Polynomial : 1*psi_1^1
        sage: I = rel_GW_class_K3(2,3,[1,s,p],1,kappaclass(1,2,4)); I
        evaluation classes: [1, s, p]
        relative evaluation class: 1
        Tautological class: Graph :      [2] [[1, 2, 3, 4]] []
        Polynomial : 1*(kappa_1^1 )_0
        sage: I = rel_GW_class_K3(1,3,[],1,psiclass(2,1,4)*psiclass(4,1,4),reorder = True); I
        evaluation classes: []
        relative evaluation class: 1
        Tautological class: Graph :      [1] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_3^1 psi_1^1
   
    
    """

    def __init__(self, g, n, eval_classes ,rel_eval_class, tau_class = None,reorder = None):

        self.eval_classes = eval_classes
        self.rel_eval_class = rel_eval_class

        if tau_class == None:

            if 2*g-2+n+1 <= 0:
                self.tau_class = 1
                self.decstratum_list = [1]

            else:
                self.tau_class = unit_tautring(g,n+1)
                self.decstratum_list = self.tau_class.terms
        else:
            if tau_class == 1:
                if 2*g-2+n+1 <= 0:
                    self.tau_class = 1
                    self.decstratum_list = [1]
                else:
                    self.tau_class = unit_tautring(g,n+1)
                    self.decstratum_list = self.tau_class.terms

            else:
                if reorder != None:
                    d = {i+1:i+2 for i in range(n)}
                    d[n+1] = 1
                    tau_class.rename_legs(d)

                self.tau_class = tau_class.dimension_filter()
                self.decstratum_list = tau_class.terms

        self.genus = g
        self.marked_points = n

    
    def __repr__(self):

        return 'evaluation classes: ' + repr(self.eval_classes)+'\n'+'relative evaluation class: '+ repr(self.rel_eval_class)+ '\n' + 'Tautological class: '+ repr(self.tau_class)




    def rel_invariant(self):
        r"""
        
        Returns the relative Gromov Witten invariant of self as an element of 1/Delta QMod = 1/Delta Q[G2,G4,G6].
        
        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_k3_surface import rel_GW_class_K3,s,f,p,gamma1
            sage: from admcycles import psiclass, kappaclass,StableGraph
            sage: I = rel_GW_class_K3(0,0,[],1)
            sage: I.rel_invariant()
            Delta
            sage: I = rel_GW_class_K3(1,1,[s],1,psiclass(1,1,2))
            sage: I.rel_invariant()
            20*G2^2*Delta - G2*Delta + 5/3*G4*Delta
            sage: I = rel_GW_class_K3(1,2,[gamma1,s],1,psiclass(1,1,3))
            sage: I.rel_invariant()
            0
            sage: I = rel_GW_class_K3(1,2,[s,s],1,psiclass(1,1,3))
            sage: I.rel_invariant()
            448*G2^3*Delta - 44*G2^2*Delta + 40*G2*G4*Delta + G2*Delta - 5/3*G4*Delta + 7/6*G6*Delta



        """


        g = self.genus
        n = self.marked_points
        eval_classes =  [f]+self.eval_classes
        tau_class  =self.tau_class

        decstratum_list = self.decstratum_list
        rel_class = self.rel_eval_class
        
        if rel_class != 1: #if the relative condition is not 1 the relative invariant is zero
            return 0
        
        if g == 0 and n == 0: #if (g,n) = (0,0) the relative invariant coincides with the regular invariant
            return Yau_Zaslow_for(0)
        if g == 0 and n == 1:
            I =  GW_class_K3(0,2,[(ev,0) for ev in eval_classes])
            return I.invariant()
        # if (g,n) == (1,0):

        #     v = tau_class.toTautbasis()
        #     return v[0]*bernoulli(2)/2*Delta*(-24)*G2

        #we compute the invariant from the degeneration formula
        #First we need to compute the regular invariant and then rest the part of the degeneration formula where we can apply recursion

        GW_class = GW_class_K3(g,n+1,[(ev,0) for ev in eval_classes],tau_class)
        result = GW_class.invariant()


        
        #NOTE: Need a dimension filter around here.

        #we compute no the terms of degeneration formula lower in the recursion as we did for GW_class_K3

        eval_S = []
        eval_P1 = []
        eval_E = []
        eval_unfix = []
        new_order_P1xE = {1:1}
        new_order_S = {}
        new_order_unfix = {}
        dict_unfix = {}


        j1 = 1
        j2 = 1
        j3 = 1
        for i in range(len(eval_classes)): #fill the above lists
            evclass = eval_classes[i]

            if evclass == f:
                new_order_P1xE[i+1] = j1
                j1 += 1

                eval_P1.append(p)
                eval_E.append(1)

            elif evclass == p:
                new_order_P1xE[i+1] = j1
                j1 += 1
                eval_P1.append(p)
                eval_E.append(omega)

            elif evclass == s or evclass == 1:
                new_order_unfix[i+1] = j3
                dict_unfix[j3] = i+1
                j3 += 1
                eval_unfix.append(evclass)

            else:
                new_order_S[i+1] = j2
                j2 += 1
                eval_S.append(evclass)

        l = len(eval_unfix)
        
        new_order = copy(new_order_P1xE)
        if l == 0:
            tau_class1 = deepcopy(tau_class)
            new_order1 = copy(new_order)
            for key in new_order_S:
                new_order1[key] = new_order_S[key] + len(eval_P1)
            tau_class1.rename_legs(new_order1)

        new_order2 = copy(new_order)
        for key in new_order_unfix:
            new_order2[key] = new_order_unfix[key] + len(eval_P1)
        for key in new_order_S:
            new_order2[key] = new_order_S[key] + len(eval_P1) + l
        tau_class2 = deepcopy(tau_class)
        tau_class2.rename_legs(new_order2)
        
        if len(eval_P1) != 0: #NOTE: this happens always
            new_order3 = copy(new_order)
            for key in new_order_S:
                new_order3[key] = new_order_S[key] + len(eval_P1) 
            for key in new_order_unfix:
                new_order3[key] = new_order_unfix[key] + len(eval_P1) +len(eval_S)
            tau_class3 = deepcopy(tau_class)
            tau_class3.rename_legs(new_order3)




        for g1 in range(0,g+1):

            g2 = g-g1
            
            new_eval_P1 = copy(eval_P1)
            new_eval_E = copy(eval_E)
            new_eval_S = copy(eval_S)

            for ev in eval_unfix:
                new_eval_S.append(ev)
                if ev == 1:
                    new_eval_P1.append(1)
                    new_eval_E.append(1)                        

                else:
                    new_eval_P1.append(1)
                    new_eval_E.append(omega)  
            
            
            l = len(eval_unfix)
            n1 = len(new_eval_P1)
            n2 = len(new_eval_S)
            
            if l == 0:
                if len(eval_P1) != 0:
                    result += -deg_formula_term(n1,n2,g1,g2,eval_P1,eval_E,eval_S,tau_class1)
            else:

                result += -deg_formula_term(n1,len(eval_S),g1,g2,new_eval_P1,new_eval_E,eval_S,tau_class2)
                
                if len(eval_P1) != 0:
                    
                    result += -deg_formula_term(len(eval_P1),n2,g1,g2,eval_P1,eval_E,new_eval_S,tau_class3)
                
                if l > 1:
                    S = OrderedSetPartitions(l,2)

                    for S1,S2 in S:
                        
                        new_order4 = copy(new_order)
                        SS1 = list(S1)
                        for k1 in range(len(SS1)):
                            new_order4[dict_unfix[SS1[k1]]] = k1+1 + len(eval_P1)
                        
                        l2 = len(new_order4)
                        for k2 in new_order_S:
                            new_order4[k2] = l + new_order_S[k2]

                        SS2 = list(S2)
                        l3 = len(new_order4)
                        for k3 in range(len(SS2)):
                            new_order4[dict_unfix[SS2[k3]]] = k3 +1+ l3 
                        tau_class4 = deepcopy(tau_class)
                        tau_class4.rename_legs(new_order4)

                        new_eval_P1 = copy(eval_P1)
                        new_eval_E = copy(eval_E)

                        for i in S1:
                            if eval_unfix[i-1] == 1:
                                new_eval_P1.append(1)
                                new_eval_E.append(1)                        

                            else:
                                new_eval_P1.append(1)
                                new_eval_E.append(omega)  

                        new_eval_S = eval_S +[eval_unfix[j-1] for j in S2]

                        n1 = len(new_eval_P1)
                        n2 = len(new_eval_S)

                        result += -deg_formula_term(n1,n2,g1,g2,new_eval_P1,new_eval_E,new_eval_S,tau_class4)

        return result


# I = GW_class_K3(3,3,[[p,0],[p,0],[p,0]])
# for k in range(10):
#     print(k,'\n',I.invariant(h = k))

# hola
# 

# print(FZreconstruct(1,4,1))
# print(tautgens(1,4,1))
# print(echelon_form_taut_rel(1,4,1))
# print(psiclass(3,1,4).toTautbasis())
# print(psiclass(4,1,4).toTautbasis())
# T = psiclass(3,1,3)
# print(T.forgetful_pullback([4]))
# print('\n \n',T.forgetful_pullback([4])*T.forgetful_pullback([4]))
# print('\n \n',T.forgetful_pullback([4])**2)
# hola

# I =  GW_class_E(1,3,[1,omega,omega],psiclass(1,1,3))
# print(Diff(Delta)*I.invariant())

# t = psiclass(3,1,3).forgetful_pullback([4])#-lambdaclass(1,1,3)
# print(t)
# print(t.terms[1])

# I =  GW_class_E(1,2,[1,omega],kappaclass(1,1,2))

# print(I.invariant())

# hola

# t = kappaclass(1,1,2) - psiclass(2,1,2)
# print(t.toTautbasis())
# I = descendent_GW_class_E([],[],[[0,omega],[2,omega]])
# print(I.connected_invariant())
# hola
# I = descendent_GW_class_E([],[],[[0,1],[0,omega],[0,1],[0,omega],[0,omega],[0,omega]])
# print(I.disconnected_invariant())
# I = descendent_GW_class_E([],[],[[0,alpha],[0,beta],[0,1],[0,omega],[0,omega],[0,omega]])
# print(I.disconnected_invariant())
# I = descendent_GW_class_E([],[],[[1,1],[0,omega],[0,omega],[0,omega]])
# print(I.disconnected_invariant())
# I = descendent_GW_class_E([],[],[[0,1],[1,omega],[0,omega],[0,omega]])
# print(I.disconnected_invariant())

# hola
# I = descendent_GW_class_E([1],[],[[0,1],[0,omega],[0,omega],[0,omega]])
# print(I.connected_invariant())
# hola
# t = psiclass(2,1,3)
# tt = t.rename_legs({3:1,1:2,2:3})
# print(tt)
# hola
# I = rel_GW_class_K3(1,1,[s],1,psiclass(1,1,2))
# # print(I)

# I =  GW_class_E(2,2,[omega,omega],(kappaclass(1,2,2)-psiclass(1,2,2))*(psiclass(1,2,2)-lambdaclass(1,2,2)))
# print(I.invariant())
# hola
# I1 = GW_class_K3(1,3,[[1,0],[p,0],[p,0]])
# i1 = I1.invariant()

# A1 = vector((1,-1))
# t = psiclass(4,1,4)**2-psiclass(4,1,4)*lambdaclass(1,1,4)
# D1 = DR_cycle(1,A1)
# G0 = StableGraph([1,0],[[4,6],[1,2,3,7]],[(6,7)])
# t1 = G0.boundary_pushforward([D1,lambdaclass(0,0,4)])
# t2 = t-t1
# t3 = t2.forgetful_pullback([5])
# print(D1)
# print(t3)
# print(t3.toTautbasis(1,5,2))
# print(len(t3.terms))
# hola 




# t1 = psiclass(1,1,4)**2-lambdaclass(1,1,4)*psiclass(1,1,4)
# t = t1.forgetful_pullback([5])
# print(t.toTautbasis())

# G1 = StableGraph([0,1],[[5,1,6],[4,2,3,7]],[(6,7)])
# kpp = KappaPsiPolynomial([([[],[]],{7:1})],[1])
# dec = decstratum(G1,poly = kpp)
# t2 = psiclass(1,1,5)**2-psiclass(1,1,5)*lambdaclass(1,1,5)
# t3 = tautclass([dec])
# t4 = G1.boundary_pushforward([lambdaclass(0,0,3),lambdaclass(1,1,4)])
# t = t2-t3+t4
# print(t.toTautbasis())
# error 


# t3 = -psiclass(1,1,5)+lambdaclass(1,1,5)

# t4 = G1.boundary_pushforward([lambdaclass(0,0,3)],[-psiclass(4,1,4)*lambdaclass(1,1,5)])
# print(t4.toTautbasis)
# error
# A1 = vector((1,-1))
# A2 = vector((1,0,-1))

# D1 = DR_cycle(1,A1)
# D2 = DR_cycle(1,A2)

# G0 = StableGraph([1,0],[[1,6],[2,3,4,7]],[(6,7)])
# t1 = -G0.boundary_pushforward([D1,lambdaclass(0,0,4)])
# t = t1.forgetful_pullback([5])
# print(t.toTautbasis(1,5,2))

# # G1 = StableGraph([0,1],[[4,5,6],[1,2,3,7]],[(6,7)])
# G2 = StableGraph([1,0],[[1,6],[5,2,3,4,7]],[(6,7)])
# G3 = StableGraph([1,0],[[5,1,6],[4,2,3,7]],[(6,7)])
# # t1 = G1.boundary_pushforward([lambdaclass(0,0,3),tt])
# t2 = G2.boundary_pushforward([D1,lambdaclass(0,0,5)])
# t3 = G3.boundary_pushforward([D2,lambdaclass(0,0,4)])
# t4 =-t2-t3
# print(t4.toTautbasis())

# hola 
# print(kappaclass(1,1,1).forgetful_pullback([2]))

# I2 = rel_class_P1xE(1,1,[p],[omega],kappaclass(1,1,1).forgetful_pullback([2]))
# i2 = I2.invariant()

# I =  GW_class_E(1,2,[1,omega],psiclass(1,1,2))

# print(I.invariant())
# print(I)

# # print("siiu",i1)
# # print("another",i2)

# hola


# I3 = rel_class_P1xE(1,1,[p],[1],psiclass(1,1,2))
# i3 = I3.invariant()
# print(I.rel_invariant())
# print(i1,'\n',i2,'\n',i3)
# print(i1-Delta*i2-Diff(Delta)*i3)

# hola

# print(FZreconstruct(1,3,1))
# T = tautgens(1,3,1)
# print(T)
# print(tautgens(1,3,1))
# print(echelon_form_taut_rel(1,3,1))

# I = GW_class_K3(1,3,[[s,0],[p,0],[1,0]],T[2])
# print("our initial thig",I)
# i = I.invariant()
# print("end",i ,I)
# hola
# # I5 = GW_class_K3(1,2,[[s,0],[p,0]])
# i5 = I5.invariant()
# print("end",i5 )
# I7 = GW_class_K3(1,2,[[f,0],[p,0]])
# i7 = I7.invariant()
# print("end",i7 )
# I6 = GW_class_K3(1,1,[[p,0]])
# i6 = I6.invariant()
# print("end",i6 )
# print(Diff(i6))
# print(Diff(Diff(Diff(Delta))))
# print(Diff(Diff(Delta)))
# print(i7 +Rational(2/24)*(Diff(Diff(Delta))+Diff(Delta)))
# # # print(2*i5 +Rational(2/24)*(Diff(Diff(Diff(Delta)))+Diff(Diff(Delta))))
# hola

# g = 1
# n = 3
# r = 1
# print("g,n,r",g,n,r)


# M = FZreconstruct(g,n,r)
# T = tautgens(g,n,r)
# print(generating_indices(g,n,r))
# print(M)
# print(echelon_form_taut_rel(g,n,r))
# print(T)
# print(M[3])
# print(T[2])
# I5 = GW_class_K3(g,n,[[s,0],[f,0],[s,0]],T[2])
# i5 = I5.invariant()
# print("end",i5 )
# I4  = GW_class_K3(1,3,[[s,0],[f,0],[p,0]])
# i4 = I4.invariant()
# I2 = GW_class_K3(1,3,[[f,0],[f,0],[p,0]])
# i2 = I2.invariant()
# I3 = rel_class_P1xE(1,1,[p],[omega])
# i3 = I3.invariant()*Delta
# print("end",i2 )
# print("end",i4)
# print("end",2*i2+2*i4)
# print(-2*i3+Diff(i3))
# print(i3)
# hola
# I3 = GW_class_K3(g,n,[[s,0],[f,0],[f,0]],T[2])
# i3  = I3.invariant()
# print("end",i3 )
# I1 = GW_class_K3(g,n,[[s,0],[1,0],[p,0]],T[2])
# i1 = I1.invariant()
# I0 = GW_class_K3(g,n,[[s,0],[p,0],[1,0]],T[2])
# i0 = I0.invariant()
# print("end",i1)
# print(i0,'\n',i1,'\n',i2,'\n',i3,'\n',i4,'\n',i5)
# print("hhhahah", i0+i1+i5+i2+2*i3+20*i4)
# hola
# hola


# g = 2
# n = 1
# r = 2
# print("g,n,r",g,n,r)


# M = FZreconstruct(g,n,r)
# T = tautgens(g,n,r)
# print(generating_indices(g,n,r))
# print(M)
# print(echelon_form_taut_rel(g,n,r))
# print(T)
# print(M[11])
# print(T[11])
# I1 = GW_class_K3(1,1,[[p,0]])
# i1 = I1.invariant()
# I2 = GW_class_K3(2,2,[[gamma,0]])
# i2 = I2.invariant()
# print("end",i1)
# print(-i1+Diff(i1))
# hola



# # print(1/24*(26*i1+2*i2+2*i3+2*i5))

# inv = []
# for t in T:
#     I =  GW_class_E(g,n+1,[1,omega,omega],t.forgetful_pullback([3]) )
#     # I1 = rel_class_P1xE(1,2,[1,p],[1,omega],t.forgetful_pullback([3]))
#     inv.append(I.invariant())
# print(inv)
# hola
# I2 = rel_class_P1xE(0,2,[1,p],[1,omega])
# I3 =  rel_GW_class_K3(1,0,[],1,T[0].forgetful_pullback([2]))
# print("I1,I2,I3$",I1,I2,I3)
# i1 = I1.invariant()
# i2 = I2.invariant()
# i3 = I3.rel_invariant()
# print(i1,'\n',i2,'\n',i3)
# print(1/Delta*i1 +i2*i3 )
# hola
# invariants = []

# # I = GW_class_K3(g,n,[[1,0],[p,0]],T[0])
# # print("the invariant",I.invariant())
# # hola
# for i in range(len(T)):
#     I = GW_class_K3(g,n,[[s,0],[gamma1,0],[gamma1,0]],T[i])
#     # print(T[i].forgetful_pullback([3]),'\n',"hohoh")
#     # I =  GW_class_E(g,n+1,[1,omega,omega],T[i].forgetful_pullback([3]) )
#     invariants.append(I.invariant())
#     print('\n','next invariant','\n')

# results = []

# for row  in M:
#     result = 0
#     for i in range(len(row)):
        
#         result += row[i]*invariants[i]
#     print("row", i ,'\n',"invariant:", result)
#     results.append(result)

# print(invariants)
# print(results)
# print(M)
# print(echelon_form_taut_rel(g,n,r))


# hola
# print(4*Diff(Diff(Diff(Delta)))+8*Diff(Diff(Delta))+4*Diff(Delta))
# hola
# I =  descendent_GW_class_E([1],[],[[0,omega],[0,1]])
# print(I.connected_invariant())
# hola
# I =  descendent_GW_class_E([],[],[[0,omega],[0,omega],[2,1],[0,1]])
# # print(I.connected_invariant())
# I =  descendent_GW_class_E([],[],[[1,1],[0,omega]])
# print(I.connected_invariant())

# hola
# I1 = GW_class_E(2,2,[omega,omega],lambdaclass(1,2,2)*psiclass(2,2,2))
# print(I1)

# i1 = I1.invariant()
# print(i1)
# hola
# I1 = GW_class_E(2,2,[omega,omega],psiclass(1,2,2)*psiclass(2,2,2))
# print(I1)

# i1 = I1.invariant()
# print(i1)
# hola
# I2 = GW_class_E(1,2,[omega,1],lambdaclass(1,1,2))
# print(I2)
# i2 = I2.invariant()
# print(i2)
# hola
# print(kappaclass(1,1,1).evaluate())
# print(Diff(Delta))
# print("result ",Delta*i1+Diff(Delta)*i2 )

# i2 = I2.invariant()
# print("invriants",i1,'\n',i2,'\n',i1*i2)
# hola
# print(FZreconstruct(1,1,1))
# print(lambdaclass(1,1,1).toTautbasis())
# print(generating_indices(1,1,1))
# print(tautgens(1,1,1))

# I = rel_GW_class_K3(1,0,[],1,lambdaclass(1,1,1))
# i2 = I.rel_invariant()

# # hola
# I1 =rel_GW_class_K3(1,0,[],1,psiclass(1,1,1))
# i1 = I1.rel_invariant()
# print("jeje",i1)
# hola

# I1 = GW_class_K3(1,1,[[f,0]],psiclass(1,1,1))
# i1 = I1.invariant()
# print(i1)
# # hola
# I3=I = rel_GW_class_K3(1,0,[],1,psiclass(1,1,1))
# i3 = I3.rel_invariant()

# print("chee",i3)
# hhola
# print(echelon_form_taut_rel(1,1,1))
# print(tautgens(1,1,1))
# holi
# G1 = StableGraph([1,1],[[1,3],[2,4]],[(3,4)])
# G2 = StableGraph([1,1],[[3],[1,2,4]],[(3,4)])

# t = G1.boundary_pushforward() + G2.boundary_pushforward() 
# print(t)
# tt = t*(psiclass(1,2,2)-lambdaclass(1,2,2))
# print("\n\n\n ejem\n",tt)

# I2 = GW_class_E(2,2,[omega,omega],tt)
# print(I2)
# i2 = I2.invariant()
# print(i2)
# hola
# G1 = StableGraph([1,1],[[3],[1,4]],[(3,4)])

# t = G1.boundary_pushforward() 
# print("the Tttt",t)

# I5 = rel_class_P1xE(2,1,[p],[omega],t.forgetful_pullback([2]),reorder=True)
# i5 = I5.invariant()
# print(i5)

# hola
# I4 = GW_class_K3(2,1,[[p,0]],t)
# i4  = I4.invariant()
# print(i4)
# hola

# print(i2)
# print(Rational(1/24)*(2*i1+i4+i3))
# hola
# print("cabia")
# hola


# print(i3)
# print(Delta*i3+i1*i2)
# print(I1)()
# print(I2)
# print(I3)
# hola
# t = psiclass(1,2,1).forgetful_pullback([2])
# t.rename_legs({1:2,2:1})
# t1 = tautclass([t.terms[1]])
# t2 = t1*lambdaclass(1,2,2)

# T = tautgens(2,2,2)
# index = generating_indices(2,2,2)
# M = FZreconstruct(2,2,2)
# print(index)
# # t = lambdaclass(0,2,2)
# # for i in range(len(T)):
# #     t+= T[i]*M[20][i]

# # print(t)
# # hola
# taut = []
# invariants = []
# for i in range(len(T)):
#     taut.append(T[i]) 
#     II =  GW_class_E(2,2,[omega,omega],T[i])
#     invariants.append(II.invariant())
# result1 = []
# result2 = []
# result3 = []
# for row in M:
#     result = 0
#     t = lambdaclass(0,2,2)
#     for i in range(len(row)):
#         result = row[i]*invariants[i]
#         if i != 0:
#             t += row[i]*T[i]
#         else :
#             result3.append(row[0]* invariants[0])
#     print("hola",t)

#     II =  GW_class_E(2,2,[omega,omega],t)
#     result2.append(II.invariant())
#     result1.append(result)

# print("check",result1)
# print("chooo",result2)
# print("chooo",result3)
# hola
# hola
# print(t)
# tt= t*(psiclass(1,2,2)-lambdaclass(1,2,2))

# I =  GW_class_E(2,2,[omega,omega],t1*lambdaclass(1,2,2))
# print(I.invariant())
# hola
# I1 = GW_class_K3(0,3,[[f,0],[f,0],[f,0]])
# i1 = I1.invariant()

# I2 = GW_class_K3(0,3,[[f,0],[s,0],[f,0]])
# i2 = I2.invariant()
# print("the invariant",i1)
# print("the invariant",i2)
# print((i1+i2))
# hola
# I3  = GW_class_K3(0,3,[[s,0],[s,0],[f,0]])
# i3  = I3.invariant()
# print("the invariant",i3)
# I4 = GW_class_K3(0,3,[[s,0],[s,0],[s,0]])
# i4 = I4.invariant()
# print("the invariant",i4)
# I5 = GW_class_K3(0,3,[[s,0],[f,0],[f,0]])
# i5 = I5.invariant()
# print("the invariant",i5)
# print(1/24*(2*i1+i2+2*i3+i4+i5))

# print(kappaclass(1,1,1).forgetful_pullback([2]).rename_legs({2:1,1:2}))
# hola
# I1 = GW_class_K3(1,1,[[f,0]],psiclass(1,1,1))
# i1 = I1.invariant()
# print(i1)
# ola
# t = kappaclass(1,2,2)-psiclass(2,2,2)

# I3 = rel_class_P1xE(1,1,[p],[omega],psiclass(1,1,1).forgetful_pullback([2]),reorder = True)
# print(I3)
# i3 = I3.invariant()
# print(i3)
# print(I3)

# hola

# t = (kappaclass(1,2,2)-psiclass(1,2,2))*(psiclass(1,2,2)-lambdaclass(1,2,2))
# I2 = GW_class_E(1,2,[1,omega],psiclass(1,1,2))

# i2 = I2.invariant()
# print("the invariant",'\n',i2)
# print('\n',I2)
# hola

# I2 = GW_class_K3(1,1,[[p,0]])
# i2 = I2.invariant()
# print("the invariant",Diff(i2))
# hola
# T = tautgens(1,1,1)
# print(FZreconstruct(1,1,1))
# I3  = GW_class_K3(1,1,[[f,0]],psiclass(1,1,1))
# i3  = I3.invariant()
# print("the invariant",i3)
# hola
# I4 = GW_class_K3(0,3,[[s,0],[s,0],[s,0]])
# i4 = I4.invariant()
# print("the invariant",i4)
# I5 = GW_class_K3(0,3,[[s,0],[f,0],[f,0]])
# i5 = I5.invariant()
# print("the invariant",i5)

# print(26*i1+2*i2+2*i3+2*i5)
# I1 = GW_class_K3(1,3,[[s,0],[f,0],[p,0]])
# I2 = GW_class_K3(1,3,[[f,0],[f,0],[p,0]])
# print(2*I1.invariant()+2*I2.invariant())
# hola

# a = Diff(Diff(Delta))
# b = Diff(a)
# c = Diff(b)
# print(4*a+8*b+4*c)
# hola
# T = tautgens(1,1,1)
# print(T)
# print(echelon_form_taut_rel(1,1,1))
# hola
# G = StableGraph([0,0],[[2,7,5],[1,8,6]],[(5,6),(7,8)])
# print(no_marking_loop_graph(G))
# jhola
# I = GW_class_E(1,2,[omega,omega])
# print(I.invariant())
# hola
# G1 = StableGraph([1,1],[[1,3],[2,4]],[(3,4)])
# G2 = StableGraph([1,1],[[3],[1,2,4]],[(3,4)])

# t = G1.boundary_pushforward() +G2.boundary_pushforward() 
# print(t)
# tt = t*(psiclass(2,2,2)-lambdaclass(1,2,2))
# t = psiclass(1,1,1).forgetful_pullback([2])
# tt = t.terms
# print(tt[1])
# I = GW_class_E(1,2,[1,omega],tautclass([tt[1]]))
# print(I.invariant())
# hola
# I = rel_GW_class_K3(1,0,[],1,psiclass(1,1,1))
# print(I.rel_invariant())
# hola


# g = 2
# n = 2
# r = 2
# print("g,n,r",g,n,r)

# M = FZreconstruct(g,n,r)
# T = tautgens(g,n,r)

# for i in range(len(T)):
#     print(i,'\n',T[i])

# print(echelon_form_taut_rel(g,n,r))
# # M = echelon_form_taut_rel(g,n,r)
# print(M)

# # hola
# invariants = []


# for i in range(len(T)):
#     I = GW_class_K3(g,n,[[s,0],[s,0]],T[i])
#     print("strart", I)
#     invariants.append(I.invariant())
#     print('\n','next invariant','\n')

# results = []

# for row  in M:
    
#     result = 0
#     for i in range(len(row)):
        
#         result += row[i]*invariants[i]
#     print("row", i ,'\n',"invariant:", result)
#     results.append(result)

# print(invariants)
# for i in range(len(invariants)):
#     print("term", i, '\n',"the inv",invariants[i])
# print("resuilt",results)
# print(M)

# print(echelon_form_taut_rel(g,n,r))
# for i in range(len(T)):
#     print(i,'\n',T[i])
# print(I)
# hola













       





        


























