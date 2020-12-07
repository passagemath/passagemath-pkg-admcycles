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
from admcycles.gromovwitten.invariants_elliptic_curve import insertion
from admcycles.gromovwitten.invariants_elliptic_curve import descent_insertion
from admcycles.gromovwitten.invariants_elliptic_curve import*

#Note: I have implemented only the case in which the Generall GW class is of the form a dec. stratum class times the GW class. I  should define the class in general 
#      as a tautological class and the GW class and then decompose the tau class as sum of stratum classes.

#Note: Until now, the genus was omitted, we where assuming that it was already the correct one. Here the genus comes from the genus of the graph. We should add what 
#      happens if the genus does not corresponds to the correct one.

var('alpha beta omega')

class General_GWclass(object):
    r"""
    A class in the cohomology of M_g,n of the form a decorated stratum class and a Gromov Witten class. Internally it's represented by a list of evaluation classes 
    corresponding to each marked point, and a decorated stratum class as a decstratum object.


    """
    def __init__(self, evaluation_class, decstratum):
        self.evaluation_class = evaluation_class 
        self.mark__points = len(evaluation_class) 
        self.decstratum = decstratum
        self.gamma = decstratum.gamma
        self.poly = decstratum.poly
        #maybe add genera and number of marked points

    def kappa_reduction(self):

        r"""

        Given a general GW class, if the graph of the dec. stratum class is the trivial graph it returns the invariant of the class by applying the recursive formula 
        for erasing the kappa classes of the tau class. If there are only psi classes, apply the respective formula relating the invariang with the insertion of the tipe in 
        invariants_elliptic_curve.

        """

        gamma = self.gamma
        if len(gamma._genera) != 1 or len(gamma._edges)!= 0: # if the decorated stratum class is not  the trivial graph, do again invariant 
            return invariant(self)
        else:
            poly = self.poly
            result = 0
            for i in range(len(poly)):
                print(poly[i])
                kappas = poly[i][0][0]
                psiclasses = poly[i][1]
                print(kappas)
                if sum(kappas)==0:
                     descent_insertions = []  # constructs the descent insertion that will give us the invariant
                     for leg in gamma._legs[0]:
                         psiclass_ins = [leg,0]
                         if leg in psiclasses:
                             psiclass_ins = [leg,psiclasses[leg]]
                         eval_class = self.evaluation_class[leg-1] #we assume that the legs of the graph are numbered as 1,...,n
                         descent_ins = descent_insertion(eval_class,formal_psi_class =psiclass_ins) 
                         descent_insertions.append(descent_ins)
                     ins = insertion([],descent_insertions) # creates the insertion it needs to compute
                     print("insertion",ins.descent_insertions_list)
                     result = result + poly[i][2]*ins.connected_invariant() #do the sum over the polynomial of the decorated stratum class
                else:
                    v1 = [] #we'll create a polynomial ring to where we'll do all the operations with the kappa and psi classes, and then we'll create the respective KappaPsiPolynomial
                    l1 = len(kappas)
                    l2 = len(psiclasses)
                    for l in range(l1): # creates variables representing the kappa classes.
                        v1.append('k'+str(l))
                    for l in range(l2+1): # creates variables representing the psi classes.
                        v1.append('psi'+str(l))
                    Raux = PolynomialRing(QQ,v1) #creates the ring where we are going to do the operations.
                    V = Raux.gens()
                    K = V[:l1]
                    Psi = V[l1:]
                    p = 1 #we'll create a polynomial representing the induction formula for erasing the kappa classes throught the forgetful morphism
                    aux = 0
                    for i in range(len(kappas)): 
                        if aux == 0 and kappas[i] != 0: #the first non zero kappa class is where we apply the induction
                            aux = 1
                            p = p*(K[i]-Psi[l2]**(i))**(kappas[i]-1)*Psi[l2]**(i+1) #the k_a1 is transformed into psi_(n+1)^(a1+1) and we use the formula of the pullback of kappa classes in the rest
                            print("pppp",p)
                        else:
                            p = p*(K[i]-Psi[l2]**(i))**(kappas[i]) # we use formula of the pullback of kappa classes through forgetful morphisms
                    for key in psiclasses: #add the rest of the psi classes
                        p = p*Psi[key-1]**(psiclasses[key])
                    print("poly",p,"\n",p.dict())
                    coeff = p.dict() #now we want to create the respective KappaPsiPolynomial
                    monomials = []
                    coefficients = []
                    for key in coeff:
                        coefficients.append(coeff[key]) #list of coefficients of the KPpoly
                        kappa_monom = key[:l1] #kappa classes of the monomial as a tuple
                        psi_list = key[l1:]
                        psi_monom = {} #we need psi classes as a dictionary
                        kappa_monom = list(kappa_monom) 
                        for i in range(len(psi_list)): # creates the psi classes of the monomial
                            psi_monom[i+1] = psi_list[i]
                        monomials.append(([kappa_monom],psi_monom)) #creates the monomial of the KPpoly
                    KPpoly = KappaPsiPolynomial(monomials,coefficients)
                    Gamma = trivgraph(gamma._genera[0], len(gamma._legs)+1) #we add a marked point 
                    new_dec = decstratum(Gamma, poly = KPpoly) #creates the new decstratum where we need  to apply induction
                    new_GWclass =  General_GWclass(self.evaluation_class +[1],new_dec) #we add to the GW class a new evaluation class using the fundamental class axiom
                    result = result + new_GWclass.kappa_reduction() #we apply recursion, now we have one psiclass more and a kappa class less
            return result


    
    def invariant(self):
        r"""

        Given a General GW class the function compute the invariant of the class by reducing by recursion it to the case of a dec stratum classes with trivial graphs 
        (calling the previous function). To do so, we apply the formula resulting after applying the splitting and reduction axiom. The idea is to list all the possible 
        combinations of classes that we have to add to the formula. This amount is index in the  set {1,alpha,beta,omega}^(#edges of gamma). To avoid unnecessary combination
        of classes, the idea is to compute work on the edges linking two vertices and see there all the possible combinations up  to repetition. 

        For example, if from the vertix v1 to the vertix v2 there are 3 edges (h1,h2,h3) the combination {h1:(1,omega),h2:(1,omega),h3:(alpha,beta)} gives the same term in 
        the sum as {h1:(1,omega),h2:(alpha,beta),h3:(1,omega)}.


        """

        gamma = self.gamma
        edges = gamma._edges
        if len(gamma._edges)== 0: #if the graph is trivial we apply kappa_reduction
            return self.kappa_reduction()
        links = {} #dictionary whose key are going to be pairs of vertices of gamma and their value the list od edges between both vertices
        mark_legs = [copy(legs_v) for legs_v in gamma._legs] #list of legs associated to the marked points
        #print("first",gamma._legs)
        for edge in edges:
            h1 = edge[0]
            h2 = edge[1]
            v1 = -1
            v2 = -1
            i = 0
            while (v1<0 or v2<0) and i<len(gamma._legs): # we find which is the vertices associated to each half edge
                if h1 in gamma._legs[i]:
                    v1 = i
                    mark_legs[i].remove(h1) #remove the half edge from the list of edges
                if h2 in gamma._legs[i]:
                    mark_legs[i].remove(h2) #remove the half edge from the list of edges
                    v2 = i
                i += 1
                #print("mark",mark_legs)
                #print("legs", gamma._legs)
            if (v1,v2) in links: #we add the edge to our dictionary links. case we already have (v1,v2) in links
                links[(v1,v2)] += [[h1,h2]]
            elif (v2,v1) in links: #case (v2,v1) is already in links
                links[(v2,v1)] += [[h2,h1]]
            else: #case nor (v1,v2) neither (v2,v1) are in links
                links[(v1,v2)] = [[h1,h2]]

        #print("second",gamma._legs)
        mark_leg_ord = [] #we need the list of legs ordered so that we can associate properly the corresponding evaluation class
        for i in range(len(mark_legs)):
            mark_leg_ord += [(leg,i) for leg in mark_legs[i]]
        mark_leg_ord.sort() #we order the new list of marked legs
        gamma_classes = [[] for i in gamma._genera] #list of evaluation classes corresponding to every vertix
        #NOTE: I should check what happen to vertices without marked legs. Also some loop can be included in others
        for j in range(len(mark_leg_ord)):
            leg = mark_leg_ord[j]
            gamma_classes[leg[1]].append(self.evaluation_class[j])
        
        ins = {} #dictionary whose keys are going to we the vertices and their values tuples of the form (tau class of the vertix, eval classes corresponding to the vertix )
        #Note: We are assuming that the KPpoly of the dec. str. class is just one term. Try to do the general clase.
        p = self.poly 
        for i in range(len(gamma._genera)):
            k_class = p.monom[0][0][i] #kappa classes of the vertix i
            p_class = {}
            for j in range(len(gamma._legs[i])): #for every leg in i we take it's psi class
                leg = gamma._legs[i][j]
                if leg in p.monom[0][1]:
                    p_class[j+1]=p.monom[0][1][leg]
            kp_poly = KappaPsiPolynomial([([k_class],p_class)],[1]) #create the KPpolynomial 
            gamma_v = trivgraph(gamma._genera[i],len(gamma._legs[i]))
            #print("trivgraph", gamma_v,kp_poly.monom)
            tau_class = decstratum(gamma_v,poly =kp_poly) #create the dec. stratum class
            ins[i] = (tau_class, gamma_classes[i]) #add the vertice to the dictionary
        
        #Now we want to add all the possible evaluation classes coming from applying the splitting axiom and the reduction axiom.
        
        combinations = [] #list of the lists of the same lenght as links such that each term is the list of all possible classes corresponding to the link that 
                          # we have to add following the axioms. This possible classes are as combinations with repetitions of the classes of the basis 
        links_list = list(links) 
        for key in links_list:
            if key[0] ==key[1]: #case of all the loops of a given vertices
                combinations.append( list(combinations_with_replacement([1, alpha], len(links[key])))) #all the possibilities out of repetitions are the combinations 
                                                                                                       #with replacements of {1,alpha} gathered in the number of edges of the link
            else: #case of edges connecting two vertices
                combinations.append( list(combinations_with_replacement([1, alpha, beta, omega], len(links[key]))))#same as before but the cominations runs along the basis

        all_combinations = cartesian_product(combinations) #All the possible evluation classes are the cartisian product of all the lists in combinations
        #print("all",list(all_combinations))
        result = 0 #we have to do now the sum index in the set all_combinations
        for ev_classes in all_combinations:
            coeff = p.coeff[0] 
            ins_aux = {key:ins[key] for key in ins} #copy of ins that we will use to create the corresponding GW invariant attached to each vertix
            for l in range(len(links_list)): #we need to go from each edge in each link to the vertices in order to apply the formula
                v1 = links_list[l][0]
                v2 = links_list[l][1]
                if v1!=v2: #case for links from different vertices
                    n1,n2,n3,n4 = (0,0,0,0) #we need to compute a coefficient corresponding to g^{ij} and the repetitions that we have avoid while doing the combinations
                                            # we need to count the number of time we have each class in the combination
                    for k in ev_classes[l]:
                        if k ==1:
                            n1+=1
                            new_eval = [1,omega] #class that we will add
                        elif k == alpha:
                            n2+=1
                            new_eval = [alpha,beta]
                        elif k == beta:
                            n3+=1
                            new_eval = [beta,alpha]
                        elif k == omega:
                            n4+=1
                            new_eval = [omega,1]
                        ins_aux[v1]=(ins_aux[v1][0],ins_aux[v1][1]+[new_eval[0]]) #we add the classes to the corresponding vertices
                        ins_aux[v2]=(ins_aux[v2][0],ins_aux[v2][1]+[new_eval[1]])
                    coeff = coeff* (-1)**(n2)*factorial(n1+n2+n3+n4)/(factorial(n1)*factorial(n2)*factorial(n3)*factorial(n4)) #coefficient that we need
                else: #case of loops ona vertix
                    n1,n2 = (0,0) #again, we need to compute a coefficient
                    for k in ev_classes[l]:
                        if k ==1:
                            n1+=1
                            new_eval = [1,omega]
                        elif k == alpha:
                            n2+=1
                            new_eval = [alpha,beta]
                        ins_aux[v1]=(ins_aux[v1][0],ins_aux[v1][1]+new_eval[0]) #we add the class to the vertix
                    coeff =2* coeff* (-1)**(n2)*factorial(n1+n2)/(factorial(n1)*factorial(n2)) #coefficient of the term
            invariant = coeff #invariant attached to this combination
            #print(ins_aux)
            for v in ins_aux:  #we have to do the product over all the GW invariants corresponding to each vertix
                ins_v = General_GWclass(ins_aux[v][1],ins_aux[v][0]) #create the GW class
                #print("eval class",ev_classes,"\n", ins_v.evaluation_class,ins_v.gamma)
                invariant = invariant* ins_v.kappa_reduction() 
            #print("inv",invariant)
            result += invariant #sum over every combination
        return result

"""
gamma = StableGraph([3,5], [[1,2,5],[3,4,6]], [(5,6)])
p = kppoly([([[],[]],{1:0,2:0,3:0,4:0,5:0,6:0})],[1])
a = decstratum(gamma,poly = p)
I = General_GWclass([1,omega,omega,omega],a)
print("result", I.invariant())
hola



p = kppoly([([[1,0,1]],{1:0})],[1])
a = decstratum(trivgraph(3,1),poly = p)
I = General_GWclass([omega],a)       
print(I.kappa_reduction())

gamma = StableGraph([3,5], [[1,3],[2]], [(3,2)])
p = kppoly([([[0,1],[]],{1:1,2:1,3:1})],[1])
a = decstratum(gamma,poly = p)
 I = General_GWclass([omega],a) 
print("result",I.invariant())

"""

        
        
        
            
                
        


