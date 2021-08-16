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
import time 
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
from sage.combinat.combination import Combinations #combinations
from admcycles.gromovwitten.descendent_invariants_E import*
from admcycles.gromovwitten.qmod_forms import*




var('alpha beta omega')

def sign_class(gmm):
    r"""
    Returns 1 if gmm is an odd class or 0 otherwise.

    """

    if gmm == 1 or gmm == omega:
        return 0
    else:
        return 1

def sign_product_class(L):
    r"""
    Returns 1 if the product of the classes of L has odd degree, or 0 otherwise.

    INPUT: 
    
    L : list
        List [gmm1,gmm2,...] of classes inside {1,alpha,beta,omega} representing the product of
        the respective evaluation classes in the cohomology of Mgn(E,-)

    """

    result = 0 

    for gmm in L:
        result += sign_class(gmm)
        result = result%2
    return result


def sign_prod_tensor(L1,L2):
    r"""
    Returns the exponent of the sign resulting from the product of the classes represented by
    L1 and L2 inside the tensor product cohomology groups.

    INPUT

    L1 : list 
         List  [L11,L12,...] of list L1i. Each L1i is of the same form as the input of sign_product_class

    L1 : list 
         List  [L21,L22,...] of list L1i. Each L2i is of the same form as the input of sign_product_class
    
    """


    sign = 0 

    for i in range(len(L2)-1):
        for j in range(i+1,len(L1)):
            sign += sign_product_class(L1[j])*sign_product_class(L2[i])

    return sign%2



def sign_prod_tensor2(L):
    r"""
    Returns the exponent of the sign arising from the product of the classes inside the list L.

    INPUT:

    L : list
        List of list [L1,...Ln] where each L_i is of the same form as the input of sign_prod_tensor
    
    """

    e = len(L)

    if e == 0 or e == 1:
        return 0

    sign = sign_prod_tensor(L[0],L[1])
    L0 = [L[0][i]+L[1][i] for i in range(len(L[0]))]

    new_L = [L0]+L[2:]
    sign += sign_prod_tensor2(new_L)

    return sign%2



def invariant_construction(dict_inv,comb,L):

    r"""
    Returns the multiplication of invariants corresponding to the end of the recursion
    of "invariant_recursion". From dict_inv and comb, it builds the corresponding
    invariant to every vertix and multiply them.

    INPUT:

    dict_inv: dictionary
              Dictionary of the form {v:[dec_str,ev_class]} where:
                v: vertix of the corresponding General GW class
                dec_str: Decorated stratum class whose graph is the
                        trivial graph at v and the corresponding classes 
                        coming from the General GW class.
                ev_class: Tuple [i,ev] where ev the evaluation classes assign to the leg i of the  trivial graph.
    
    comb: dictionary
          Dictionary of the form {(h1,v1,h2,v2):[gamma_1,gamma_2]}, where (h1,h2) 
          is an edge between v1 and v2, and gamma_i are the evaluation classes we
          assign to the edge (h1,h2).    

    """


    L_aux = [[copy(ll)   for ll in l]   for l in L]


    dict_inv2 = {key:[copy(dict_inv[key][0]),[copy(l) for l in dict_inv[key][1]]] for key in dict_inv}
    
    for key in comb: #we add the classes collected in comb to the classes of dict_inv
        dict_inv2[key[1]][1].append([key[0],comb[key][0]])
        dict_inv2[key[3]][1].append([key[2],comb[key][1]])

        L1 = [[1] for v in dict_inv] 
        L1[key[1]].append(comb[key][0])
        L1[key[3]].append(comb[key][1])
        L_aux.append(L1)

    sign = sign_prod_tensor2(L_aux)



    result = 1
    genera = []

    for v in dict_inv2: #we construct the general GW class and compute the invariants
        ev_class = dict_inv2[v][1]
        ev_aux = []
        j = 1
        for i in range(len(ev_class)):
            if ev_class[i][1] in [alpha,beta]:
                ev_aux.append([ev_class[i][0],ev_class[i][1],j])
                j += 1
        ev_aux.sort()
        sign_perm = Permutation([l[2] for l in ev_aux]).signature()
        ev_class.sort()
        new_ev = [l[1] for l in ev_class]

        dec = dict_inv2[v][0]
        GW_class = GW_class_E(dec.gamma.g(),len(new_ev),new_ev,tautclass([dec]))
        inv_v = GW_class.kappa_reduction()
        result = sign_perm *  result*inv_v
        genera.append(v)
    
    return (-1)**sign* result



def invariant_recursion(dict_inv,vertices,dict_deg,edges,loops,comb,L):

    r"""
    Returns the sum (over all the possible combinations of classes assign 
    to each edge) of the product of the invariant of dict_inv completed by
    the respective classes. This function is called for computing the invariant
    of a general GW class. The recurtion ends when there are no more vertices. 
    In this case we call the function "invariant_construction".

    INPUT:

    dict_inv: dictionary
              Dictionary of the form {v:[dec_str,ev_classes]} where:
                v: vertix of the corresponding General GW class
                dec_str: Decorated stratum class whose graph is the
                        trivial graph at v and the corresponding classes 
                        coming from the General GW class.
                ev_classes: list [i,ev] evaluation classes assign to the trivial graph
                          so far in the recursion. i is the respective leg.

    vertices: List 
              List of integers representing the vertices left for ending the recursion
    
    dict_deg: dictionary
              Dictionary of the form {v:deg} where v is a vertix and deg is the 
              degree left for the insertion to reach the cohomological dimension 
              of var(M)_{g(v),n(V)}
    
    edges: dictionary
           Dictionary of the form {v:[[h1,h2,v2]]} where v is a vertix and (h1,h2) 
           is an edge between v and v2 with v2 != v.
    
    loops: dictionary
           Dictionary of the form {v:[[h1,h2,v]]} where v is a vertix and (h1,h2) 
           is an edge that is a loop at v.

    comb: dictionary
          Dictionary of the form {(h1,v1,h2,v2):[gamma_1,gamma_2]}, where (h1,h2) 
          is an edge between v1 and v2, and gamma_i are the evaluation classes we
          assign to the edge (h1,h2).



    """
    
    if len(vertices) == 0: #recursion ends

        for vert in dict_deg:
            if dict_deg[vert] != 0:
                return 0

        return invariant_construction(dict_inv,comb,L) 

    else:
        v = vertices[0] #vertix where we apply the recursion5tf
        new_vertices = vertices[1:]
        edges_v = edges[v]
        loops_v = loops[v]
        deg = dict_deg[v]
        dict_deg[v] = 0

        #NOTE: THIS CONDITIONAL CAN BE ERASED.
        if deg-2*len(loops[v])<0: #the cohomology degree doesn't agree with the dimension
            return 0
        
        # We compute all the possible was of completing the degree such that it agrees with the dimension.
        Part = Partitions(deg-2*len(loops[v]), max_part=2,max_length=len(edges_v)).list()
        if len(Part) == 0: # if part is of legth 0 means that or the degree is negative or it can't be reach
            
            return 0

         
        if len(Part[0])== 0 and len(Part)==1 and len(loops[v])>0 :#case deg-2*len(loops[v]) is 0 so we only care about loops
            #we want to compute all possible ways of assign the evaluation classes to each loop.
            result = 0
            loop_list = [key for key in loops_v]
            cart = [[(1,omega),(alpha,beta),(beta,alpha), (omega,1)] for i in loop_list]
            loop_comb = list(cartesian_product(cart)) 


            for edge in edges_v: # all edges that are not loops must have class 1 at the vertix
                h = (edge[0],v,edge[1],edge[2])
                comb[h]=[1,omega]
                dict_deg[edge[2]] += -2

            for c in loop_comb: #for every possible assignment we compute the formula
                dict_deg_loop = copy(dict_deg)

                com = copy(comb)
                sign =  0

                for s in range(len(c)):
                    s1 = loop_list[s]
                    
                    if c[s][0] == alpha:
                        sign += 1
                    s2 = (s1[0],v,s1[1],s1[2])

                    com[tuple(s2)] = list(c[s]) # we add the assignments to the dictionary

                inv = invariant_recursion(dict_inv,new_vertices,dict_deg_loop, edges,loops,com,L) #apply recursion 
                result +=  (-1)**sign*inv #we have to take care of some signs

            return result   

        #Now we are in the case where we have different partitions.
        loop_list = [key for key in loops_v]
        cart = [[(1,omega),(alpha,beta),(beta,alpha), (omega,1)] for i in loop_list]
        loop_comb = list(cartesian_product(cart)) #again, the possiblilities for the loops

        result = 0
        for part in Part:

            p0 = len(edges_v) - len(part) #compute number of 0, 1 and 2 in the partition
            j = 0 
            stop = True

            while stop:
                if j >= len(part):
                    stop = False

                elif part[j] != 2:
                    stop = False
                else:
                    j+=1    
            p1 = len(part)-(j)
            p2 = j

            Comb2 = Combinations(range(len(edges_v)),p2) #choose the vertices with omega classes
            
            for comb2 in Comb2:
                dict_deg1 = copy(dict_deg)
                ed_v_aux = copy(edges_v)  #we need to erased the edges associeted to comb2 for the next combination of alphas and betas
                combination = copy(comb) 

                for i in comb2:
                    h = edges_v[i] 
                    h1 = (h[0],v,h[1],h[2]) #NOTE: I think we can erased the edges there
                    combination[h1] = [omega,1] #add the edge to the dictionary
                    ed_v_aux.remove(h) #remove the edge for not be count in the next combination


                Comb1 = Combinations(range(len(ed_v_aux)),p1)

                for comb1 in Comb1:

                    dict_deg2 = copy(dict_deg1) # we need to change the degrees for every combination since we add degree one if we add alpha or beta classes
                    ed_v_aux2 = copy(ed_v_aux)
                    combination2 = copy(combination)
                    ed_alpha = []

                    for l in comb1: #split the vertices in the ones of the combination and the others
                        h = ed_v_aux[l]
                        ed_v_aux2.remove(h)
                        ed_alpha.append(tuple(h))
                    
                    Alpha_Comb = Subsets(ed_alpha) # we have to assign to each of the chosen vertices an alpha class or a beta class
                   
                    for e in ed_v_aux2: # to the rest of the edges we add the class 1 
                        e1 = (e[0],v,e[1],e[2])
                        combination2[e1] = [1,omega]
                        dict_deg2[e[2]]+=-2 #we add an omega class at the other half edge
                                            #NOTE:we could stop the loops if this goes negative
                    
                    for subset in Alpha_Comb: #every possible assignment of alpha and beta classes of comb1 
                        combination3 = copy(combination2)
                        dict_deg3 = copy(dict_deg2)

                        for f in ed_alpha:
                            if f in subset: #if its in the subset, we assign an alpha class
                                f1 = (f[0],v,f[1],f[2])
                                combination3[f1]=[alpha, beta]
                                dict_deg3[f[2]]+=-1 #NOTE:we could stop the loops if this goes negative

                            else: #if it's not in subset, we assign a beta class
                                f1 = (f[0],v,f[1],f[2])
                                combination3[f1]=[beta,alpha]
                                dict_deg3[f[2]]+=-1 #NOTE:we could stop the loops if this goes negative

                        sign = len(subset)#we need to take care of some signs
                        
                        #So far, we have assign the 1, alpha, beta and omega classes to the edges
                        # We need to do now the loops.

                        if len(loop_comb)!= 0: #NOTE: is this conditional required??
                            for comb3 in loop_comb:

                                combination4 = copy(combination3)
                                sign2 = copy(sign)
                                for s in range(len(comb3)):
                                    s1 = loop_list[s]
                                    if comb3[s][0] == alpha: #the alpha assignments needs to change the sign
                                        sign2 +=1
                                    s2 = (s1[0],v,s1[1],s1[2])
                                    combination4[s2] = [comb3[s][0],comb3[s][1]]
                                inv = invariant_recursion(dict_inv,new_vertices,dict_deg3, edges,loops,combination4,L)
                                
                                result += (-1)**sign2* inv
                        else:

                            inv = invariant_recursion(dict_inv,new_vertices,dict_deg3, edges,loops,combination3,L)
                            result += (-1)**sign* inv
        return result
                        

def complete_zeros(decstr_class):
    r"""
    Returns the decorated stratum class decstr_class but adding to the dictionary of psi classes in 
    the Kppoly i:0 for each i that is not in the the dictionary already

    """

    poly = decstr_class.poly
    monom = poly.monom
    coeff = poly.coeff
    gamma = decstr_class.gamma
    new_monom = []

    for term in monom:
        psi = term[1]
        
        for v in gamma._legs:
            for leg in v:
                if leg not in psi:
                    psi[leg] = 0

        new_monom.append((term[0],psi))

    new_poly = KappaPsiPolynomial(new_monom,coeff)
    new_decstr = decstratum(gamma,poly = new_poly)

    return new_decstr 

class GW_class_E(object):
    r"""
    A class in the cohomology of M_g,n of the form a decorated stratum class and a Gromov Witten class. Internally it's represented by:

    g : integer
        non negative integer representing the genus.

    n : integer
        non negative integer representing the number of markings.

    evaluation_class : list
                       list [gamma_1,..,gamma_n] representing the evaluation classes.
    
    tau_class : tautclass object
                tautclass object from admcycles representing the tautological class of the insertion. If it's not given, is choosen to be 
                the unit (in the unstable cases too). 




    EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
        sage: from admcycles import psiclass, kappaclass, StableGraph
        sage: I = GW_class_E(1,1,[omega]); I
        Evaluation classes: [omega]
        Tautological class:
        Graph :      [1] [[1]] []
        Polynomial : 1*
        sage: I = GW_class_E(1,2,[alpha,beta],psiclass(1,1,2)); I
        Evaluation classes: [alpha, beta]
        Tautological class:
        Graph :      [1] [[1, 2]] []
        Polynomial : 1*psi_1^1
        sage: I = GW_class_E(2,2,[omega,1],psiclass(1,2,2)*kappaclass(1,2,2)); I
        Evaluation classes: [omega, 1]
        Tautological class:
        Graph :      [2] [[1, 2]] []
        Polynomial : 1*(kappa_1^1 )_0 psi_1^1


    """

    def __init__(self,g,n, evaluation_class, tau_class= None):

        self.evaluation_class = evaluation_class 
        self.genus = g 
        self.mark_points = n

        if tau_class == None:

            if 2*g-2+n <= 0:
                self.tau_class = [1] #NOTE: change it to be the other way around: tau_class = 1 and decstratum = [1]
                self.decstratum = 1 #NOTE:write invariants on these cases.
            else:
                dec = lambdaclass(0,g,n).terms[0]
                dec1 = complete_zeros(dec)
                self.tau_class = tautclass([dec1]) 
                self.decstratum = self.tau_class.terms[0]
                self.gamma = self.decstratum.gamma
                self.poly = self.decstratum.poly
            
        else:

            new_decs = []
            for decs in tau_class.terms:
                new_decs.append(complete_zeros(decs))

            self.tau_class = tautclass(new_decs)
            if len(self.tau_class.terms) == 0:
                self.decstratum = 0
            else:
                self.decstratum = self.tau_class.terms[0]
                self.gamma = self.decstratum.gamma
                self.poly = self.decstratum.poly

    def __repr__(self):

        return 'Evaluation classes: ' + repr(self.evaluation_class) + '\n' + 'Tautological class: '+'\n'+ repr(self.tau_class)


    def dimension_filter(self):
        r"""
        Returns the GW_class_E resulting from erasing from self the term that do not satisfy the degree axiom.

        """

        g = self.genus
        n = self.mark_points
        tau_class = self.tau_class
        eval_classes = self.evaluation_class


        vdim = 2*(2*g-2+n) # virtual dimension

        # now we compute the degree coming from the evaluation classes

        d_ev = 0

        for i in range(n):
            ev = eval_classes[i]
            if ev == omega:
                d_ev += 2
            elif ev != 1:
                d_ev += 1

    
        if d_ev%2 != 0: #if the degree is odd, it does not satisfy the degree axiom
            return GW_class_E(g,n,eval_classes,[0])

        if tau_class == [1]: # unstable case: 2g-2+n<= 0
            if d_ev == vdim:
                return self
            else:
                return GW_class_E(g,n,eval_classes,[0])
        
        else: #case with tautological classes

            d = vdim - d_ev # degree the tautological class must have
            new_dec_list = []
            
            for dec in tau_class.terms: #check if the decstratum of tau_class satisfy this degree
                new_dec = dec.degree_part(d/2)
                if new_dec != [] or len(new_dec.poly) != 0:
                    new_dec_list.append(new_dec)
                
            #build the new GW_class_E class
            new_class = GW_class_E(g,n,eval_classes, tautclass(new_dec_list))

            return new_class

    def odd_classes(self):
        r"""
        Returns a Boolean True-False. It returns true if the number of alpha classes of self is equal
        to the number of beta classes. It returns False otherwise.
        """

        k = 0
        for ev in  self.evaluation_class:
            if ev == alpha:
                k += 1
            elif ev == beta:
                k += -1
        return k == 0
    

    #NOTE: mark_legs can be improved a lot using admcycles

    def mark_legs(self):

        r"""

        Returns a dictionary whose keys are the vertices of self.gamma and 
        the values a list of the marked legs at that vertix together with the 
        corresponding evaluation class. In other words it returns a dictionary 
        of the form {v:[[mark leg,class]...]}

        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: G = StableGraph([0,1,1],[[1,2,4,5],[3,6,7],[8,9]],[(4,6),(5,8),(7,9)])
            sage: I = GW_class_E(3,3,[1,omega,omega],psiclass(1,3,3)*psiclass(3,3,3)*G.boundary_pushforward())
            sage: I.mark_legs()
            {0: [[1, 1], [2, omega]], 1: [[3, omega]], 2: []}
            sage: G = StableGraph([0,1,0],[[1,2,4,5],[3,6,7],[8,9,10,11]],[(4,6),(5,8),(7,9),(10,11)])
            sage: I = GW_class_E(3,3,[omega,alpha,beta],psiclass(3,3,3)*kappaclass(1,3,3)*G.boundary_pushforward())
            sage: I.mark_legs()
            {0: [[1, omega], [2, alpha]], 1: [[3, beta]], 2: []}
            sage: G = StableGraph([0,1,0,1],[[1,2,4,5],[3,6,7],[8,9,10,11,12,13],[14,15,16]],[(4,6),(5,8),(7,9),(10,11),(14,13)])
            sage: I = GW_class_E(3,6,[omega,alpha,1,beta,1,omega],G.boundary_pushforward())
            sage: I.mark_legs()
            {0: [[1, omega], [2, alpha]],
            1: [[3, 1]],
            2: [[12, beta]],
            3: [[15, 1], [16, omega]]}


        """

        gamma = self.gamma
        ev_classes = self.evaluation_class
        mark_legs = {j :[] for j in range(len(gamma._legs))} #here we can earn a loop
        legs = [copy(gamma._legs[i]) for i in range(len(gamma._legs))]

        for edge in gamma._edges:
            h1,h2 = (-1,-1)
            i = 0 

            while (h1<0 or h2<0) and (i<len(legs)): #remove the edges from the list of legs at ever vertix
                if edge[0] in legs[i]:
                    h1 = 0
                    legs[i].remove(edge[0])
                if edge[1] in legs[i]:
                    h2 = 0
                    legs[i].remove(edge[1])
                i+=1

        ordered_mark_legs = [] #we want the marked legs ordered so that we can assign the respective evaluation class
        
        for i in range(len(legs)):
            for leg in legs[i]:
                ordered_mark_legs.append([leg,i])
        
        ordered_mark_legs.sort() #we order the marked legs
        
        for i in range(len(ev_classes)): #we can earn a loop
            ordered_mark_legs[i] = ordered_mark_legs[i]+[ev_classes[i]]
            j = ordered_mark_legs[i][1]
            mark_legs[j].append([ordered_mark_legs[i][0],ordered_mark_legs[i][2]])
        
        return mark_legs 
    
    #NOTE: this is the above function cleaner

    def mark_legs2(self):

        d = {v:[] for v in range(len(self.gamma._genera))}
        legs = list(self.gamma.list_markings())
        legs.sort()
        ev_dict = {legs[i]:self.evaluation_class[i] for i in range(len(legs))}
        for l in legs:
            v = self.gamma.vertex(l)
            d[v].append([l,ev_dict[l]])
        return d
    
    def sign_order(self,d):
        r"""
        Returns the sign coming from permuting the evaluation classes of self following the order defined by the dictionary d.

        INPUT:

        d : dictionary
            dictionary {1:i_1,...,n:i_n} representing the permutation of the evaluation classes of self.

        """
        
        legs = list(self.gamma.list_markings())
        legs.sort()
        old = []
        for i in range(len(self.evaluation_class)):
            if self.evaluation_class[i] in [alpha,beta]:
                old.append(legs[i])
        new = []
        for v in d:
            for t in d[v]:
                if t[1] in [alpha,beta]:
                    new.append(old.index(t[0])+1)

        return Permutation(new).signature()



    
    def edges_vertix(self):

        r"""
        Returns the pair [edges_vertix,loops_vertix]. Edges_vertix is a
        dictionary of the form {v1:[[h1,h2,v2],...]} where v1 runs over the vertices 
        of self.gamma, v2 is a vertix and (h1,h2) is an edge between v1 and v2. 
        Similarly loops_vertix is a dictionary of the form {v1:[[h1,h2,v1],...]} 
        where now, (h1,h2) is a edge between v1 and itself, i. e. a loop.


        EXAMPLE::
        
            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: G = StableGraph([0,1,1],[[1,2,4,5],[3,6,7],[8,9]],[(4,6),(5,8),(7,9)])
            sage: I = GW_class_E(3,3,[1,omega,omega],psiclass(1,3,3)*psiclass(3,3,3)*G.boundary_pushforward())
            sage: I.edges_vertix()
            [{0: [[4, 6, 1], [5, 8, 2]],
            1: [[6, 4, 0], [7, 9, 2]],
            2: [[8, 5, 0], [9, 7, 1]]},
            {0: [], 1: [], 2: []}]
            sage: G = StableGraph([0,1,0,1],[[1,2,4,5],[3,6,7],[8,9,10,11,12,13],[14,15,16]],[(4,6),(5,8),(7,9),(10,11),(14,13)])
            sage: I = GW_class_E(3,6,[omega,alpha,1,beta,1,omega],G.boundary_pushforward())
            sage: I.edges_vertix()
            [{0: [[4, 6, 1], [5, 8, 2]],
            1: [[6, 4, 0], [7, 9, 2]],
            2: [[8, 5, 0], [9, 7, 1], [13, 14, 3]],
            3: [[14, 13, 2]]},
            {0: [], 1: [], 2: [[10, 11, 2]], 3: []}]
            sage: G = StableGraph([0,1,0,1],[[1,2,4,5,17,18],[3,6,7],[8,9,10,11,12,13],[14,15,16]],[(4,6),(5,8),(7,9),(10,11),(14,13),(17,18)])
            sage: I = GW_class_E(3,6,[omega,alpha,1,beta,1,omega],G.boundary_pushforward())
            sage: I.edges_vertix()
            [{0: [[4, 6, 1], [5, 8, 2]],
            1: [[6, 4, 0], [7, 9, 2]],
            2: [[8, 5, 0], [9, 7, 1], [13, 14, 3]],
            3: [[14, 13, 2]]},
            {0: [[17, 18, 0]], 1: [], 2: [[10, 11, 2]], 3: []}]



        """
        gamma = self.gamma
        edges = gamma._edges
        legs = gamma._legs
        edges_vertix ={i:[] for i in range(len(gamma._genera))}
        loops_vertix = {i:[] for i in range(len(gamma._genera))}
       
        for edge in gamma._edges:
            v1,v2 = (-1,-1)
            i = 0 
            
            while (v1<0 or v2<0) and (i<len(legs)): # look for the vertices of the edge
                if edge[0] in legs[i]:
                    v1 = i
                if edge[1] in legs[i]:
                    v2 = i
                i+=1

            if v1 == v2: #if the edge begins and ends in the same vertix, we add it to loops_vertix
                loops_vertix[v1].append([edge[0],edge[1],v2])

            else: # if its not a loop, we add it to edges_vertix
                edges_vertix[v1].append([edge[0],edge[1],v2])
                edges_vertix[v2].append([edge[1],edge[0],v1])

        return [edges_vertix,loops_vertix]       
                
                    
            

    # def cohomology_degree(self): #NOTE: not used

    #     r"""
    #     Returns a list of integers whose length is the length of the Kppoly of self
    #     and the values the degree cohomological degree of self corresponding to the term
    #     of the kppoly.

    #     """
    #     d1 = 2*(self.genus - 1) #first we fix the degree of the GWclass.

    #     for ev_class in self.evaluation_class:

    #         if ev_class == alpha or ev_class == beta:
    #             d1+= 1
    #         elif ev_class == omega:
    #             d1+=2

    #     p = self.poly 
    #     list_deg = [d1 for i in p[0]] #for every term of the Kppoly, we have to add the degree of the corresponding term
        
    #     for i in range(len(p)):
    #         kappas = p[i][0]
    #         psi_classes = p[i][1]
            
    #         for k in range(len(kappas)):#sum the degree of the kappa classes
    #             for j in range(len(kappas[k])):
    #                 list_deg[i] += 2*j*kappas[k][j]
            
    #         for psi in psi_classes: #sum the degree of the psi classes
    #             list_deg[i] += 2*psi_classes[psi]

    #     return list_deg



    def cohomology_degree_vertix(self):

        r"""
        Returns a dictionary whose keys correspond to the vertices of self.gamma
        and the values are the cohomological degree that is left (possible negative)
        to reach at the vertix the cohomology dimension of var(M)_{g(v),n(v)}. 
        In other words, the dictionary is of the form {v:d_v}, where d_v is 
        2*(2*(g(v)-1)+n(v)) - "deg of the part of dec_str correspoing to v"-
        - "deg of the evaluations classes at the vertix v".

        
        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: I = GW_class_E(2,2,[alpha,beta],psiclass(1,2,2)*psiclass(2,2,2)**2)
            sage: I.cohomology_degree_vertix()
            {0: 0}
            sage: I = GW_class_E(2,2,[alpha,beta],psiclass(1,2,2)*psiclass(2,2,2))
            sage: I.cohomology_degree_vertix()
            {0: 2}
            sage: G = StableGraph([1,1],[[1,2,4],[3,5]],[(4,5)])
            sage: I = GW_class_E(2,3,[omega,alpha,beta],psiclass(3,2,3)*psiclass(2,2,3)*G.boundary_pushforward())
            sage: I.cohomology_degree_vertix()
            {0: 1, 1: 1}
            sage: G = StableGraph([0,1,0,1],[[1,2,4,5,17,18],[3,6,7],[8,9,10,11,12,13],[14,15,16]],[(4,6),(5,8),(7,9),(10,11),(14,13),(17,18)])
            sage: I = GW_class_E(3,6,[omega,alpha,1,beta,1,omega],G.boundary_pushforward())
            sage: I.cohomology_degree_vertix()
            {0: 5, 1: 6, 2: 7, 3: 4}

        """

        gamma = self.gamma
        p = self.poly.monom[0] #we assume only a monomial
        dict_deg = {i:2*(2*gamma._genera[i]-2+len(gamma._legs[i])) for i in range(len(gamma._genera))}
        mark_legs = self.mark_legs() #we need to know at every vertix the evaluation classes

        for i in range(len(gamma._genera)):
            d = 0

            for leg in mark_legs[i]:#sum the deg of evaluation classes
                if leg[1] == alpha or leg[1] == beta:
                    d+=1
                elif leg[1] == omega:
                    d+=2

            for k in range(len(p[0][i])):#sum the deg of kappa classes
                d += 2*(k+1)*p[0][i][k]

            for leg in gamma._legs[i]:#sum the deg of psi classes
                d += 2* p[1][leg] 

            dict_deg[i] += - d

        return dict_deg


    #NOTE: THIS CAN BE DONE BETTER WITH ADMCYCLES

    def kappa_reduction(self):

        r"""

        Given a general GW class, if the graph of the dec. stratum class is the trivial graph it returns the invariant of the class by applying the recursive formula 
        for erasing the kappa classes of the tau class. If there are only psi classes, apply the respective formula relating the invariang with the insertion of the tipe in 
        invariants_elliptic_curve.

        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass
            sage: I = GW_class_E(1,1,[omega])
            sage: I.kappa_reduction()
            G2
            sage: I = GW_class_E(2,2,[alpha,beta],psiclass(1,2,2)*psiclass(2,2,2)**2)
            sage: I.kappa_reduction()
            3/2*G2^2 + 1/4*G4
            sage: I = GW_class_E(2,2,[omega,1],psiclass(1,2,2)*kappaclass(2,2,2))
            sage: I.kappa_reduction()
            2*G2^2 + 1/3*G4
            sage: I = GW_class_E(2,3,[omega,alpha,beta],psiclass(3,2,3)*kappaclass(1,2,3)**2)
            sage: I.kappa_reduction()
            -78*G2^3 + 55/6*G2*G4 + 49/24*G6


        """

        gamma = self.gamma

        if len(gamma._genera) != 1 or len(gamma._edges)!= 0: # if the decorated stratum class is not  the trivial graph, do again invariant 
            return self.invariant_decstratum()

        else:
            poly = self.poly
            result = 0

            for i in range(len(poly)):
                coeff_poly = poly[i][2]
            
                kappas = poly[i][0][0]
                psiclasses = poly[i][1]

                if sum(kappas)==0:

                    descendent_insertions = []  # constructs the descendent insertion that will give us the invariant
                    legs = gamma._legs[0]
                    legs.sort()

                    for l in range(len(legs)):
                        leg = legs[l]
                        k_l = 0

                        if leg in psiclasses:
                            k_l = psiclasses[leg]
                        eval_class = self.evaluation_class[l] #we assume that the legs of the graph are numbered as 1,...,n
                        
                        descendent_insertions.append([k_l,eval_class])

                    
                    ins = descendent_GW_class_E([],[],descendent_insertions) # creates the insertion it needs to compute                   

                    insert = ins.connected_invariant()
                    result = result + poly[i][2]* insert#do the sum over the polynomial of the decorated stratum class
                
                else: #NOTE: THIS CAN BE DONE BETTER WITH ADMCYCLES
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

                    for i1 in range(len(kappas)): 

                        if aux == 0 and kappas[i1] != 0: #the first non zero kappa class is where we apply the induction
                            aux = 1
                            p = p*(K[i1]-Psi[l2]**(i1+1))**(kappas[i1]-1)*Psi[l2]**(i1+1+1) #the k_a1 is transformed into psi_(n+1)^(a1+1) and we use the formula of the pullback of kappa classes in the rest
                        
                        else:
                            p = p*(K[i1]-Psi[l2]**(i1+1))**(kappas[i1]) # we use formula of the pullback of kappa classes through forgetful morphisms
                    
                    psi_list = []
                    for key in psiclasses: #add the rest of the psi classes
                        psi_list.append((key,psiclasses[key]))

                    psi_list.sort()

                    for j in range(len(psi_list)):
                        p = p*Psi[j]**(psi_list[j][1])
                    coeff = p.dict() #now we want to create the respective KappaPsiPolynomial
                    
                    for key in coeff:

                        monomials = []
                        coefficients = []
                        coefficients.append(coeff[key]) #list of coefficients of the KPpoly
                        kappa_monom = key[:l1] #kappa classes of the monomial as a tuple
                        
                        psi_list = key[l1:]
                        psi_monom = {} #we need psi classes as a dictionary
                        kappa_monom = list(kappa_monom) 

                        for i2 in range(len(psi_list)): # creates the psi classes of the monomial
                            psi_monom[i2+1] = psi_list[i2]

                        monomials.append(([kappa_monom],psi_monom)) #creates the monomial of the KPpoly
                        KPpoly = KappaPsiPolynomial(monomials,coefficients)
                        Gamma = trivgraph(gamma._genera[0], len(gamma._legs[0])+1) #we add a marked point 
                        
                        new_dec = decstratum(Gamma, poly = KPpoly) #creates the new decstratum where we need  to apply induction
                        new_GWclass =  GW_class_E(new_dec.gamma.g(),len(self.evaluation_class)+1,self.evaluation_class +[1],tautclass([new_dec])) #we add to the GW class a new evaluation class using the fundamental class axiom
                        
                        result = result + coeff_poly* new_GWclass.kappa_reduction() #we apply recursion, now we have one psiclass more and a kappa class less
            return result



    #NOTE: add cache function
    def invariant(self,h = None):
        r"""
        Returns the invariant of a General Gromov Witten class as a polynomial 
        in G2, G4 and G6.

        The idea is to implement the general formula recursively working on 
        the vertices. To do so first we collect or the data required to apply 
        the function invariant_recursion. This function will compute all the
        possible combinations for the evaluation classes we need to add at every 
        edge. 

        
        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: I = GW_class_E(1,1,[omega])
            sage: I.invariant()
            G2

            sage: I = GW_class_E(2,2,[alpha,beta],psiclass(1,2,2)*psiclass(2,2,2)**2)
            sage: I.invariant()
            3/2*G2^2 + 1/4*G4

            sage: G = StableGraph([1,1],[[1,2,4],[3,5]],[(4,5)])
            sage: I = GW_class_E(2,3,[omega,alpha,beta],psiclass(3,2,3)*kappaclass(1,2,3)*G.boundary_pushforward())
            sage: I.invariant()
            -2*G2^3 + 5/6*G2*G4

            sage: G = StableGraph([0,1,1],[[1,2,4,5],[3,6,7],[8,9]],[(4,6),(5,8),(7,9)])
            sage: I = GW_class_E(3,3,[omega,alpha,beta],psiclass(3,3,3)*kappaclass(1,3,3)*G.boundary_pushforward())
            sage: I.invariant()
            0

            sage: G = StableGraph([0,1,1],[[1,2,4,5],[3,6,7],[8,9]],[(4,6),(5,8),(7,9)])
            sage: I = GW_class_E(3,3,[1,omega,omega],psiclass(1,3,3)*kappaclass(1,3,3)*G.boundary_pushforward())
            sage: I.invariant()
            16*G2^4 - 50/3*G2^2*G4 + 25/18*G4^2 + 7/12*G2*G6

            sage: G = StableGraph([0,1],[[1,2,4,5],[3,6,7,8,9]],[(4,6),(5,7),(8,9)])
            sage: I = GW_class_E(3,3,[1,omega,omega],psiclass(1,3,3)*kappaclass(1,3,3)*G.boundary_pushforward())
            sage: I.invariant()
            -288*G2^4 + 720*G2^2*G4 + 150*G4^2 - 84*G2*G6



        """

        if h == None:
            new_GW_class = self.dimension_filter() #erase the terms that do not satisfy the degree axiom
            tau_class = new_GW_class.tau_class

            result = 0

            if tau_class.terms == [] or not self.odd_classes(): #in this situation the invariant is zero
                return 0
            
            elif tau_class == [1]: #if there tautological class is 1, move to descendent invariants
                new_class =   descendent_GW_class_E([],[],[[0,ev] for ev in self.evaluation_class])
                return new_class.connected_invariant()
            
            else: #else, compute the invariant term by term 
                for decs in tau_class.terms:
                    for term in decs.poly:
                        new_poly = KappaPsiPolynomial([(term[0],term[1])],[term[2]])
                        new_dec = decstratum(decs.gamma,poly = new_poly)
                        new_class =  GW_class_E(new_GW_class.genus,new_GW_class.mark_points,new_GW_class.evaluation_class,tautclass([new_dec]))
                        i = new_class.invariant_decstratum()
                        result += i
                
                return result
        else:
            
            gen_series = self.invariant()
            return  coeff_series(h,gen_series)



    def invariant_decstratum(self): 

        r"""
        Returns the invariant of a Generañ Gromov Witten class whose tautological class has only
        one decstratum class, as a polynomial in G2, G4 and G6.


        EXAMPLE::

            sage: from admcycles.gromovwitten.invariants_E import GW_class_E,alpha,beta,omega
            sage: from admcycles import psiclass, kappaclass, StableGraph
            sage: I = GW_class_E(2,2,[alpha,beta],psiclass(1,2,2)*psiclass(2,2,2)**2)
            sage: I.invariant_decstratum()
            3/2*G2^2 + 1/4*G4

            sage: G = StableGraph([1,1],[[1,2,4],[3,5]],[(4,5)])
            sage: I = GW_class_E(2,3,[omega,alpha,beta],psiclass(3,2,3)*psiclass(2,2,3)*G.boundary_pushforward())
            sage: I.invariant_decstratum()
            -2*G2^3 + 5/6*G2*G4

            sage: G = StableGraph([0,1,1],[[1,2,4,5],[3,6,7],[8,9]],[(4,6),(5,8),(7,9)])
            sage: I = GW_class_E(3,3,[1,omega,omega],psiclass(1,3,3)*psiclass(3,3,3)*G.boundary_pushforward())
            sage: I.invariant_decstratum()
            4*G2^4 - 10/3*G2^2*G4 + 25/36*G4^2


        """


        
        gamma = self.gamma
        legs = gamma._legs

        if len(self.poly) == 0:
            return 0

        dict_deg = self.cohomology_degree_vertix() # dictionary of the form vertix: cohomology deg left
        edges, loops = self.edges_vertix() # dictionaries of the form v1:[[h1,h2,v2]...] where (h1,h2) is an edge between v1 and v2


        for i in range(len(edges)):#we want to beggin the iteration of the vertix with less legs
            if dict_deg[i]-2*len(loops[i])<0: #if some vertix has already degree bigger than the dimension, the invariant is 0

                return 0


        vertices = [v for v in range(len(legs))] 
        edges_aux ={i:copy(edges[i]) for i in edges} 
        
        #Now we erase the edges that are reapeted
        for v in vertices:
            for edge in edges_aux[v]:
                edges_aux[edge[2]].remove([edge[1],edge[0],v])

        for v in vertices:
            if len(edges_aux[v])== 0 and len(loops[v])==0:
                vertices.remove(v) #If the vertix has no edge, is because we will assign the classes of its edges at the iterations of other edges and it can be remove
        
        comb = {} #In this dictionary we will assign to each edge the respective classe.
                  #It will be of the form {[h1,v1,h2,v2]:[gamma_1,gamma_2]} where (h1,h2) edge from v1 to v2
        #we construct the dec str classes at each vertix

        mark_legs = self.mark_legs()
        dict_inv = {} #dictionary that will assign to every vertix, the tuple [dec_str,ev_classes]
        poly = self.poly[0] # We assume just one monomial
        coeffpoly = poly[2]
        
        for i in range(len(gamma._genera)):
            v_legs =gamma._legs[i]
            v_legs.sort()
            gamma_v = StableGraph([gamma._genera[i]],[v_legs],[])
            kappa = [poly[0][i]]

            psi_classes = {leg:poly[1][leg] for leg in gamma._legs[i]}
            p = kppoly([(kappa,psi_classes)],[1])
            dec_str = decstratum(gamma_v,poly = p)

            ev_classes = [ev_class for ev_class in mark_legs[i]]
            dict_inv[i] = [dec_str,ev_classes]
        
        legs = list(gamma.list_markings())
        legs.sort()
        L = []
        for v in mark_legs:
            L.append( [t[1] for t in mark_legs[v]])
        L = [L]

        coeff = self.sign_order(mark_legs)

        return coeff* coeffpoly* invariant_recursion(dict_inv,vertices,dict_deg,edges_aux,loops, comb,L)

    
    def check_tau_relation(self,r):
        r"""
        Returns whether the invariant of self satisfies the tautological relations of degree r.

        INPUT:

        r : integer
            Non negative integer denoting the degree of the tautological ring where the tautological 
            relations hold.
        
        EXAMPLE::

        sage: from admcycles.gromovwitten.invariants_E import check_tau_relation
        sage: I = GW_class_E(1,3,[omega,1,1])
        sage: I.check_tau_relation(2)
        True

        sage: I = GW_class_E(2,2,[omega,omega])
        safe: I.check_tau_relation(2)
        True
        
        """
        M = FZreconstruct(self.genus,self.mark_points,r)
        T = tautgens(self.genus,self.mark_points,r)
        
        invariants = []
        for t in T:
            new_GW_class = GW_class_E(self.genus,self.mark_points,self.evaluation_class,self.tau_class*t)
            invariants.append(new_GW_class.invariant())

        results = []
        zeros = [0 for i in range(len(M[0]))]

        for row in M:
            result = 0
            for i in range(len(row)):
                result += row[i]*invariants[i]
            if result != 0:
                print("error",row)
                for i in range(len(row)):
                    if row[i] == -1:
                        print(i,T[i],'\n\n',invariants[i],'\n\n',result)

            results.append(result)
        print(invariants,'\n\n\n',results)
        return results == zeros

# The following function compute the expression fof the pushforward of the virtual fundamental class as tautological class.
# We assume that the perfect pairing of the poincare duality restrict to a perfect pairing in the tautological rings.
# 
# There is something weird with the function, we always get its zero. Is this True? Does every invariant whose evaluation classes 
# are 1 vanish?


def vir_class_taut(g,n,h):
    r"""
    Returns the expression of the pushforward of the virtual fundamental class of M_{g,n}(E,h) as tautological class.

    INPUT:

    g : integer
        integer representing the genus of M_{g,n}(E,h).

    n : integer
        integer representing the number of markings of M_{g,n}(E,h). 

    h : integer
        integer representing the effective class of M_{g,n}(E,h).

    """
    
    T1 = tautgens(g,n,g-1)
    T2 = tautgens(g,n,2*g-2+n)
    index1 = generating_indices(g,n,g-1)
    index2 = generating_indices(g,n,2*g-2+n)

        
    invariants = []
    ev = [1 for i in range(n)]

    for index in index2:
        I = GW_class_E(g,n,ev,T2[index])
        invariants.append(I.invariant(h))

    rows = []
    for i in range(len(index1)):

        for j in range(len(index2)):
            t = T1[index1[i]] * T2[index2[j]]
            rows.append(t.evaluate())

    M = matrix(QQ, len(index1),len(index1), rows)
    M_inv = M.inverse()
    v = vector(invariants)

    return M_inv*v

# I =  descendent_GW_class_E([],[],[[1,alpha],[0,beta],[0,omega]])
# print(I.connected_invariant())
# hola

# T = tautgens(2,3,3)
# G = StableGraph([0, 0, 1] ,[[1, 3, 9], [7, 10, 11], [8, 2, 12]] ,[(7, 8), (9, 10), (11, 12)])
# t = G.boundary_pushforward()
# print(t,'\n',T[470])
# I = GW_class_E(2,3,[1,alpha,beta],psiclass(2,2,3)*T[470])
# print('\n\n invariant : ',I.invariant())
# print(I)
# hola

# I = GW_class_E(2,4,[beta,alpha,alpha,beta],psiclass(2,2,4)**2)
# print(I.check_tau_relation(2))
# print(I)
# hola