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
from sage.combinat.combination import Combinations #combinations
from admcycles.gromovwitten.invariants_elliptic_curve import insertion
from admcycles.gromovwitten.invariants_elliptic_curve import descent_insertion
from admcycles.gromovwitten.invariants_elliptic_curve import*

#Note: I have implemented only the case in which the Generall GW class is of the form a dec. stratum class times the GW class. I  should define the class in general 
#      as a tautological class and the GW class and then decompose the tau class as sum of stratum classes.

#Note: Until now, the genus was omitted, we where assuming that it was already the correct one. Here the genus comes from the genus of the graph. We should add what 
#      happens if the genus does not corresponds to the correct one.

var('alpha beta omega')

def invariant_construction(dict_inv,comb):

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
                ev_class: evaluation classes assign to the trivial graph
    
    comb: dictionary
          Dictionary of the form {(h1,v1,h2,v2):[gamma_1,gamma_2]}, where (h1,h2) 
          is an edge between v1 and v2, and gamma_i are the evaluation classes we
          assign to the edge (h1,h2).    

    """

    dict_inv2 = {key:[copy(dict_inv[key][0]),copy(dict_inv[key][1])] for key in dict_inv}
    
    for key in comb: #we add the classes collected in comb to the classes of dict_inv
        dict_inv2[key[1]][1].append(comb[key][0])
        dict_inv2[key[3]][1].append(comb[key][1])

    result = 1

    for v in dict_inv2: #we construct the general GW class and compute the invariants

        GW_class = General_GWclass(dict_inv2[v][1],dict_inv2[v][0])
        inv_v = GW_class.kappa_reduction()
        result = result*inv_v

    return result



def invariant_recursion(dict_inv,vertices,dict_deg,edges,loops,comb):

    r"""
    Returns the sum (over all the possible combinations of classes assign 
    to each edge) of the product of the invariant of dict_inv completed by
    the respective classes. This function is called for computing the invariant
    of a general GW class. The recurtion ends when there are no more vertices. 
    In this case we call the function "invariant_construction".

    INPUT:

    dict_inv: dictionary
              Dictionary of the form {v:[dec_str,ev_class]} where:
                v: vertix of the corresponding General GW class
                dec_str: Decorated stratum class whose graph is the
                        trivial graph at v and the corresponding classes 
                        coming from the General GW class.
                ev_class: evaluation classes assign to the trivial graph
                          so far in the recursion.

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
        return invariant_construction(dict_inv,comb) 
    else:

        v = vertices[0] #vertix where we apply the recursion5tf
        new_vertices = vertices[1:]
        edges_v = edges[v]
        loops_v = loops[v]
        deg = dict_deg[v]

        #NOTE: THIS CONDITIONAL CAN BE ERASED.
        if deg-2*len(loops[v])<0: #the cohomology degree doesn't agree with the dimension
            return 0
        
        # We compute all the possible was of completing the degree such that it agrees with the dimension.
        Part = Partitions(deg-2*len(loops[v]), max_part=2,max_length=len(edges_v)).list()

        if len(Part) == 0: # if part is of legth 0 means that or the degree is negative or it can't be reach
            return 0

         
        if len(Part[0])== 0 and len(Part)==1:#case deg-2*len(loops[v]) is 0 so we only care about loops
            if len(loops[v])==0:
                return 0
            #NOTE: THIS CONDITIONAL MIGHT BE ERASED 
            else: 
                #we want to compute all possible ways of assign the evaluation classes to each loop.
                
                result = 0
                loop_list = [key for key in loops_v]
                cart = [[(1,omega),(alpha,beta),(beta,alpha), (omega,1)] for i in loop_list]
                loop_comb = cartesian_product(cart).list() 

                for edge in edges_v: # all edges that are not loops must have class 1 at the vertix
                    h = (edge[0],v,edge[1],edge[2])
                    comb[h]=[1,omega]

                for c in loop_comb: #for every possible assignment we compute the formula
                    com = copy(comb)
                    sign =  0
                    for s in range(len(c)):
                        s1 = loop_list[s]
                        if c[s][0] == alpha:
                            sign += 1
                        s2 = (s1[0],v,s1[1],s1[2])
                        com[tuple(s2)] = c[s] # we add the assignments to the dictionary
                    inv = invariant_recursion(dict_inv,new_vertices,dict_deg, edges,loops,com) #apply recursion 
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

                ed_v_aux = copy(edges_v)  #we need to erased the edges associeted to comb2 for the next combination of alphas and betas
                combination = copy(comb) 

                for i in comb2:
                    h = edges_v[i] 
                    h1 = (h[0],v,h[1],h[2]) #NOTE: I think we can erased the edges there
                    combination[h1] = [omega,1] #add the edge to the dictionary
                    ed_v_aux.remove(h) #remove the edge for not be count in the next combination
                
                Comb1 = Combinations(range(len(ed_v_aux)),p1)

                for comb1 in Comb1:

                    dict_deg2 = copy(dict_deg) # we need to change the degrees for every combination since we add degree one if we add alpha or beta classes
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
                                
                                for s in range(len(comb3)):
                                    s1 = loop_list[s]
                                    if comb3[s][0] == alpha: #the alpha assignments needs to change the sign
                                        sign +=1
                                    s2 = (s1[0],v,s1[1],s1[2])
                                    combination4[s2] = [comb3[s]]

                                inv = invariant_recursion(dict_inv,new_vertices,dict_deg3, edges,loops,combination4)
                                result += (-1)**sign* inv
                        else:
                            inv = invariant_recursion(dict_inv,new_vertices,dict_deg3, edges,loops,combination3)
                            result += (-1)**sign* inv

        return result
                        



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
        self.genus = self.gamma.g()
        self.mark_points = len(decstratum.gamma._legs)-2 * len(decstratum.gamma._edges)

    def mark_legs(self):

        r"""

        Returns a dictionary whose keys are the vertices of self.gamma and 
        the values a list of the marked legs at that vertix together with the 
        corresponding evaluation class. In other words it returns a dictionary 
        of the form {v:[[mark leg,class]...]}

        """

        gamma = self. gamma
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
        #for i in range(len(ordered_mark_legs)):
            j = ordered_mark_legs[i][1]
            mark_legs[j].append([ordered_mark_legs[i][0],ordered_mark_legs[i][2]])
        return mark_legs 
    
    def edges_vertix(self):

        r"""
        Returns the pair [edges_vertix,loops_vertix]. Edges_vertix is a
        dictionary of the form {v1:[[h1,h2,v2],...]} where v1 runs over the vertices 
        of self.gamma, v2 is a vertix and (h1,h2) is an edge between v1 and v2. 
        Similarly loops_vertix is a dictionary of the form {v1:[[h1,h2,v1],...]} 
        where now, (h1,h2) is a edge between v1 and itself, i. e. a loop.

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
                
                    
            

    def cohomology_degree(self):

        r"""
        Returns a list of integers whose length is the length of the Kppoly of self
        and the values the degree cohomological degree of self corresponding to the term
        of the kppoly.

        """
        d1 = 2*(self.genus - 1) #first we fix the degree of the GWclass.
        for ev_class in self.evaluation_class:
            if ev_class == alpha or ev_class == beta:
                d1+= 1
            elif ev_class == omega:
                d1+=2
        p = self.poly 
        list_deg = [d1 for i in p[0]] #for every term of the Kppoly, we have to add the degree of the corresponding term
        for i in range(len(p)):
            kappas = p[i][0]
            psi_classes = p[i][1]
            for k in range(len(kappas)):#sum the degree of the kappa classes
                for j in range(len(kappas[k])):
                    list_deg[i] += 2*j*kappas[k][j]
            for psi in psi_classes: #sum the degree of the psi classes
                list_deg[i] += 2*psi_classes[psi]
        return list_deg

    def cohomology_degree_vertix(self):

        r"""
        Returns a dictionary whose keys correspond to the vertices of self.gamma
        and the values are the cohomological degree that is left (possible negative)
        to reach at the vertix the cohomology dimension of var(M)_{g(v),n(v)}. 
        In other words, the dictionary is of the form {v:d_v}, where d_v is 
        2*(2*(g(v)-1)+n(v)) - "deg of the part of dec_str correspoing to v"-
        - "deg of the evaluations classes at the vertix v".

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
                d += 2*k*p[0][i][k]
            for leg in gamma._legs[i]:#sum the deg of psi classes
                d += 2* p[1][leg] 
            dict_deg[i] += - d
        return dict_deg

    #@cache
    def kappa_reduction(self):

        r"""

        Given a general GW class, if the graph of the dec. stratum class is the trivial graph it returns the invariant of the class by applying the recursive formula 
        for erasing the kappa classes of the tau class. If there are only psi classes, apply the respective formula relating the invariang with the insertion of the tipe in 
        invariants_elliptic_curve.

        """

        gamma = self.gamma
        if len(gamma._genera) != 1 or len(gamma._edges)!= 0: # if the decorated stratum class is not  the trivial graph, do again invariant 
            return invariant2(self)
        else:
            poly = self.poly
            result = 0
            list_deg = self.cohomology_degree()
            g = self.genus
            n = self.mark_points
            for i in range(len(poly)):
                if True:#list_deg[i] == 2*(3*g-3+n):#change degrees here
                    kappas = poly[i][0][0]
                    psiclasses = poly[i][1]
                    if sum(kappas)==0:
                        descent_insertions = []  # constructs the descent insertion that will give us the invariant
                        for l in range(len(gamma._legs[0])):
                            leg = gamma._legs[0][l]
                            psiclass_ins = [leg,0]
                            if leg in psiclasses:
                                psiclass_ins = [leg,psiclasses[leg]]
                            eval_class = self.evaluation_class[l] #we assume that the legs of the graph are numbered as 1,...,n
                            descent_ins = descent_insertion(eval_class,formal_psi_class =psiclass_ins) 
                            descent_insertions.append(descent_ins)
                        ins = insertion([],descent_insertions) # creates the insertion it needs to compute                   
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
                            else:
                                p = p*(K[i]-Psi[l2]**(i))**(kappas[i]) # we use formula of the pullback of kappa classes through forgetful morphisms
                        for key in psiclasses: #add the rest of the psi classes
                            p = p*Psi[key-1]**(psiclasses[key])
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




    def invariant2(self): 

        r"""
        Returns the invariant of a Generañ Gromov Witten class as a polynomial 
        in G2, G4 and G6.

        The idea is to implement the general formula recursively working on 
        the vertices. To do so first we collect or the data required to apply 
        the function invariant_recursion. This function will compute all the
        possible combinations for the evaluation classes we need to add at every 
        edge. 


        """
        
        
        
        gamma = self.gamma
        legs = gamma._legs
        dict_deg = self.cohomology_degree_vertix() # dictionary of the form vertix: cohomology deg left
        edges, loops = self.edges_vertix() # dictionaries of the form v1:[[h1,h2,v2]...] where (h1,h2) is an edge between v1 and v2
        aux_vertices = []
        for i in range(len(edges)):#we want to beggin the iteration of the vertix with less legs
            if dict_deg[i]-2*len(loops[i])<0: #if some vertix has already degree bigger than the dimension, the invariant is 0
                return 0
            aux_vertices.append([len(edges[i])+len(loops[i]),i])
        aux_vertices.sort() 

        #NOTE: I did this because I thought that beginning with the vertix with less
        #      legs, the algorithm is faster. This is false. This might no be required
        
        vertices = [v[1] for v in aux_vertices] #list of the vertices ordered by the number of edges at the vertix. Loops counts as 1.
        edges_aux ={i:copy(edges[i]) for i in edges} #copy of edges DO I REALLY NEED THIS?!?!?!
        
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

        for i in range(len(gamma._genera)):
            gamma_v = StableGraph([gamma._genera[i]],[gamma._legs[i]],[])
            kappa = [poly[0][i]]
            psi_classes = {leg:poly[1][leg] for leg in gamma._legs[i]}
            p = kppoly([(kappa,psi_classes)],[poly[2]])
            dec_str = decstratum(gamma_v,poly = p)
            ev_classes = [ev_class[1] for ev_class in mark_legs[i]]
            dict_inv[i] = [dec_str,ev_classes]

        return invariant_recursion(dict_inv,vertices,dict_deg,edges_aux,loops, comb)
        

# the function invariant was the first approach. It not finish and slower.
    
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
                        ins_aux[v1]=(ins_aux[v1][0],ins_aux[v1][1]+new_eval) #we add the class to the vertix
                    coeff =2* coeff* (-1)**(n2)*factorial(n1+n2)/(factorial(n1)*factorial(n2)) #coefficient of the term
            invariant = coeff #invariant attached to this combination
            #print(ins_aux)
            for v in ins_aux:  #we have to do the product over all the GW invariants corresponding to each vertix
                ins_v = General_GWclass(ins_aux[v][1],ins_aux[v][0]) #create the GW class
                #print("eval class",ev_classes,"\n", ins_v.evaluation_class,ins_v.gamma)
                invariant = invariant* ins_v.kappa_reduction() 
            result += invariant #sum over every combination
        return result





"""
gamma = StableGraph([3,3,3], [[1,5,7],[2,6,9],[3,4,8,10]], [(5,6),(7,8),(9,10)])
p = kppoly([([[],[],[]],{1:3,2:3,3:1,4:1,5:1,6:1,7:1,8:1,9:1,10:1})],[1])
a = decstratum(gamma,poly = p)
I=General_GWclass([omega,omega,1],a)
print("result", I.invariant2())



gamma = StableGraph([3,3], [[1,3,5,6],[2,4]], [(3,4),(5,6)])
p = kppoly([([[],[]],{1:3,2:3,3:1,4:1,5:1,6:1})],[1])
a = decstratum(gamma,poly = p)
I=General_GWclass([omega,omega],a)
print("result", I.invariant2())


gamma = StableGraph([3,3], [[1,3,5],[2,4,6]], [(3,4),(5,6)])
p = kppoly([([[],[]],{1:3,2:3,3:1,4:1,5:1,6:1})],[1])
a = decstratum(gamma,poly = p)
I=General_GWclass([omega,omega],a)
print("result", I.invariant2())
"""


"""
gamma = StableGraph([3,3], [[1,2,5],[3,4,6]], [(5,6)])
p = kppoly([([[],[]],{1:2,2:1,3:2,4:2,5:1,6:1})],[1])
a = decstratum(gamma,poly = p)
I=General_GWclass([omega,omega,omega,omega],a)
print("result", I.invariant2())
"""
   

"""
gamma = StableGraph([3], [[1,2,3]], [(2,3)])
p = kppoly([([[],[]],{1:1,2:1,3:3})],[1])
a = decstratum(gamma,poly = p)
I=General_GWclass([omega],a)
print("result", I.invariant2())
"""



"""
p = kppoly([([[1,0,1]],{1:0})],[1])
a = decstratum(trivgraph(3,1),poly = p)
I = General_GWclass([omega],a)       
print(I.kappa_reducti
"""           
    


