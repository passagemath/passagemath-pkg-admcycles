from admcycles import *
from admcycles.admcycles import *
from sage.graphs.graph_coloring import all_graph_colorings
from sage.combinat.subset import dict_to_list
from sage.rings.rational import *
from sage.structure.sage_object import SageObject
from sage.graphs.graph_generators import graphs

# The entire program is aimed at computing the GW classes of \mathbb{P}^n in the following way:
# 1. We determine all the classes of decorated graphs that appear in the localization formula - first WITHOUT specifying genera on the vertices
# 2. given a particular genus, we use 1. in order to compute all the decorated graphs appearing in the formula for that genus
# 3. we compute the pushforward of the euler class of the virtual normal bundle for each of the graphs in 2. and 
# 4. obtain an admcycle as the sum of all of 3. 
# The main function that does this here is GW_Classes_Projective_Space!
    
def update_color(colors, dic):
    new_colors = {i:[dic[j] for j in colors[i]] for i in colors}
    for i in new_colors:
        new_colors[i].sort()
    return new_colors
def remove_duplicates(l,fast=False):
    if fast:
        l1=[(g.copy(immutable=True),tuple((i,tuple(col[i])) for i in col if col[i].sort()==None), tuple(mark)) for g,col,mark in l]
        l2=list(set(l1))
        l3=[(g.copy(immutable=False),{c[0]:list(c[1]) for c in col},list(mark)) for g,col,mark in l2]
        return l3
    l2=[]
    for i in l:
        if i not in l2:
            l2.append(i)
    return l2
#this function adjoins multiedges AND labels the edges such that the labels add up to 'degree'
def multigraphisation(M, degree, dimension):
    for g,_ in M:
        g.allow_multiple_edges(True)
    L=[]
    for g,colors in M:
        e=degree-g.num_edges()
        multi_edge=dict_to_list({ed:e for ed in g.edges()})
        for i in range(e+1):
            L_temp=[]
            S=Subsets(multi_edge,i,submultiset=True)
            for subset in S:
                g1=g.copy()
                g1.add_edges(subset)
                c1=[colors[i] for i in colors]
                g2,dic=g1.canonical_label(c1, certificate=True)
                new_colors=update_color(colors, dic)
                L_temp.append((g2,new_colors))
            L_temp=remove_duplicates(L_temp)
            L_temp_deg=[]
            for g1,col in L_temp:
                L_temp_temp=[]
                l=list_of_indices_sum_to_number(g1.num_edges(),degree,non_zero=True)
                for degree_assignment in l:
                    g2=g1.copy()
                    
                    edges=g2.edges()[:]
                    g2.delete_edges(edges)
                    
                    new_edges=[(edges[i][0],edges[i][1],degree_assignment[i]) for i in range(len(edges))]
                    g2.add_edges(new_edges)
                    g2.weighted(True)
                    g2, dic=g2.canonical_label([col[i] for i in range(dimension+1) if i in col],certificate=True, edge_labels=True)
                    new_colors= update_color(col, dic)
                    L_temp_temp.append((g2,new_colors))
                L_temp_temp=remove_duplicates(L_temp_temp)
                L_temp_deg.extend(L_temp_temp)
            L.extend(L_temp_deg)
    return L
def list_of_indices(l,non_zero=False):
    # this function takes a list e.g. l=[1,1,0] and returns all lists, where each entry is smaller than the corresponding entry in l.
    # In this case: list_of_indices(l)=[ [0,0,0], [1,0,0], [0,1,0], [1,1,0] ]
    start=0 
    if non_zero:
        start=1
    index_list=[[]]
    for n in l:
        temp_list=index_list[:]
        index_list=[]
        for i in range(start,n+1):
            for list in temp_list:
                list1=list+[i]
                index_list.append(list1)
    return index_list
def list_of_indices_sum_to_number(num_var, n, non_zero=False):
    # if non_zero==True, then we exclude lists containing a 0.
    if non_zero:
        if n<num_var:
            return None
        l=list_of_indices_sum_to_number(num_var,n-num_var)
        l1=[[i+1 for i in m] for m in l]
        return l1   
    if num_var==0 and n==0:
        return [[]]
    if n<0:
        return []
    if num_var==0 and n!=0:
        return []
    if num_var==1:
        return [[n]]
    else:
        index_list=[]
        for i in range(n+1):
            x = list_of_indices_sum_to_number(num_var-1, n-i)
            for j in x:
                index_list.append(j+[i])
        return index_list
    

#Now let's define the class of decorated graphs:
def how_we_encode_stuff_properly(*args,**kwargs):
    our_graph=args[0]    
    s='('+str(our_graph._genera)+str(our_graph._indices)+str(our_graph._legs)+str(our_graph._edges_by_legs)+str(our_graph._dimension)+str(args[1:])+str(kwargs)
    return s
class DecoratedGraph(SageObject):
    __slots__= ['_numvert', '_numlegs', '_genera', '_indices', '_legs', '_marked_points', '_edges_by_vertices', 
    '_edges_by_legs', '_edges_at_vertex', '_num_legs_at_vertex', '_num_marked_points_at_vertex', '_vertex_incident_to_leg', '_dimension']
    def __init__(self, genera, indices, legs, edges, dimension):
        #Example: G=DecoratedGraph([1,2],[0,1],[[2],[3,1]],[(2,3,42)],2)    ---   this is a decorated graph on \bar{M}_3,1(P^2,42)
        #note here that the degrees are part of the datum for an edge
        """E X T R E M E L Y   I M P O R T A N T   N O T E:""" #We always assume that the actual markings are the leg-numbers 1,2,3,... i.e. the leg number of a marked point has to be bigger than
        #all leg numbers that are part of an edge! This is important when we get to "virtual_euler_class". I'll definitely change this later!
        #Also, the leg numbers should always be positive as for stable graphs.
        self._dimension=dimension       
        self._numvert = len(genera)
        self._genera = genera
        self._legs = legs
        self._edges_by_legs = edges
        self._indices = indices
        s=[]
        for i in legs:
            s=s+i
        self._numlegs=len(s)
        num_legs_at_v = []
        for i in range(self._numvert):
            num_legs_at_v.append(len(legs[i]))
        self._num_legs_at_vertex = num_legs_at_v
        #now we give a dictionary between legs and vertices
        vertex_incident_to_leg = {}
        for v in range(self._numvert):
            for leg in legs[v]:
                vertex_incident_to_leg.update({leg : v})
        self._vertex_incident_to_leg=vertex_incident_to_leg
        edges_at_v = [[] for i in range(self._numvert)] #don't use [[]]*self._numvert here because all the [] will have the same address!
        edges_by_v = []
        for edge in edges:
            v1 = vertex_incident_to_leg[edge[0]]
            v2 = vertex_incident_to_leg[edge[1]]
            edges_by_v.append( (v1,v2, edge[2]) )
            edges_at_v[v1].append( (v1,v2, edge[2]))
            edges_at_v[v2].append( (v2,v1, edge[2]))
        self._edges_at_vertex = edges_at_v
        self._edges_by_vertices = edges_by_v
        marked_points_at_v = []
        for v in range(self._numvert):
            marked_points_at_v.append(num_legs_at_v[v] - len(edges_at_v[v]))
        self._num_marked_points_at_vertex = marked_points_at_v
    def degree(self):
        return sum([c for _,_,c in self._edges_by_vertices])
    def numedges(self):
        return len(self._edges_by_vertices)
    def genus(self):
        return sum(self._genera)+self.numedges()-self._numvert+1
    def flags(self):
        flags=[]
        l = len(self._edges_by_legs)
        for edge in range(l):
            l1=self._edges_by_legs[edge][0]
            g1= self._genera[self._vertex_incident_to_leg[l1]]
            l2=self._edges_by_legs[edge][1]
            g2= self._genera[self._vertex_incident_to_leg[l2]]
            d=self._edges_by_legs[edge][2]
            flags.append( (l1, l2, d, (g1>0) or (g1==0 and self._num_legs_at_vertex[self._vertex_incident_to_leg[l1]]>=3)) )
            flags.append( (l2, l1, d, (g2>0) or (g2==0 and self._num_legs_at_vertex[self._vertex_incident_to_leg[l2]]>=3)) )
        return flags
    def stable_flags(self):
        all_flags=self.flags()
        stable_flags= []
        for flag in all_flags:
            if flag[3]:
                stable_flags.append((flag[0],flag[1], flag[2]))
        return stable_flags
    def stabilization(self,certificate=False):
        G=StableGraph(self._genera,self._legs,[(edge[0],edge[1]) for edge in self._edges_by_legs], mutable=True)
        G1=G.copy()
        newvert_oldvert,newmarking_oldlegthere,_=G1.stabilize() #one has to think about why this is actually the stabilized graph. It's not completely obvious(I hope it's true)
        #newvert_oldvert takes a vertex in the new graph to the vertex it once was in the old non-stable graph
        #newmarking_oldlegthere looks at what happens if 'towers' of nonstable vertices are contracted, e.g.:
        #If old graph:-0--0--0-...-0--2  ->  new graph:-2 (where -> means stabilization), then the leg number of the leftmost '-0' in the old graph
        #gets sent to the leg number of '-2' in the OLD graph, which is exactly the leg it will replace in the new graph
        oldvert_newvert={newvert_oldvert[i]:i for i in newvert_oldvert}
        oldlegthere_newmarking={newmarking_oldlegthere[i]:i for i in newmarking_oldlegthere}
        if certificate:
            return (G1,newvert_oldvert,oldvert_newvert,oldlegthere_newmarking)
        return G1
    def virtual_euler_class(self, automorphisms, insertions): 
        """
        INPUT:
        
        automorphisms: integer, 
                        which represents the order of the automorphism group of the graph(which is computed in "dec_graphs_of_genus" - but later we may add a method for computing the order for any random given graph)
        insertions: list of pairs of integers
                    which has the form: [(exponent of hyperplane class at leg 1, exponent of psi class), ...]
                    in particular, we assume that the graph is named in such a way that the marked points are precisely the first legs in the list
        note:THIS FUNCTION DOESN'T ACTUALLY RETURN THE INVERSE OF THE EULER CLASS OF THE NORMAL BUNDLE!
        We insert certain integers into the equivariant parameters.
        In particular, this may yield 0 even though the actual equivariant class may not be 0.
        However if we sum up all these specialized classes in the localization formula,
        this yields the correct GW-class.
        C A V E A T:
        if our insertion is unstable, we just return 0!
        """
        if len(insertions)+2*self.numedges()!=self._numlegs:
            raise ValueError("We need as many insertions as there are marked points")
        if 2*self.genus()-2+len(insertions)<=0:
            return 0
        d=self.degree()
        dimension=self._dimension
        if max([exponent for exponent,_ in insertions])>dimension:
            return 0
        alpha=[sum(QQ(d**k) for k in range(n)) for n in range(dimension+1)]
        if d==0:
            alpha=[QQ(i) for i in range(dimension+1)]
        stable_flags_by_legs=self.stable_flags()
        stable_flags_by_indices=[(self._indices[self._vertex_incident_to_leg[a]],self._indices[self._vertex_incident_to_leg[b]],deg) for (a,b,deg) in stable_flags_by_legs]
        stable_vertices=[v for v in range(self._numvert) if self._genera[v]>0 or self._num_legs_at_vertex[v]>=3]
        num_stable_vertices=len(stable_vertices)
    #    flags_by_legs=self.flags()
    #    flags=[(self._indices[self._vertex_incident_to_leg[a]],self._indices[self._vertex_incident_to_leg[b]],d) for (a,b,d,_) in flags_by_legs]
        upper_bounds=[self._genera[v] for v in stable_vertices for j in range(self._dimension) ]
        index_list = list_of_indices(upper_bounds)
        num_stable_flags = len(stable_flags_by_legs)
 #       num_flags = len(flags)
        num_edges = len(self._edges_by_legs)
        special_vertices1=[]
        special_vertices2=[]
        num_special_psi_powers=0
        psi_factor=1
        for v in range(self._numvert):
            if len(self._edges_at_vertex[v])==2 and self._genera[v]==0 and self._num_marked_points_at_vertex[v]==0:
                special_vertices1.append((v,self._edges_at_vertex[v][0][1], self._edges_at_vertex[v][0][2], self._edges_at_vertex[v][1][1], self._edges_at_vertex[v][1][2]))
                #the pattern here is: (vertex, neighbor 1, degree1, neighbor2, degree2)
            if len(self._edges_at_vertex[v])==1 and self._genera[v]==0 and self._num_marked_points_at_vertex[v]==0:
                special_vertices2.extend(self._edges_at_vertex[v])
                #the pattern here is: (vertex, neighbor, degree)
            if len(self._edges_at_vertex[v])==1 and self._genera[v]==0 and self._num_marked_points_at_vertex[v]==1:
                edge_here=self._edges_at_vertex[v][0]                
                legs_here=self._legs[v]
                special_leg=-1
                if legs_here[0]<=len(insertions):
                    special_leg=legs_here[0]
                if legs_here[1]<=len(insertions):
                    special_leg=legs_here[1]
                if special_leg>0:   
                   num_special_psi_powers+=insertions[special_leg-1][1]
                   psi_factor*=((alpha[self._indices[edge_here[1]]]-alpha[self._indices[edge_here[0]]])/QQ(edge_here[2]))**(insertions[special_leg-1][1])
        #now we compute the number which ensures that we deal with degree 0 rational functions in alpha0, ...., alphan
        number = num_special_psi_powers-num_stable_flags+dimension*num_stable_flags -2*d-(dimension-1)*(d+num_edges) + (self._dimension-1)*len(special_vertices1) + len(special_vertices2)+sum([x for x,_ in insertions])
        euler_class = 0
        polynomial = psi_factor
        #we can now already multiply those factors which are independent of index_list and the upcoming l's         
        #this is factor b:
        for flag in stable_flags_by_indices:
            polynomial*=prod([alpha[flag[0]]-alpha[nu] for nu in range(self._dimension+1) if nu!=flag[0]])
        #this is factor d:
        for edge in self._edges_by_vertices:
            i=self._indices[edge[0]]
            j=self._indices[edge[1]]
            deg=QQ(edge[2])
            polynomial*=(alpha[i]-alpha[j])**(-2*deg)
            #factor e:
            l=list_of_indices_sum_to_number(2,deg)
            polynomial*=prod([(alpha[i]*num[0]/deg+alpha[j]*num[1]/deg-alpha[k])**(-1) for num in l for k in range(dimension+1) if k!=i and k!=j])
        #now for factor f:
        for thing in special_vertices1:
            omega1=(alpha[self._indices[thing[0]]]-alpha[self._indices[thing[1]]])/QQ(thing[2])
            omega2=(alpha[self._indices[thing[0]]]-alpha[self._indices[thing[3]]])/QQ(thing[4])
            polynomial*=prod(alpha[self._indices[thing[0]]]-alpha[color] for color in range(dimension+1) if color!=self._indices[thing[0]])/(omega1+omega2)
        #factor g:
        for another_thing in special_vertices2:
            polynomial*=(alpha[self._indices[another_thing[0]]]-alpha[self._indices[another_thing[1]]])/QQ(another_thing[2])
        #and finally factor h:
        for i in range(len(insertions)):
            x = i % (dimension+1)
            additional=0
            if insertions[i][0]>=x+1:
                additional=1
            index_there=self._indices[self._vertex_incident_to_leg[i+1]]
            polynomial*=prod( alpha[index_there]-alpha[j] for j in range(insertions[i][0]+additional) if j!=x)
        if polynomial==0:
            return 0
        print("nontrivial")
        G,newvert_oldvert,oldvert_newvert,oldlegthere_newmarking=self.stabilization(certificate=True)
        first_polynomial=polynomial
        #now we go into the big sum:
        for summation_i in index_list:
            #A=PolynomialRing(QQ,'alpha',self._dimension+1)
            #alpha=A.gens()
            # Beware: there can be stable vertices of degree 0 that are contracted in the new graph. 
            # Indeed, look at the graph StableGraph([0,0,2],[[5],[4,3,1],[2]],[(4,5),(2,3)]].
            # One sees that the class sitting at such a vertex(consisting of psiclasses) has to be integrated over the respective moduli space and then multiplied
            # onto the resulting summand in euler_class. This stems from the fact that 
            # (pi_1)_*(pi_1*(a)\cup pi_2*(b))=a*\integral(b) where a in H*(X) and b in H*(Y) are cohomology classes. and pi_i are projections out of the product X\times Y
            
            contracted_stable_vertices=[v for v in range(self._numvert) if v not in oldvert_newvert and self._num_legs_at_vertex[v]>=3]
            for v in contracted_stable_vertices:
                if self._genera[v]!=0:
                    raise ValueError("ALARM!!!!")
            polynomial=first_polynomial
            for v in range(num_stable_vertices):
                vertex=stable_vertices[v]
                all_other_colors=[i for i in range(self._dimension+1) if i!=self._indices[vertex]]
                polynomial*=prod([(alpha[self._indices[vertex]]-alpha[all_other_colors[nu]])**(summation_i[v*self._dimension+nu]-1) for nu in range(self._dimension)])
            #now we have to move into the sum over the ls.
            actual_number = number+sum(summation_i)-num_stable_vertices*self._dimension
            ls=list_of_indices_sum_to_number(num_stable_flags,actual_number)
            #now we can finally multiply on the factor a, making the polynomial in the alphas complete
            second_polynomial=polynomial
            for l in ls:
                #A=PolynomialRing(QQ,'alpha',self._dimension+1)
                #alpha=A.gens()
                psiclass_will_vanish=False
                for i in range(num_stable_flags):
                    f=stable_flags_by_legs[i]
                    v=self._vertex_incident_to_leg[f[0]]
                    if l[i]>3*self._genera[v]-3+self._num_legs_at_vertex[v]:
                        psiclass_will_vanish=True
                        continue
                if psiclass_will_vanish:
                    continue
                polynomial=second_polynomial
                for i in range(num_stable_flags):
                    stable_flag=stable_flags_by_indices[i]
                    polynomial*=((alpha[stable_flag[0]]-alpha[stable_flag[1]])/QQ(stable_flag[2]))**(-l[i]-1)
                coeff=polynomial*QQ(prod([(-1)**edge[2]*edge[2]**(2*edge[2])/(factorial(edge[2]))**2 for edge in self._edges_by_vertices]))/QQ(prod([edge[2] for edge in self._edges_by_vertices])*automorphisms)
                if coeff==0:
                    continue                
                #there you have it. now only the psi and lambda classes remain
                #now come the lambda classes. luckily they're fairly easy to write down. the psi classes will be more difficult
                taut_class=[prod([(-1)**(G._genera[v]-summation_i[stable_vertices.index(newvert_oldvert[v])*self._dimension+nu])*lambdaclass(G._genera[v]-summation_i[stable_vertices.index(newvert_oldvert[v])*self._dimension+nu], G._genera[v],self._num_legs_at_vertex[newvert_oldvert[v]]) for nu in range(self._dimension)]) for v in range(G.numvert())]               
                #now we add the psi classes:
                num_of_contracted_legs=[0 for v in range(G.numvert())]
                class_at_contracted_vertex=[fundclass(0,self._num_legs_at_vertex[v]) for v in contracted_stable_vertices]
                for f in range(num_stable_flags):
                    old_leg=stable_flags_by_legs[f][0]
                    v=self._vertex_incident_to_leg[old_leg]
                    if v in oldvert_newvert:
                        vertex_in_G=oldvert_newvert[v]
                        #there are exactly 3 things that can happen:
                        #   1) our leg gets supplanted by a marked point which stood on top of a tower of 0s in the decorated graph e.g. -0--0--0--2  ->  -2
                        #   -> then the psiclass is NOT contracted and sits at that marked point. 
                        #   One sees this by observing that the corresponding map on products of \bar{M}_g,n 's just renames stuff and forgets trivial M_0,2 factors. This doesn't do anything to the space or the class
                        #   2) our leg stays exactly the same and retains the same name in the new graph G. This even happens if it's the end of a bridge of 0s that's contracted i.e. 2--0--0--2  ->  2--2
                        #   -> then the psiclass just sits there and does nothing special
                        #   3) (this is the scary one) our leg gets contracted in the new graph
                        #   -> then the psiclass gets contracted i.e. integrated away
                        
                        #we now try to determine the number of old_leg in the new graph G so we know how to name the psiclass
                        #here we test for 1). Recall that oldlegthere_newmarking concerns exactly the supplanted legs
                        if old_leg in oldlegthere_newmarking:
                            new_leg_number=oldlegthere_newmarking[old_leg]
                            leg_number=G.legs(vertex_in_G).index(new_leg_number)+1 #recall that we have to name the psiclass according to its position in the leglist AT THAT VERTEX.
                        else:
                        #this is case 2)
                            if old_leg in G.legs(vertex_in_G):
                                leg_number=G.legs(vertex_in_G).index(old_leg)+1
                        #this is case 3). We add the psiclass to the last few legs in the list, which will then later be contracted.
                            else:
                                num_of_contracted_legs[vertex_in_G]+=1
                                leg_number=G.num_legs(vertex_in_G)+num_of_contracted_legs[vertex_in_G]
                        taut_class[vertex_in_G]*=psiclass(leg_number,G._genera[vertex_in_G],self._num_legs_at_vertex[v])**l[f]
                    elif v in contracted_stable_vertices:
                        class_at_contracted_vertex[contracted_stable_vertices.index(v)]*=psiclass(self._legs[v].index(old_leg)+1,0,self._num_legs_at_vertex[v])**l[f]
                #now we multiply on the psi classes coming from the descendent insertions. 
                #For any given leg i here are exactly 3 cases:
                #1) the vertex v at which i sits is unstable - this case we already dealt with previously in the code
                #2) v is stable but it gets contracted nonetheless. In this case we put the psiclass in the appropriate spot in the list 
                #   class_at_contracted_vertex and then integrate it away
                #3) v is stable and is not contracted. Then the psiclass goes into taut_class.
                for i in range(len(insertions)):
                    v=self._vertex_incident_to_leg[i+1]
                    #we consider case 2)
                    if v in contracted_stable_vertices:
                        leg_number=self._legs[v].index(i+1)+1
                        class_at_contracted_vertex[contracted_stable_vertices.index(v)]*=psiclass(leg_number,0,self._num_legs_at_vertex[v])**insertions[i][1]
                    #now finally case 3)
                    if v in oldvert_newvert:
                        vertex_in_G=oldvert_newvert[v]
                        if i+1 in oldlegthere_newmarking:
                            new_leg_number=oldlegthere_newmarking[i+1]
                            leg_number=G.legs(vertex_in_G).index(new_leg_number)+1
                        elif i+1 in G.legs(vertex_in_G):
                            leg_number=G.legs(vertex_in_G).index(i+1)+1
                            taut_class[vertex_in_G]*=psiclass(leg_number,G._genera[vertex_in_G],self._num_legs_at_vertex[v])**insertions[i][1]
                for v in range(G.numvert()):
                    if num_of_contracted_legs[v]!=0:
                        taut_class[v]=taut_class[v].forgetful_pushforward([G.num_legs(v)+i for i in range(1,num_of_contracted_legs[v]+1)])
                    almost_result=G.boundary_pushforward(taut_class)
                additional_factor=1             
                for i in range(len(contracted_stable_vertices)):
                    additional_factor*=class_at_contracted_vertex[i].evaluate()
                if additional_factor==0:
                    continue
                summand=additional_factor*coeff*almost_result
                euler_class+=summand
        return euler_class
def GW_Classes_Projective_Space(dimension, genus, degree, insertions, simplify=False):  
    r"""
    Computes a list of the GW classes of P^dimension.
    
    EXAMPLES::
    
        sage: from admcycles.gromovwitten import *
        sage: GW_Classes_Projective_Space(2,0,2,[(2,0),(2,0),(2,0),(2,0),(2,0)])
        [Graph :      [0, 0] [[1, 4, 6], [2, 5, 7, 3]] [(6, 7)]
         Polynomial : -3*psi_7 + 3/2*psi_3

         Graph :      [0, 0] [[1, 4, 6, 3], [2, 5, 7]] [(6, 7)]
         Polynomial : 2*psi_6 + 2/3*psi_3

         Graph :      [0, 0, 0] [[1, 4, 6], [2, 5, 8], [3, 7, 9]] [(6, 7), (8, 9)]
         Polynomial : -1/6]
    """
    #computes a list of the GW classes of P^dimension: of the type I_(g, len(insertions)([tau_k(hyperplane class^i) for i,k in insertions]) where 0 =< g =< genus
    #for example: GW_Classes_Projective_Space(2,0,2,[(2,0),(2,0),(2,0),(2,0),(2,0)]) yields kappaclass(1,0,5) (up to Pixton relations). In particular, <pt,pt,pt,pt,pt>_(d=2,g=0)^(P^2)=1, which is classical.
    #If "simplify" is set to True, then the class is computed using a basis of the tautological ring in the relevant cohomology degree.
    #in particular, for "simplify=True" we obtain the class in the simplest possible form. 
    #Originally I thought that this would make the program faster and 
    #less RAM intensive. However this seems only practical if the GW class is not that complicated as expressing a class in terms of this basis takes a lot of time
    #C A V E A T:
    #if our insertion is unstable, we just return 0!   
    graphs=dec_graphs(dimension, len(insertions), degree)
    print("we done in the first step")
    markings=len(insertions)
    invariants=[]
    for g in range(genus+1):
        if simplify:
            codimension=dimension*(g-1)-(dimension+1)*degree+sum([i+j for i,j in insertions])
            generators=tautgens(g, markings, codimension)
            basis=generating_indices(g,markings,codimension)    
            invariant_vector=0
        else:
            invariant=0
        graphs_of_genus=dec_graphs_of_genus(graphs, g, dimension)
        print(str(len(graphs_of_genus))+" many to go")
        for graph,autos in graphs_of_genus:
            inv=graph.virtual_euler_class(autos,insertions)
            if inv!=0:
                if simplify:
                    invariant_vector+=inv.toTautbasis(g,markings,codimension)
                else:
                    invariant+=inv
        if simplify:
            if invariant_vector!=0:
                invariant=sum([invariant_vector[i]*generators[basis[i]] for i in range(len(basis))])
            else:
                invariant=0
        invariants.append(invariant)
    return invariants
#for test purposes: here is a formula I computed by hand for the GW class I_(g,1)(pt) of P^2. I'm not sure yet whether it's right.
def very_special_invariant(genus):          
    sum=0                
    #now we do sum 1:
    for l5 in range(genus+1):
        for l6 in range(genus+1):
            if l5+l6<3:                                                                                                
                continue    
            c=(-1)**l6*(l6-1)+(-1)**l6*binomial(l6-1,l6-2)+(-1)**l6*l6
            sum+=-c*kappaclass(l5+l6-3,genus,1)*lambdaclass(genus-l5, genus,1)*lambdaclass(genus-l6,genus,1)
    for l3 in range(genus+1):     
        for l4 in range(genus+1):
            if l3+l4<3:
                continue
            c=(-1)**l4*binomial(-1,1-l4)+(-1)**l4*binomial(-1,l4-2)-kronecker_delta(l4,1)
            sum+=c*psiclass(1,genus,1)**(l3+l4-3)*lambdaclass(genus-l3,genus,1)*lambdaclass(genus-l4,genus,1)*(-1)**(l3+l4)
    for g1 in range(1,genus):
        g2=genus-g1
        for l3 in range(g1+1):
            for l4 in range(g1+1):
                for l5 in range(g2+1):
                    for l6 in range(g2+1):
                        for l2 in range(l3+l4+l5+l6-3):
                            c=(-1)**(l4+l6)*binomial(l6-1,1-l4)+(-1)**(l6-1)*binomial(-l4-l6,1-l4)+(-1)**(l4+l6)*binomial(l6-1,l4+l6-2)
                            G=StableGraph([g1,g2],[[1],[2,3]],[(1,2)])
                            taut_class=[lambdaclass(g1-l3,g1,1)*lambdaclass(g1-l4,g1,1)*psiclass(1,g1,1)**(-l2+l3+l4+l5+l6-4),lambdaclass(g2-l5,g2,2)*lambdaclass(g2-l6,g2,2)*psiclass(1,g2,2)**l2]
                            classiboo=G.boundary_pushforward(taut_class)
                            sum+=-c*classiboo
    return sum
#this and the function below it seem to work in positive genus with relatively low degree and not that many marked points and in genus 0 with many markings and small degree.
#I think they are reliable although they probably explode relatively quickly.
def dec_graphs(dimension, num_marked_points, degree):
      #this function generates a list of decorated graphs WITHOUT the genera distributed at the vertices. The next function "dec_graphs_of_genus" gives a way to take such a list 
    #and then get graphs of a specified genus from it. The code is organized in this way due to the nature of the Quasi-Jacobian conjecture 
    #about GW invariants of \PP^2\times E (maybe that's not necessary and I'll change it later)
      
    #The plan for the construction of the graphs is as follows:
      #    1. Step: generate the connected graphs
      #    2. Step: generate colorings on those graphs and remove isomorphic ones by use of canonical labels                                     
    #    3. Step: allow multiple edges and again remove isomorphic ones(we have to do this in the multigraph function somehow. this would be the most computable option
      #    4. Step: distribute the degrees on the edges and again use canonical labels to get rid of isomorphisms                                 
    #    5. Step: distribute the marked points
    
    #somehow the code with nauty_geng didn't work. I couldn't figure out why... But nonetheless, this function seems to be fast enough already. At least for my purposes so far.
    #string=" 1:"+str(degree)+" -c"    
    L0=[]
    a=2
    if degree==0:
        a=1
    for numvert in range(a,degree+2):
        for numedges in range(numvert-1,degree+1):
            L0.extend(graphs(numvert,size=numedges))
    L=[g for g in L0 if g.is_connected()]
    #   string1 = str(numvert)+string
    #   L.extend(graphs.nauty_geng(string1))
    M=[]
    for g in L:
        for c in all_graph_colorings(g,dimension+1):
            c1=[c[i] for i in range(dimension+1) if i in c]
            G,dic= g.canonical_label(c1, certificate=True)
            new_c=update_color(c,dic)
            M.append((G,new_c))     
    M=remove_duplicates(M)
    M=multigraphisation(M,degree, dimension)
    #now we have the list of all wanted simple graphs with the right number of edges.
    N=[]
    #now we have multigraphs with degrees on them, we only need to distribute the markings and then we're done
    for g,col in M:
        N_temp=[]
        vert=len(g.vertices())
        l1=list_of_indices([vert-1 for i in range(num_marked_points)])
        r=g.vertices()
        l=[[r[i] for i in elt] for elt in l1]
        for marked_point_assignment in l:
            assignment=[[i] for i in marked_point_assignment]
            col1=[[j for j in col[i] if j not in marked_point_assignment] for i in col]
            x=[[]]+col1+assignment
            x=remove_duplicates(x)
            del x[0]
            g1,dic=g.canonical_label(x, certificate=True, edge_labels=True)
            new_col= update_color(col, dic)
            new_assignment = [dic[i] for i in marked_point_assignment]
            N_temp.append((g1,new_col,new_assignment))
        N_temp=remove_duplicates(N_temp, fast=True)
        N.extend(N_temp)
    return N
#this function takes an output list of dec_graphs and puts genera on the vertices. 
def dec_graphs_of_genus(graphs, genus, dimension):
    Graphs = []
    for graph,color,marking in graphs:
        v=graph.num_verts()
        h1=graph.num_edges()-v+1
        l_left=list_of_indices_sum_to_number(v,genus-h1)
        partition=[[]]+[[j for j in color[i] if j not in marking] for i in color]+[[i] for i in marking]
        partition=remove_duplicates(partition)
        del partition[0]
        G=graph.automorphism_group(partition, edge_labels=True)
        G1=G.order()
        color_of=[0 for i in range(v)]
        #now we need to construct a list giving information about all the half-edges and edges
        legs=[[] for i in range(v)]
        for i in range(len(marking)):
            legs[marking[i]].append(i+1)
        edges=[]
        i+=1
        for edge in graph.edges():
            legs[edge[0]].append(i+1)
            legs[edge[1]].append(i+2)
            edges.append((i+1,i+2,edge[2]))
            i+=2
        for i in color:
            for j in color[i]:
                color_of[j]=i
        l_taken=[]
        for genera in l_left:
            if genera not in l_taken:
                automorphisms=0
                for auto in G:
                    auto_genera=[genera[auto(i)] for i in range(v)]
                    if auto_genera==genera:
                        automorphisms+=1
                    if auto_genera not in l_taken:
                        l_taken.append(auto_genera)
                Graphs.append((DecoratedGraph(genera,color_of,legs,edges, dimension),automorphisms))    
    return Graphs