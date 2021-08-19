import numbers

from sage.all_cmdline import *   # import sage library
from sage.graphs.digraph import DiGraph

from sage.structure.unique_representation import UniqueRepresentation
from sage.structure.richcmp import op_EQ, op_NE
from sage.structure.parent import Parent
from sage.structure.element import ModuleElement, parent


from admcycles import StableGraph

import itertools

def powerset(iterable):
    "powerset([1,2,3]) --> () (1,) (2,) (3,) (1,2) (1,3) (2,3) (1,2,3)"
    s = list(iterable)
    return [list(a) for a in itertools.chain.from_iterable(itertools.combinations(s, r) for r in range(len(s)+1))]

class PicGraph(StableGraph):
    def __init__(self, genera, legs, edges, multideg, mutable=False, check=True):
        StableGraph.__init__(self, genera, legs, edges, mutable=False, check=True)
        self.multideg = multideg
        """
        INPUT:

        - ``genera`` -- (list) List of genera of the vertices of length m.

        - ``legs`` -- (list) List of length m, where ith entry is list of legs
          attached to vertex i.

        - ``edges`` -- (list) List of edges of the graph. Each edge is a 2-tuple of legs.

        - ``mutable`` - (boolean, default to ``False``) whether this stable graph
          should be mutable

        - ``check`` - (boolean, default to ``True``) whether some additional sanity
          checks are performed on input

        - ``multideg`` is a function from vertices to integers, represented as a list of integers
        """
        if check:
            if len(genera) != len(multideg):
                raise ValueError("multideg should be a list of integers of the same length as the list of genera")

    def __repr__(self):
        r"""
        Returns string representation of PicGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PGs = PicGraph([1,2,1],[[1,2],[3,4],[5]],[(2,3),(4,5)], [4,-1,-1])
            sage: PGs
            [(1, 4), (2, -1), (1, -1)] [[1, 2], [3, 4], [5]] [(2, 3), (4, 5)]
        """
        return repr([(g,self.multideg[i]) for i, g in enumerate(self._genera)]) + ' ' + repr(self._legs) + ' ' + repr(self._edges)

    def total_degree(self):
        r"""
        Computes the total degree of the line bundle described by the PicGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import PicGraph
            sage: PG = PicGraph([1,2],[[1,2],[3]],[(2,3)], [4,-2])
            sage: PG.total_degree()
            2
        """
        return sum(self.multideg)

    def subset_deg(self,V):#here V is a list of integers between 0 and the length of the list of vertices -1
        r"""
        Computes the total degree of the line bundle supported on the vertices V of the PicGraph.
        
        INPUT:
        
        - ``V`` -- (list) List of vertices of the PicGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([1,2,1],[[1,2],[3,4],[5]],[(2,3),(4,5)], [4,-1,-1])
            sage: PG.subset_deg([0,2])
            3
        """
        m = self.multideg
        return sum([m[i] for i in V])

    def subset_valence(self, V):
        r"""
        Computes the number of edges between V and its complement, for V a subset of the vertices of the PicGraph.
        
        INPUT:
        
        - ``V`` -- (list) List of vertices of the PicGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([1,2,1],[[1,2],[3,4],[5]],[(2,3),(4,5)], [4,-1,-1])
            sage: PG.subset_valence([0])
            1
        """
        if len(V) == len(self.genera()) or len(V) == 0 :
            return ZZ(0) 
        # return self.extract_subgraph(V)[0].edges()
        EV = len((self.extract_subgraph(V)[0 ]).edges())
        Vc = [i for i in range(len(self.genera())) if not i in V]
        EVc = len((self.extract_subgraph(Vc)[0 ]).edges())
        return  len(self.edges()) - EV - EVc
    
    def subset_beta(self, V):#the constant from section 4 of Abreu-Pacini, The Universal...
        r"""
        Computes the constant from section 4 of Abreu-Pacini, The Universal... for V a subset of the vertices of the PicGraph.
        
        INPUT:
        
        - ``V`` -- (list) List of vertices of the PicGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([1,2,1],[[1,2],[3,4],[5]],[(2,3),(4,5)], [4,-1,-1])
            sage: PG.subset_beta([0])
            9/2
        """
        return self.subset_deg(V) + ZZ(1)/2  * self.subset_valence(V)

    def is_vquasistable(self, v): #checks whether vquasi-stable, with respect to the vertex v
        r"""
        Check whether the the PicGraph is vquasi-stable with respect to the vertex v.
        
        INPUT:

        - ``v`` -- Stability parameter. Might be an integer (i.e. a vertex) with respect to which stability is checked in the sense of Esteves/Abreu-Pacini. Or might be a Kass-Pagani stability condition. 


        EXAMPLES::

            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [1,-1])
            sage: PG.is_vquasistable(0)
            True
            sage: V = GraphStabilitySpace(1,2)
            sage: phi = V(0,{(0,(1,2)):3, (1,):5, (2,):-5})
            sage: PGs = PicGraph([0,1],[[1,2,3],[4]],[(3,4)], [4,-4])
            sage: PGs.is_vquasistable(phi)
            False
            sage: PGs = PicGraph([0,1],[[1,2,3],[4]],[(3,4)], [3,-3])
            sage: PGs.is_vquasistable(phi)
            True
        """
        if isinstance(v, (int, Integer)):
            vertices = list(range(len(self.genera())))
            other_vertices = [x for x in vertices if not x == v]
            strict_ineq_subsets = [V + [v] for V in powerset(other_vertices)]
            for V in strict_ineq_subsets:
                # print(V)
                # print(self.subset_beta(V))
                if self.subset_beta(V) <= 0  and len(V) != len(self.genera()):
                    return False
                Vc = [i for i in vertices if not i in V]
                # print(Vc)
                # print(self.subset_beta(Vc))
                if self.subset_beta(Vc) < 0 :
                    return False
            return True
        if isinstance(v,GraphStabilityCondition): #want to check here that v is a KP stability condition, but struggling to do so. 
            vnum = self.num_verts()
            phidic = {w : v.weight(self,w) for w in range(vnum)}
            for numI0 in range(1,vnum):
                for I0 in Subsets(range(vnum)):
                    # Implement formula from Definition 4.1 in [KassPagani - The stability space of compactified universal Jacobians]
                    s = self.subset_deg(I0) - sum(phidic[w] for w in I0)
                    if abs(s)>self.subset_valence(I0)/ZZ(2):
                        return False
            return True #Maybe Johannes can put something here? # Jo: ok, gave it a try

    def laplacian(self):
        rows = []
        vertexlist = [a for a in range(len(self.genera()))]
        for v in vertexlist:
            this_row = []
            for u in vertexlist:
                if u != v:
                    this_row.append(len(self.edges_between(u,v)))
                else:
                    nn = 0
                    for u in vertexlist:
                        if u != v:
                            nn = nn - len(self.edges_between(u,v))
                    this_row.append(nn)
            rows.append(this_row)
        return matrix(rows)

    def is_principal(self):
        r"""
        Check whether the multidegree on the PicGraph is the divisor of a Piecewise-linear function. If so, output such a function. 
        
        INPUT:

        EXAMPLES::

            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [1,-1])
            sage: PG.is_principal()
            False
        """
        L = self.laplacian()
        M  =L.pseudoinverse()
        mm = M * matrix(self.multideg).transpose()
        mm0 = mm[0]
        mm = mm - matrix([mm[0] for i in range(0, mm.dimensions()[0])])
        if denominator(mm) == 1: 
            return True
        return False

    def pullback_to_subdivision(self, EE):
        G = assign_divisions(self, EE)
        GG = G.expanded_graph(newdeg = 0)
        return GG

    def vquasistable_representative(self, v):
        r"""
        Finds the unique vquasi-stable representative of the PicGraph with respect to the vertex v.
        
        INPUT:

        - ``v`` -- (integer) vertex with respect to which stability is checked

        EXAMPLES::

            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [3,-3])
            sage: PG.vquasistable_representative(0)
            [(0, 0), (0, 0)] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] []
        """
        QSlist = vquasi_stable_multidegree_list(self, v)
        for G in QSlist:
            if are_linearly_equivalent(G.expanded_graph(), self):
                return G

    def list_relevant_flows(self):
        r"""
        Outputs a list of the suzumura consistent flows with the given multidegree. 
        EXAMPLES::
            sage: from admcycles.logtaut import *
            sage: PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [-4,4]) 
            sage: PG.list_relevant_flows() 
            [[0, 0] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] {4: 2, 1: -2, 5: 1, 2: -1, 6: 1, 3: -1, 7: 0},
            [0, 0] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] {4: 1, 1: -1, 5: 2, 2: -2, 6: 1, 3: -1, 7: 0},
            [0, 0] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] {4: 1, 1: -1, 5: 1, 2: -1, 6: 2, 3: -2, 7: 0}]
            """
        flowlist = acyclic_flows(self.multideg, self.legs(), self.edges())
        return [FlowOnGraph(self.genera(), self.legs(), self.edges(), flowdict) for flowdict in flowlist]
        # BB = self.cycle_basis()
        # first = self.flow_solve(self.multideg)
        # output = [first]
        # m = max([abs(i) for i in first])
        # MM = range(-m,m)
        # d = dim(self.cycle_space())
        # e = len(self.edges())
        # for v in itertools.product(MM, repeat=d):
        #     newvect = [first[i] + sum([v[f]*BB[f][i] for f in range(0, d)]) for i in range(0, e)]
        #     output.append(newvect)
        # return [flow_from_list(self, v) for v in output]

    def incomplete_fan(self):
        r"""
        Outputs the incomplete fan for this picgraph. 
        EXAMPLES::
            sage: from admcycles.logtaut import *
            sage: G1 = PicGraph([0,0],[[1,2,3],[4,5,6]],[(1,4),(2,5),(3,6)], [4,-4])                                                                
            sage: FFF = G1.complete_fan(0)                                                                                                          
            sage: FFF.rays() 
            M(0, 0, 1),
            M(0, 1, 0),
            M(1, 0, 0),
            M(1, 1, 1),
            M(1, 1, 2),
            M(1, 2, 1),
            M(1, 2, 2),
            M(1, 3, 3),
            M(2, 1, 1),
            M(2, 1, 2),
            M(2, 2, 1),
            M(3, 1, 3),
            M(3, 3, 1)
            in 3-d lattice M
        """
        mylist = self.list_relevant_flows()
        cones = []
        for FF in mylist:
            cones.append(FF.cone())
        return Fan(cones, discard_faces = True)

    def complete_fan(self, v):
        smalllattice = self.incomplete_fan().lattice()
        QSlist = vquasi_stable_multidegree_list(self, v)
        mycones = []
        for PPG in QSlist: 
            # print("PPG", PPG)
            oldE = PPG.edges()
            EPPGqs = PPG.expanded_graph(newdeg = -1)
            # print("EPPGqs", EPPGqs)
            newE = EPPGqs.edges()
            #This graph EPPG is equipped with the quasi-stable degree. Now we need to also pull abck the degree from the oridginal graph, then take the diffeerence. 
            EPPG_other_deg = self.pullback_to_subdivision(newE)
            EPPG = PicGraph(EPPGqs.genera(), EPPGqs.legs(), EPPGqs.edges(), [EPPGqs.multideg[i] - EPPG_other_deg.multideg[i] for i in range(0, len(EPPGqs.genera()))])
            newfan = EPPG.incomplete_fan()
            biglattice = newfan.lattice()
            def oldedgemap(x):
                i = [a for a in x.dict().keys()][0]
                e = newE[i]
                for j in range(0, len(oldE)):
                    ee = oldE[j]
                    if e[0] == ee[0] or e[1] == ee[1] or e[0] == ee[1] or e[1] == ee[0]:
                        return smalllattice.basis()[j]
            # print(oldedgemap(biglattice.basis()[1]))
            HH = Hom(biglattice, smalllattice)
            latticemap = HH(oldedgemap)
            pushed_fan = FanMorphism(latticemap, newfan).codomain_fan()
            # mycones.append([c for c in pushed_fan.cones()])
            mycones = mycones + [c for c in pushed_fan.cones()]
            # print([c for c in pushed_fan.cones()])#[item for sublist in pushed_fan for item in sublist])
            #still need to take imtage; make them live in the same place!
        return Fan([a for b in mycones for a in b], discard_faces=True)




def are_linearly_equivalent(G1,G2):
    r""" Check whether two PicGraphs are linearly equivalent. It first checks that the underlying graphs are the same! If you want to be 
    flexible about pullbacks, need a new function. 
    
        INPUT:
    - ``G1`` -- (PicGraph) first PicGraph
    - ``G2`` -- (PicGraph) second PicGraph; must have same underlying graph as the first
    EXAMPLES::

        sage: from admcycles.logtaut import *
        sage: G1 = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [1,-1])
        sage: G2 = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [0,0])
        sage: are_linearly_equivalent(G1,G2)
        False
    """    
    if G1.genera() != G2.genera(): return False#, "Lists of genera do not match. "
    if G1.legs() != G2.legs(): return False#,"Lists of legs do not match. "
    if G1.edges() != G2.edges(): return False#,"Lists of edges do not match. "
    G = PicGraph(G1.genera(), G1.legs(), G1.edges(), [G1.multideg[i] - G2.multideg[i] for i in range(0, len(G1.multideg))])
    return G.is_principal()

class PicPhiGraph(StableGraph):# these should correspond to points on the compactified jacobian a la Abreu-Pacini/(or Esteves or ....)
    def __init__(self, genera, legs, edges, gen_multideg, mutable=False, check=True):
        StableGraph.__init__(self, genera, legs, edges, mutable=False, check=True)
        self.gen_multideg = gen_multideg 
        """
        the generalised multidegree puts an integer weight on each vertex,
         and ALSO picks out some edges to get a weight -1 `in the middle'. 
         It is given as a list containign two lists; the first ia a multidegree 
         as for a graph in PicGraph, the second is a list of edges. 
         """
    def __repr__(self):
        r"""
        Returns string representation of PicPhiGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PPG = PicPhiGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [[1,-1], [(1,4), (2,5)]])
            sage: PPG
            [(0, 1), (0, -1)] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] [(1, 4), (2, 5)]
        """
        return repr([(g,self.gen_multideg[0][i]) for i, g in enumerate(self._genera)]) + ' ' + repr(self._legs) + ' ' + repr(self._edges) + ' ' + repr(self.gen_multideg[1])

    def vertex_multideg(self):
        return self.gen_multideg[0]

    def divided_edges(self):
        return self.gen_multideg[1]

    def contracted_graph(self):
        return PicGraph(self.genera(), self.legs(), self.edges(), self.vertex_multideg())

    def expanded_graph(self, newdeg = -1):
        r"""
        Returns the graph obtained by subdividing along the listed edges. The new edges are given multidegree newdeg, which defaults to -1. 
        The leg labels of the new graph are a superset of the leg labels of the old graph. 
        The genera of the new vertices in the expanded graph are listed after those of the old graph. 
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: PPG = PicPhiGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [[1,-1], [(1,4), (2,5)]])
            sage: PPG.expanded_graph()
            [(0, 1), (0, -1), (0, -1), (0, -1)] [[1, 2, 3], [4, 5, 6, 7], [8, 9], [10, 11]] [(3, 6), (1, 8), (9, 4), (2, 10), (11, 5)]
        """
        new_genera = self.genera() + [ZZ(0)  for a in self.divided_edges()]#add a vertex in the middle of each edge to be subdivided
        i = max(self.leglist()) + 1  # make sure we don't repeat leg labels
        new_legs = self.legs()
        new_edges = [e for e in self.edges() if not e in self.divided_edges()] # remove the edges that get divided
        for v in self.divided_edges():
            new_legs = new_legs + [[i, i+1 ]] # add two new legs to each new vertex
            new_edges = new_edges + [(v[0 ], i),(i+1 , v[1 ])] # join them up with the old half-edges
            i = i + 2
        mymultideg = self.vertex_multideg() + [ZZ(newdeg)  for a in self.divided_edges()]#note we give the new legs weight -1 instead of 1. This is different from Sam's convention, but same as in Abreu-Pacini. I don't think it matters really.
        return PicGraph(new_genera, new_legs, new_edges, mymultideg)
    
    def is_vquasistable(self,v):
        return self.expanded_graph().is_vquasistable(v)

def assign_multidegree(G, d):# G a StableGraph, d a list of integers of same length as number of vertices
    return PicGraph(G.genera(),G.legs(),G.edges(), d)

def assign_divisions(G, E):# G a PicGraph, E a list of edges to divide
    return PicPhiGraph(G.genera(),G.legs(),G.edges(), [G.multideg, E])

# PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [1,-1])
# PG.is_vquasistable(0)

# PPG = PicPhiGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [[1,-1], [(1,4), (2,5)]])
# I commented this out - it creates problems since it would use stuff in the file that is only defined below
"""
Next: 
- list all the vquasistable multidegrees of a given graph (input a StableGraph, output a list of PicPhiGraphs)
- Give the corresponding fan in N^E
- write an algorithm to move an arbitrary tot-deg-zero divisor on Gamma to a vquasi-stable thing. 
- start to write down some nice PL functions on the fans
- map from PL functions to tautological classes?! More subtle, probably. 
"""

def vquasi_stable_multidegree_list(G, v, td = 0): # here G is a stable graph and v a vertex
    # if not td = 0:
    #     raise ValueError("Sorry, not yet implemented for non-zero total degree")
    #Not trying to do this at all efficiently for now; just want something that works. 
    valence_list = [len(stuff) for stuff in G.legs()]
    # print(valence_list)
    weight_list = [[a for a in range(1-x,x)] for x in valence_list]
    # print(weight_list)
    edge_subsets = powerset(G.edges())
    output = []
    for WW in itertools.product(*weight_list):
        for EE in edge_subsets:
            WW = list(WW)
            if sum(WW) - len(EE) == td:
                Gphi = PicPhiGraph(G.genera(), G.legs(), G.edges(), [WW, EE])
                #   print(Gphi)
                # print(Gphi.vertex_multideg(), Gphi.divided_edges())
                if Gphi.is_vquasistable(v):
                    output.append(Gphi)
    return output



#Realised that the following is covered by the `flow' concept from the StableGraph code.
class FlowOnGraph(StableGraph):
    def __init__(self, genera, legs, edges, flow, mutable=False, check=True):
        r"""
        flow puts an integer (or symbolic, or ...) weight on each half-edge, satisfying 
        w(h) + w(i(h)) = 0
         """
        StableGraph.__init__(self, genera, legs, edges, mutable=mutable, check=check)
        self.flow = flow
        if check: 
            for e in self.edges():
                if not self.flow[e[0]] + self.flow[e[1]] == 0:
                    raise ValueError("this is not a flow! Opposite half-edges should have opposite weight. ")

    def __repr__(self):
        r"""
        Returns string representation of FlowOnGraph.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: WG = FlowOnGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:4 })
            sage: WG
            [0, 0] [[1, 2, 3], [4, 5, 6, 7]] [(1, 4), (2, 5), (3, 6)] {1: 2, 4: -2, 2: 1, 5: -1, 3: 0, 6: 0, 7: 4}
        """
        return repr(self._genera) + ' ' + repr(self._legs) + ' ' + repr(self._edges) + ' ' + repr(self.flow)

    def copy(self, mutable=True):
        r"""
        Return a copy of this graph.

        When it is asked for an immutable copy of an immutable graph the
        current graph is returned without copy.

        INPUT:

        - ``mutable`` - (boolean, default ``True``) whether the returned graph must
          be mutable

        EXAMPLES::

            sage: from admcycles.logtaut import FlowOnGraph
            sage: WG = FlowOnGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:0 })
            sage: WG2 = WG.copy()
            sage: WG2 == WG
            True
            sage: WG2.is_mutable()
            True
            sage: WG2 is WG
            False

            sage: WG.copy(mutable=False) is WG
            True
        """
        if not self.is_mutable() and not mutable:
            # avoid copy when immutability holds for both
            return self
        G = StableGraph.copy(self, mutable)
        return FlowOnGraph(G._genera, G._legs, G._edges, copy(self.flow), mutable)

    def edge_list_format(self):
        return [self.flow[e[0]] for e in self.edges()]

    def has_vanishing_outgoing_slopes(self):
        r"""
        Checks if slope vanishes at markings.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import FlowOnGraph
            sage: WG = FlowOnGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:4 })
            sage: WG.has_vanishing_outgoing_slopes()
            False
            sage: WG = FlowOnGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:0 })
            sage: WG.has_vanishing_outgoing_slopes()
            True
        """
        return all(self.flow[h]==0 for h in self.list_markings())
    
    def zero_flow_contraction(self):
        r"""
        Return the FlowOnGraph obtained by contracting all edges of flow zero.
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import FlowOnGraph
            sage: WG = FlowOnGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:4 })
            sage: WG.zero_flow_contraction()
            [0] [[1, 2, 4, 5, 7]] [(1, 4), (2, 5)] {1: 2, 4: -2, 2: 1, 5: -1, 7: 4}
        """
        G = self.copy(mutable=True)
        for e in self.edges():
            if self.flow[e[0]]==0:
                G.contract_edge(e)
                G.flow.pop(e[0])
                G.flow.pop(e[1])
        return G        
        
    
    def _digraph(self, contract = False, dictionaries = False):
        r"""
        Return a Sage DiGraph representing the FlowOnGraph. It has a directed edge for each edge with positive flow
        and two directed edges in opposite direction for an edge with vanishing flow.

        INPUT:

        - ``contract`` -- (bool, default: False) return graph where edges of flow zero are contracted 
        
        - ``dictionaries`` -- (bool, default: False) return tuple (Gamma, dicv, dice) mapping vertices and 
          edges of the StableGraph to the vertices and edges of the DiGraph

        EXAMPLES::
        
            sage: from admcycles.logtaut import FlowOnGraph
            sage: WG = FlowOnGraph([0,1,2],[[1,2,3,4],[5,6,7,8],[9]],[(1,4),(2,5),(3,6),(8,9)], {1 : 2, 4: -2, 2:1, 5:-1, 3:0, 6:0, 7:0, 8:-3, 9:3 })
            sage: D = WG._digraph()
            sage: D.edges()
            [(0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 2, 3)]
            sage: D2 = WG._digraph(contract=True)
            sage: D2.edges()
            [(0, 0, 1), (0, 0, 2), (0, 1, 3)]
        """
        if contract:
            return self.zero_flow_contraction()._digraph(dictionaries=dictionaries)
        vertices = list(range(self.num_verts()))
        edges = []
        for e0,e1 in self.edges():
            if self.flow[e0]<=0: #negative flow = going out of vertex, in direction of half-edge e0
                edges.append((self.vertex(e0), self.vertex(e1), -self.flow[e0]))
            if self.flow[e0]>=0: #positive flow = going into vertex, in direction of half-edge e0
                edges.append((self.vertex(e1), self.vertex(e0), self.flow[e0]))
            # for self.flow[e0]==0, both edges are added
        return DiGraph([vertices,edges], format='vertices_and_edges', multiedges=True, loops=True)

    def is_Suzumura_consistent(self):
        r"""
        Checks that the flow has no strict directed cycles.
        
        EXAMPLES::

            sage: from admcycles.logtaut import FlowOnGraph
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4]],[(1,3),(2,4)], {1 : 2, 2: 3, 3: -2, 4: -3})
            sage: WG.is_Suzumura_consistent()
            True
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4]],[(1,3),(2,4)], {1 : 2, 2: -3, 3: -2, 4: 3})
            sage: WG.is_Suzumura_consistent()
            False
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4]],[(1,3),(2,4)], {1 : 0, 2: -3, 3: 0, 4: 3})
            sage: WG.is_Suzumura_consistent()
            False
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4]],[(1,3),(2,4)], {1 : 0, 2: 0, 3: 0, 4: 0})
            sage: WG.is_Suzumura_consistent()
            True
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4,5,6]],[(1,3),(2,4),(5,6)], {1 : 0, 2: 0, 3: 0, 4: 0, 5 : 1, 6 : -1})
            sage: WG.is_Suzumura_consistent()
            False
            sage: WG = FlowOnGraph([1,1],[[1,2],[3,4,5,6]],[(1,3),(2,4),(5,6)], {1 : 0, 2: 0, 3: 0, 4: 0, 5 : 0, 6 : 0})
            sage: WG.is_Suzumura_consistent()
            True
            sage: WG = FlowOnGraph([1,1,1],[[1,2],[3,4],[5,6]],[(2,3),(4,5),(6,1)], {1:-1,6:1,2:-7,3:7,4:-1,5:1})
            sage: WG.is_Suzumura_consistent()
            True
            sage: WG = FlowOnGraph([1,1,1],[[1,2],[3,4],[5,6]],[(2,3),(4,5),(6,1)], {1:-1,6:1,2:7,3:-7,4:1,5:-1})
            sage: WG.is_Suzumura_consistent()
            False
        """
        return self._digraph(contract=True).is_directed_acyclic()
    
    def cone(self):
        r"""
        Returns cone of edge-length-assignments such that the flow can be realised by a PL function on the graph with those edge-lengths. 
        Cf. Lemma 4.4 of [Holmes, Extending the double ramiﬁcation cycle by resolving the Abel-Jacobi map, JIMJ]. 
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import *
            sage: FG = FlowOnGraph([0,0],[[1,2],[4,5]],[(1,4),(2,5)], {1 : 2, 4: -2, 2:1, 5:-1})
            sage: FG.cone().rays()
            M(1, 2) in 2-d lattice M
            sage: FG = FlowOnGraph([0,0,0],[[1,2],[4,5,6],[7]],[(1,4),(6,7)], {1 : 2, 4: -2, 2:1, 5:-1, 6:0, 7:0})
            sage: FG.cone().rays()
            M(0, 1),
            M(1, 0)
            in 2-d lattice M
        """
        B = self.cycle_basis()
        d = len(self.edges())
        vlist = []
        for j in range(0, d):
            a = [0 for i in range(0, d-1)]
            a.insert(j, 1)
            vlist.append(a)
        for b in B: 
            vlist.append([b[i]*self.flow[self.edges()[i][0]] for i in range(0, len(b))])
            vlist.append([-b[i]*self.flow[self.edges()[i][0]] for i in range(0, len(b))])
        return Cone(vlist).dual()

    
def flow_from_list(G, ll):
    r"""
    Take a StableGraph and a list of integers of length equal to number of edges, and outputs a FlowOnGraph,  with zero flow on outgoing legs. 
     INPUT:
    - ``G`` -- (StableGraph)
    - ``ll`` -- (list) must have same length as number of edges of G
    EXAMPLES::
    
    """
    flowdict = {}
    for e in range(0, len(G.edges())):
        flowdict[G.edges()[e][0]] = ll[e]
        flowdict[G.edges()[e][1]] = -ll[e]
    for h in G.list_markings():
        flowdict[h] = 0
    return FlowOnGraph(G.genera(), G.legs(), G.edges(), flowdict)
            
class GraphStabilityCondition(ModuleElement):
    r"""
    A Kass-Pagani stability condition.
    """
    def __init__(self, parent, d, degdict):
        r"""
        INPUT:

        parent : a class:`GraphStabilitySpace`
        d : total degree
        degdict : a dictionary
        
        The dictionary degdict assigns vertex weights for basic graphs (corresponding
        to a basis of the space of stability conditions). Its keys are::
        
            - (h,m) : tuple of genus h and tuple m of markings
                      gives weight of associated vertex in graph with 2 vertices, 1 edge
                      convention: 1 in m (for n>0), or h<g/2 (for n=0)
            - (i,)  : tuple of integer i, giving index of a marking
                      gives weight of vertex containing i in graph with 2 vertices (genera 0, g-1)
                      connected by 2 edges, with genus 0 vertex carrying precisely marking i
        
        EXAMPLES::

            sage: from admcycles.logtaut import GraphStabilitySpace
            sage: from admcycles import StableGraph
            sage: V = GraphStabilitySpace(1,2)
            sage: phi = V(0,{(0,(1,2)):3, (1,):5, (2,):-5})
            sage: G = StableGraph([1,0],[[5],[3,1,2]],[(5,3)])
            sage: phi.weight(G,1)
            3
            sage: phi.weight(G,0)
            -3
        
        TESTS::

            sage: from admcycles.logtaut import *
            sage: from admcycles import list_strata
            sage: V = GraphStabilitySpace(1,2)
            sage: phi = V(0,{(0,(1,2)):3, (1,):5, (2,):-5})
            sage: for e in range(3):
            ....:     for gamma in list_strata(1,2,e):
            ....:         for v in range(gamma.num_verts()):
            ....:             print(gamma,v,phi.weight(gamma,v))
            ....:
            [1] [[1, 2]] [] 0 0
            [0] [[1, 2, 3, 4]] [(3, 4)] 0 0
            [0, 1] [[1, 2, 3], [4]] [(3, 4)] 0 3
            [0, 1] [[1, 2, 3], [4]] [(3, 4)] 1 -3
            [0, 0] [[1, 2, 5], [3, 4, 6]] [(3, 4), (5, 6)] 0 3
            [0, 0] [[1, 2, 5], [3, 4, 6]] [(3, 4), (5, 6)] 1 -3
            [0, 0] [[1, 3, 5], [2, 4, 6]] [(3, 4), (5, 6)] 0 5
            [0, 0] [[1, 3, 5], [2, 4, 6]] [(3, 4), (5, 6)] 1 -5
        """
        ModuleElement.__init__(self, parent)
        
        self._degdict = degdict
        self.d = d
        
        @cached_function
        def zero_weight(gamma, v):
            r"""
            Underlying weight function before degree shift.
            """
            g = gamma.g()
            n = gamma.n()
            #If gamma is not in canonical_label form, call the function again
            H = gamma.copy()
            dicv, _ = H.set_canonical_label(certificate=True)
            H.set_immutable()
            if gamma != H:
                return zero_weight(H, dicv[v])
            
            #TODO: check that g,n agree with parent g,n
            if gamma.num_verts()==1:
                return ZZ(0)
            
            if gamma.num_verts()==2 and gamma.num_edges()==1:
                if n==0:
                    if gamma.genera(v)<gamma.genera(1-v):
                        return degdict[(gamma.genera(v),())]
                    elif gamma.genera(v)==gamma.genera(1-v):
                        return ZZ(0)
                    else:
                        return -degdict[(gamma.genera(1-v),())]
                if 1 not in gamma.legs(v):
                    v=1-v
                    sign = -ZZ(1)
                else:
                    sign = ZZ(1)
                return sign*degdict[(gamma.genera(v),gamma.list_markings(v))]
            
            if sorted(gamma.genera())==[0,g-1] and gamma.num_edges()==2:
                u = gamma.genera().index(0)
                if len(gamma.legs(u))==3 and len(gamma.list_markings(u))==1:
                    j = gamma.list_markings(u)
                    sign = ZZ(-1)**(u != v)
                    return sign*degdict[j]
            
            # The above concludes the input of the base cases from degdict
            # Now we need to start the actual recursion
            # First we contract all edges not having EXACTLY one half-edge at v and see if this changes the graph
            # if so, we compute the weight of v as - sum of other weights
            H = gamma.copy()
            dicv = H.contract_edge([e for e in gamma.edges() if sum(1 for a in e if a in gamma.legs(v))!=1],adddata=True)
            
            if H != gamma or gamma.num_verts()>2:
                H.set_immutable()
                return -sum([zero_weight(H,w) for w in range(H.num_verts()) if w!=dicv[v]], ZZ(0))
            
            # Now we know that gamma has precisely two vertices, at least two edges and no self-edges
            if n == 0:
                return ZZ(0) # see Kass-Pagani, Proposition 3.9
            # Compute E3 = weight of genus zero vertex in (g=0) -3 edges- (g-2; 1,...,n)
            if g>=2:
                E3 = -sum(degdict[(i,)] for i in range(1,n+1))/ZZ(2*g-2)
            else:
                E3 = 0 # will not appear with nonzero coefficient
            e = gamma.num_edges()
            h = gamma.genera(v)
            return (e-2+2*h)*E3+sum(degdict[(i,)] for i in gamma.list_markings(v))
        
        self._zero_weight = zero_weight
        
    def weight(self, gamma, v):
        g = gamma.g()
        zw = self._zero_weight(gamma,v)
        if g != 1:
            return zw + self.d/(ZZ(2)*g-2)*(ZZ(2)*gamma.genera(v)-2+gamma.num_legs(v))
        return zw + self.d*ZZ(1 in gamma.legs(v))

    def _compatibility_check(self, maxedge=None):
        r"""
        Checks compatibility of the stability condition with all edge contractions
        of stable graphs (for up to maxedge edges).
        
        EXAMPLES::
        
            sage: from admcycles.logtaut import GraphStabilitySpace
            sage: V = GraphStabilitySpace(3,2)
            sage: phi = V(0,{(0,(1,2)):17, (1,(1,)):9, (1,(1,2)):-4, (2,(1,)):-2, (2,(1,2)):0, (1,):0, (2,):-9})
            sage: phi._compatibility_check()
            True
            sage: phi = V(5,{(0,(1,2)):17, (1,(1,)):9, (1,(1,2)):-4, (2,(1,)):-2, (2,(1,2)):0, (1,):0, (2,):-9})
            sage: phi._compatibility_check()
            True
            sage: V = GraphStabilitySpace(2,2)
            sage: phi = V(9,{(0,(1,2)):17, (1,(1,)):9, (1,(1,2)):-4, (1,):0, (2,):-9})
            sage: phi._compatibility_check()
            True
            sage: V = GraphStabilitySpace(3,0)
            sage: phi = V(0,{(1,()):8})
            sage: phi._compatibility_check()
            True
            sage: V = GraphStabilitySpace(5,0)
            sage: phi = V(-1,{(1,()):8, (2,()):-3})
            sage: phi._compatibility_check(5)
            True
            sage: V = GraphStabilitySpace(0,5)
            sage: phi = V(17,{(0,(1,2)):8, (0,(1,3)):3, (0,(1,4)):-1, (0,(1,5)):8, (0,(1,2,3)):9, (0,(1,2,4)):-3, (0,(1,2,5)):0, (0,(1,3,4)):-5, (0,(1,3,5)):2, (0,(1,4,5)):-133})
            sage: phi._compatibility_check()
            True
        """
        g, n = self.parent()._g, self.parent()._n
        if maxedge is None:
            maxedge = 3*g-3
        from admcycles import list_strata
        for d in range(1,maxedge+1):
            for gamma in list_strata(g,n,d):
                for e in gamma.edges():
                    H = gamma.copy()
                    av, _, vnum, _ = H.contract_edge(e,adddata=True)
                    H.set_immutable()
                    if not sum(self.weight(gamma,w) for w in vnum) == self.weight(H,av):
                        return (False, gamma,e)
        return True

    def copy(self):
        P = self.parent()
        return P.element_class(P, {g: t.copy() for g, t in self._terms.items()})

    def __neg__(self):
        P = self.parent()
        return P.element_class(P, -self.d, {k:-self._degdict[k] for k in self._degdict})

    def _add_(self, other):
        r"""
        TESTS::

            sage: from admcycles import TautologicalRing
            sage: R = TautologicalRing(1, 1)
            sage: R(1) + 1
            Graph :      [1] [[1]] []
            Polynomial : 2
            sage: 1 + R(1)
            Graph :      [1] [[1]] []
            Polynomial : 2
        """
        P = self.parent()
        return P.element_class(P, self.d+other.d, {k:self._degdict[k]+other._degdict[k] for k in self._degdict})

    def _lmul_(self, other):
        r"""
        Scalar multiplication by ``other``.

        TESTS::

            sage: from admcycles import TautologicalRing
            sage: R = TautologicalRing(2, 2)
            sage: -3/5 * R.psi(1)
            Graph :      [2] [[1, 2]] []
            Polynomial : -3/5*psi_1
            sage: 0 * R.psi(1) == 1 * R.zero() == R.zero()
            True
            sage: assert (0 * R.psi(1)).parent() is R
            sage: assert (1 * R.zero()).parent() is R
        """
        P = self.parent()
        assert parent(other) is self.base_ring()
        return P.element_class(P, other*self.d, {k:other*self._degdict[k] for k in self._degdict})

    def __bool__(self):
        r"""
        TESTS::

            sage: from admcycles import TautologicalRing
            sage: R = TautologicalRing(1, 1)
            sage: bool(R.psi(1))
            True
            sage: bool(R.zero())
            False
        """
        return not (self.d.is_zero() and all(self._degdict[k] for k in self._degdict))

    # Python 2 support
    __nonzero__ = __bool__


class GraphStabilitySpace(UniqueRepresentation, Parent):
    r"""
    The space of Kass-Pagani stability conditions.
    """
    Element = GraphStabilityCondition

    @staticmethod
    def __classcall__(cls, g, n=None, base_ring=None):
        if not isinstance(g, numbers.Integral) or g < 0:
            raise ValueError('g must be a non-negative integer')
        g = ZZ(g)
        if n is None:
            n = ZZ.zero()
        elif isinstance(n, numbers.Integral):
            if n < 0:
                raise ValueError('n must be a non-negative integer')
            n = ZZ(n)
        else:
            raise TypeError('invalid input')

        if base_ring is None:
            base_ring = QQ
        elif base_ring not in _CommutativeRings:
            raise ValueError('base_ring (={}) must be a commutative ring'.format(base_ring))

        if (g, n) in [(0, 0), (0, 1), (0, 2), (1, 0)]:
            raise ValueError('unstable pair (g,n) = ({}, {})'.format(g, n))

        return super(GraphStabilitySpace, cls).__classcall__(cls, g, n, base_ring)

    def __init__(self, g, n, base_ring):
        r"""
        INPUT:

        g : integer
          genus
        n : integer
          number of markings          
        base_ring : ring
          base ring
        """
        Parent.__init__(self, base=base_ring, category=VectorSpaces(base_ring))
        self._g = g
        self._n = n

    def _coerce_map_from_(self, other):
        r"""
        TESTS::

            sage: from admcycles import TautologicalRing
            sage: TautologicalRing(1, 1, base_ring=QQ['x','y']).has_coerce_map_from(TautologicalRing(1, 1, base_ring=QQ))
            True

            sage: M11st = TautologicalRing(1, 1, moduli='st')
            sage: M11ct = TautologicalRing(1, 1, moduli='ct')
            sage: M11st.has_coerce_map_from(M11ct)
            False
            sage: M11ct.has_coerce_map_from(M11st)
            True
        """
        if isinstance(other, GraphStabilitySpace) and \
           self._g == other._g and \
           self._n == other._n and \
           self.base_ring().has_coerce_map_from(other.base_ring()):
            return True

    def _base_tuples(self):
        return ((1,(1,2,3))) #TODO: implement

    def _an_element_(self):
        #TODO: return something more interesting
        return self.zero()

    def some_elements(self):
        r"""
        Return some elements in this tautological ring.

        This is mostly used for sage test system.

        EXAMPLES::

            sage: from admcycles import TautologicalRing
            sage: _  = TautologicalRing(0, [4, 5, 7]).some_elements()
            sage: _ = TautologicalRing(2, [4, 7]).some_elements()
        """
        raise NotImplementedError()

    def zero(self):
        r"""
        Return the zero element.

        EXAMPLES::

            sage: from admcycles import TautologicalRing
            sage: TautologicalRing(0, 4).zero()
            0
        """
        return self.element_class(self, self.base_ring().zero(), {k:self.base_ring().zero() for k in self._base_tuples()})

    def _element_constructor_(self, d, degdict):
        r"""
        TESTS::

            sage: from admcycles import TautologicalRing, StableGraph
            sage: R = TautologicalRing(2,1)
            sage: R(2/3)
            Graph :      [2] [[1]] []
            Polynomial : 2/3

        From a stable graph with decorations::

            sage: g = StableGraph([1], [[1,2,3]], [(2,3)])
            sage: R(g)
            Graph :      [1] [[1, 2, 3]] [(2, 3)]
            Polynomial : 1

        A stable graph outside of the open set defines by the moduli gives zero::

            sage: Rct = TautologicalRing(2, 1, moduli='ct')
            sage: Rct(g)
            0

        From a sequence of decorated strata::

            sage: from admcycles.admcycles import decstratum
            sage: gg = StableGraph([2], [[1]], [])
            sage: arg = [decstratum(g), decstratum(gg, kappa=[[1]])]
            sage: R(arg)
            Graph :      [2] [[1]] []
            Polynomial : (kappa_1)_0
            <BLANKLINE>
            Graph :      [1] [[1, 2, 3]] [(2, 3)]
            Polynomial : 1

        Empty argument::

            sage: from admcycles import TautologicalRing
            sage: TautologicalRing(1, 1)([])
            0
        """
        return self.element_class(self, d, degdict)
 

def naive_completeness_check(FF, n):
    d = FF.dim()
    NN = range(0,n)
    out = []
    for v in itertools.product(NN, repeat=d):
        if not FF.support_contains(v):
            out.append(v)
            print("missing", v)
    return out

def is_affine_complete(FF):#checks whether a fan in the positive orthant completely fills the interior of that orthant
    d = FF.lattice_dim()
    posvlist = []
    for j in range(0, d):
        a = [0 for i in range(0, d-1)]
        a.insert(j, 1)
        posvlist.append(a)
    negvlist = [[-b for b in a] for a in posvlist]
    conelist = [c for C in FF.cones() for c in C]  
    for S in powerset(range(0, d)):
        if len(S) != 0:
            rays = [negvlist[i] for i in S] + [posvlist[i] for i in range(0, d) if not i in S]
            conelist.append(Cone(rays, lattice = FF.lattice()))
    return Fan(conelist, discard_faces = True).is_complete()



#from Aaron Pixton: 
def acyclic_flows(weights, legs, edges):
    def leg_in_edge(l):
        for e in edges:
            if l == e[0] or l== e[1]:
                return 1
        return 0
    Linternal = [[l for l in L if leg_in_edge(l) == 1] for L in legs]
    Loutgoing = [[l for l in L if leg_in_edge(l) == 0] for L in legs]
    Loutgoing = [a for b in Loutgoing for a in b]
    Loutgoing = list(set(Loutgoing))
    internal_dicts = acyclic_recur(weights, [0 for i in range(len(weights))], Linternal, edges, {})
    dicts = []
    for DD in internal_dicts:
        for L in Loutgoing:
            DD[L] = 0
    return internal_dicts

# notes on source_constraints logic:
# 1 if must be a source (connected by a 0 to a source)
# -2 if cannot be a source (skipped over when looking for earliest source)
# -1 if cannot be a source but will be eligible after 1's are processed
#    (connected by non-0 to a source)
def acyclic_recur(weights, source_constraints, legs, edges, flow_dict):
  ans_list = []
  n = len(weights)
  maxc = max(source_constraints)
  if maxc < 1:
    for i in range(n):
      if source_constraints[i] == -1:
        source_constraints[i] = 0
  done = true
  for i in range(n):
    if weights[i] < 0:
      continue
    if source_constraints[i] < 0:
      continue
    if maxc == 1 and source_constraints[i] < 1:
      continue
    Lincident = [x for x in legs[i] if not x in flow_dict]
    k = len(Lincident)
    if k == 0:
      continue
    done = false
    Lpair = []
    for x in Lincident:
      for e in edges:
        if e[0] == x:
          Lpair.append(e[1])
          break
        if e[1] == x:
          Lpair.append(e[0])
          break
    Lvert = []
    for l in Lpair:
      for j in range(n):
        if l in legs[j]:
          Lvert.append(j)
          break
    for new_flow in IntegerVectors(weights[i],k):
      violates_constraints = false
      for j in range(k):
        if new_flow[j] == 0:
          if maxc < 1 and Lvert[j] < i or source_constraints[Lvert[j]] < 0:
            violates_constraints = true
            break
        else:
          if Lvert[j] == i or source_constraints[Lvert[j]] == 1:
            violates_constraints = true
            break
      if violates_constraints:
        continue
      if not set([Lvert[j] for j in range(k) if new_flow[j] == 0]).isdisjoint(set([Lvert[j] for j in range(k) if new_flow[j] > 0])):
        continue
      new_weights = copy(weights)
      new_constraints = copy(source_constraints)
      new_flow_dict = copy(flow_dict)
      if maxc < 1:
        for j in range(i):
          new_constraints[j] = -2
      for j in range(k):
        x = new_flow[j]
        new_weights[Lvert[j]] += x
        new_flow_dict[Lincident[j]] = x
        new_flow_dict[Lpair[j]] = -x
        if x == 0:
          new_constraints[Lvert[j]] = 1
        else:
          new_constraints[Lvert[j]] = -1
      new_weights[i] = 0
      new_constraints[i] = 0
      ans_list += acyclic_recur(new_weights, new_constraints, legs, edges, new_flow_dict)
    if maxc == 1:
      return ans_list
  if max(weights) == 0 and done:
    return [flow_dict]
  return ans_list








  """
now moving to PL functions
"""

# class FiniteCat(Category):
#     def __init__(self, graph_dict, composition, check = False):
#         r"""Input:
#         graph_dict a dictionary of dictionaries. Keys at first level are objects, keys at second level are (targets of outgoing edges, values at second level are lists of vertices (all need to have a common parent). )
#         composition is a the composition rule for the category. It is a dictionary whose keys are ordered pairs (`tuples' of length 2, like (1,2) ) of composable morphisms, and whose value is the composite. 
#         """
#         sage.graphs.digraph.DiGraph.__init__(self, data = graph_dict, format='dict_of_dicts', loops = True, vertex_labels=True,  multiedges=True, weighted = True)
#         self.graph_dict = graph_dict
#         self.composition = composition
#         if check:
#             return NotImplementedError("Idea is to check that composition is actually defined on all pairs of arrows - to do. ")
#     def __repr__(self):
#         return "Finite category with " + str(len(self.graph_dict)) + " objects. "
#     def composite(self, e1, e2):
#         r"""compose two arrows"""
#         return self.composition[(e1, e2)]
#     def hom_set(self, v1, v2):
#         r"""homomorphisms from first to second object"""
#         return self.graph_dict[v1][v2]


# class As (Category):
#     def super_categories(self):
#         return []

#     class ParentMethods:
#         def fA(self):
#             return "A"
#         f = fA

# class GeneratedSubCat(Category):
#     def super_categories(self):
#         return []
#     def __init__(self, morphism_tuple, check = False):
#         r"""
#         I think we want to think of this as being a (non-full!) subcategory of some given category. We give a finite list of objects and of morphisms between them. Then this shoudl be the smallest subcat containing all of these things. 
#         In fact, we could just give a list of the morphisms, since these know their sources and targets. 
        
#         INPUT:
#         - ``morphism_tuple`` -- (tuple) A tuple of objects in some given category. Taking it as a tuple since sage wants something hashable. 
#         """
#         if len(morphism_tuple) == 0:
#             return ValueError('Without any morphisms we cant guess the parent category. ')
#         dlist = [[f.domain(), f.codomain()] for f in morphism_tuple]
#         elist  = [a for b in dlist for a in b]
#         self.objects = list(set(elist))#collect together all the domains and codomains of all the morphisms into one list
#         self.starting_morphisms = list(morphism_tuple)
#         #         graphdict = {A:{} for A in cones}
#         # for F in facemaps:
#         #     graphdict[F.domain()][F.codomain()] = [F]
#         graphdict = {A:{B:[] for B in self.objects} for A in self.objects}
#         for F in self.starting_morphisms:
#             asd = graphdict[F.domain()][F.codomain()]
#             graphdict[F.domain()][F.codomain()] = asd + [F]
#         self.graphdict = graphdict
#         self.graph = DiGraph(data = graphdict, format='dict_of_dicts', loops = True, vertex_labels=True,  multiedges=True, weighted = True)
#         return None

        # DiGraph.__init__(self, data = graph_dict, format='dict_of_dicts', loops = True, vertex_labels=True,  multiedges=True, weighted = True)
        # self.graph_dict = graph_dict
        # if isinstance(composition, dict):
        #     def fun(f, g):
        #         return composition[(f,g)]
        #     self.composition = fun
        # else: self.composition = composition
        # if check:
        #     return NotImplementedError("Idea is to check that composition is actually defined on all pairs of arrows - to do. ")
    # def __repr__(self):
    #     return "Finite category with " + str(len(self.graph_dict)) + " objects. "
    # def composite(self, e1, e2):
    #     r"""compose two arrows. Here the ordering is important. This is supposed to be consistent with writing e1*e2 if e1 and e2 are functions. In other words, we assume that e2 goes from a to b and e1 goes from b to c, and the composite goes from a to c. """
    #     return self.composition(e1, e2)
    # def hom_set(self, v1, v2):
    #     r"""homomorphisms from first to second object"""
    #     return self.graph_dict[v1][v2]
    # def objects(self):
    #     return list(self.graph_dict)

class FiniteCat(sage.graphs.digraph.DiGraph):
    def __init__(self, objects, gen_morphisms, check = False):
        r"""
        I think we want to think of this as being a (non-full!) subcategory of some given category. We give a finite list of pbjects and of morphisms between them. 
        
        INPUT:
        - ``objects`` -- (list) a list of objects; shoudl all have same parent. 
        - ``gen_morphisms`` -- (list) a list of objects; sources and targets shoudl be among the objects. We will add in composites automatically. We require these to have a domain() and a codomain() which are among the given objects. 
        # - ``morphism_equality`` -- (function) a function which given two morphisms in the bigger category, tells us whether they are equal
        """
        self.objects = objects
        self.gen_morphisms = gen_morphisms
        graph_dict = {A:{} for A in objects}
        for F in gen_morphisms:
            graph_dict[F.domain()][F.codomain()] = [F]
        sage.graphs.digraph.DiGraph.__init__(self, data = graph_dict, format='dict_of_dicts', loops = True, vertex_labels=True,  multiedges=True, weighted = True)
        if check:
            return NotImplementedError, "could try to check all hom sets are finite, but that sounds like a lot of work! Also if not finite then algorithm may not terminate (word problem for groups)"
    def __repr__(self):
        return "Finite category with " + str(len(self.objects)) + " objects. "
    def composite(self, p1, p2):
        r"""compose two paths. Here the ordering is important. This is supposed to be consistent with writing e1*e2 if e1 and e2 are functions. In other words, we assume that e2 goes from a to b and e1 goes from b to c, and the composite goes from a to c. """
        return NotImplementedError
    def hom_set(self, v1, v2):
        r"""homomorphisms from first to second object"""
        return NotImplementedError, "this is bascially word problem for group presentations"
    def objects(self):
        return list(self.graph_dict)
    def generating_morphisms(self):
        return self.gen_morphisms
    




# class FiniteCat(sage.graphs.digraph.DiGraph):
#     def __init__(self, graph_dict, composition, check = False):
#         r"""
#         I think we want to think of this as being a (non-full!) subcategory of some given category. We give a finite list of pbjects and of morphisms between them. Then this shoudl be the smallest subcat containing all of these things. 
#         In fact, we could just give a list of the morphisms, since these know their sources and targets. 
        
#         INPUT:
#         - ``graph_dict`` -- (dict) a dictionary of dictionaries. Keys at first level are objects, keys at second level are targets of outgoing edges, values at second level are lists of vertices (all need to have a common parent).
#         - ``composition`` -- the composition rule for the category. Can be given as a dictionary or a function. If a dictionary, then the keys are ordered pairs (`tuples' of length 2, like (1,2) ) of composable morphisms, and whose value is the composite. Here the ordering is important. This is supposed to be consistent with writing e1*e2 if e1 and e2 are functions. In other words, we assume that e2 goes from a to b and e1 goes from b to c, and the composite goes from a to c.
#         """
#         sage.graphs.digraph.DiGraph.__init__(self, data = graph_dict, format='dict_of_dicts', loops = True, vertex_labels=True,  multiedges=True, weighted = True)
#         self.graph_dict = graph_dict
#         if isinstance(composition, dict):
#             def fun(f, g):
#                 return composition[(f,g)]
#             self.composition = fun
#         else: self.composition = composition
#         if check:
#             return NotImplementedError("Idea is to check that composition is actually defined on all pairs of arrows - to do. ")
#     def __repr__(self):
#         return "Finite category with " + str(len(self.graph_dict)) + " objects. "
#     def composite(self, e1, e2):
#         r"""compose two arrows. Here the ordering is important. This is supposed to be consistent with writing e1*e2 if e1 and e2 are functions. In other words, we assume that e2 goes from a to b and e1 goes from b to c, and the composite goes from a to c. """
#         return self.composition(e1, e2)
#     def hom_set(self, v1, v2):
#         r"""homomorphisms from first to second object"""
#         return self.graph_dict[v1][v2]
#     def objects(self):
#         return list(self.graph_dict)






# def Digraph_to_FiniteCat(DG):
#     if not DG.is_directed_acyclic():
#         return ValueError("Graph is not directed acyclic, so I don't know how to define composition")
#     # if not len(DG.multiple_edges()) == 0:
#     #     return ValueError("Graph has multiple edges, so I don't know how to define composition. ")
#     objectlist = DG.vertices()
#     mydict = {}
#     for S in objectlist:
#         outgoingdict = {}
#         for T in objectlist: 
#             return True


from admcycles.admcycles import *

def list_maximal_strata(g, n):
    return list_strata(g, n, 3*g - 3 + n)



# OK, this global stuff is hard; let's do something local. Still need to define a PL/PP function on a fan in a lattice. 

# v = vector([0,1]) 
# f = sage.geometry.fan.RationalPolyhedralFan([(0,)], [v], None)
# print(f)
# class ConeMorphism():
#     def __init__(self, domain_cone, codomain_cone, latticemap, check = True):
#         self.domain_cone = domain_cone
#         self.codomain_cone = codomain_cone
#         self.latticemap = latticemap
#         if check:
#             # print("checking", self.domain_cone, self.codomain_cone, self.latticemap)
#             assert latticemap in Hom(domain_cone.lattice(), codomain_cone.lattice())
#             fm = FanMorphism(latticemap, Fan([domain_cone]), codomain = Fan([codomain_cone]))
#     def compose(self, CM, check = True):
#         r"""Composing two cone morphisms. 
#         EXAMPLES::

#             sage: from admcycles.logtaut import *
#             sage: C3 = Cone([[0,1,0], [1,0,1]])
#             sage: C2 = Cone([[0,1],[1,0]])
#             sage: C1 = Cone([[1]])
#             sage: CM32 = ConeMorphism(C3, C2, Hom(C3.lattice(), C2.lattice())([[1,0],[0,1],[0,0]]))
#             sage: CM21 = ConeMorphism(C2, C1, Hom(C2.lattice(), C1.lattice())([[1],[0]]))
#             sage: CM31 = ConeMorphism(C3, C1, Hom(C3.lattice(), C1.lattice())([[1],[0], [0]]))
#             sage: CM21.compose(CM32, check = True) == CM31
#             True
#             """
#         assert self.domain_cone == CM.codomain_cone
#         return ConeMorphism(CM.domain_cone, self.codomain_cone, self.latticemap * CM.latticemap, check = check)
#     def __eq__(self, other):
#         if not self.domain_cone == other.domain_cone:
#             return False
#         if not self.codomain_cone == other.codomain_cone:
#             return False
#         for R in self.domain_cone.rays():
#             if not self.latticemap(R) == other.latticemap(R):
#                 return False
#         return True
#     def domain(self): 
#         return self.domain_cone
#     def codomain(self): 
#         return self.codomain_cone

class AbstractFanMorphism():
    def __init__(self, latticemap, domain_fan, codomain_fan, check = True):
        self.fan_morphism = FanMorphism(latticemap, domain_fan, codomain_fan, check = check)
        self.latticemap = latticemap
        self.domain_fan = domain_fan
        self.codomain_fan = codomain_fan
        self.latticemap = latticemap
        # if check:
        #     # print("checking", self.domain_cone, self.codomain_cone, self.latticemap)
        #     assert latticemap in Hom(domain_cone.lattice(), codomain_cone.lattice())
        #     fm = FanMorphism(latticemap, Fan([domain_cone]), codomain = Fan([codomain_cone]))
    def compose(self, CM, check = True):
        r"""Composing two fan morphisms. 
        EXAMPLES::

            sage: from admcycles.logtaut import *
            sage: F3 = Fan([Cone([[0,1,0], [1,0,1]])])
            sage: F2 = Fan([Cone([[0,1],[1,0]])])
            sage: F1 = Fan([Cone([[1]])])
            sage: FM32 = AbstractFanMorphism(Hom(F3.lattice(), F2.lattice())([[1,0],[0,1],[0,0]]), F3, F2)
            sage: FM21 = AbstractFanMorphism(Hom(F2.lattice(), F1.lattice())([[1],[0]]), F2, F1)
            sage: FM31 = AbstractFanMorphism(Hom(F3.lattice(), F1.lattice())([[1],[0], [0]]), F3, F1)
            sage: FM21.compose(FM32, check = True) == FM31
            True
            """
        assert self.domain_fan() == CM.codomain_fan()
        return AbstractFanMorphism(self.latticemap * CM.latticemap, CM.domain_fan(), self.codomain_fan(), check = check)
    def __eq__(self, other):
        if not self.domain_fan() == other.domain_fan():
            return False
        if not self.codomain_fan() == other.codomain_fan():
            return False
        for R in self.domain_fan().rays():
            if not self.latticemap(R) == other.latticemap(R):
                return False
        return True
    def domain(self):
        return self.domain_fan()
    def codomain(self):
        return self.codomain_fan()


class StackyFan(FiniteCat):
    r"""
    There are things to decide here. The cone list should probably be complete, but how complete do we want the list of facemaps to be? Shoudl it include all the identities on cones? Is it enough just to include maps between cones of consecutive (or equal) dimensions? 
    Lemma: Let C be a strictly convex rational polyhedral cone, and F a face of C. Then there exists a chain of faces F = F_0 \sub F_1 \sub \cdots \sub F_n = C such that each F_i is a face of F_{i + 1} and dim F_i + 1 = dim(F_{i + 1}). 
    Proof. Follows from the fact that maximal faces have dimension 1 less than that of C, and that every proper face is a face of a maximal face. \qed
    So I think perhaps we just want to include the maps which go between cones of consecutive or equal dimensions. 
    Or maybe the structure shoudl be a digraph? But then we still have to decide whether we want alll arrows or just a generating set. Is there a nice equivalence on digraphs? 
    """
    def __init__(self, fans, facemaps):
        FiniteCat.__init__(self, fans, facemaps)
    # def __repr__(self):
    #     return "Stacky fan built from " + str(len(self.objects())) + " fans and some face maps. "
    def is_face_of(self, C1, C2):
        r"""here C1, C2 are cones, and this function will check whether C1 is a face of C2. If all facemaps are given this is fast, but if only a generating set is given then there is something to check. """
        return NotImplementedError
    def list_cones(self):
        return NotImplementedError
    
    
def stackify_fan(fan, check = True):
    Did = End(fan.lattice()).one()
    return StackyFan([fan], [AbstractFanMorphism(Did, fan, fan)])
    # FCL = fan.cone_lattice()#this is terribly slow! Can we do somethign faster? Is it always enough to check inclusions of cones of consecutive dimensions? 
    # mylist = [a for a in FCL.list()]
    # del mylist[-1]
    # long_morphism_list = list(FCL.chains())
    # del long_morphism_list[0]
    # morphism_list = [a for a in long_morphism_list if not a[-1] == fan]
    # # print([[P[0], P[1], Hom(P[0].lattice(), P[1].lattice())] for P in morphism_list][0])
    # facemaps = [ConeMorphism(P[0], P[-1], Hom(P[0].lattice(), P[-1].lattice())(1), check = check) for P in morphism_list]
    # return StackyFan(mylist, facemaps)

class PL_function_on_fan(sage.geometry.fan.RationalPolyhedralFan):
    def __init__(self,cones,rays,lattice,function_dict, is_complete=None,virtual_rays=None, check = True):
        sage.geometry.fan.RationalPolyhedralFan.__init__(self,cones,rays,lattice,is_complete=None,virtual_rays=None)
        self.function_dict = function_dict
        r"""
        EXAMPLES:
            sage: from admcycles.logtaut import *
            sage: v = vector([0,1])
            sage: PL_function_on_fan([(0,)], [v], None, {})

        """
        if self.check:
            assert self.function_dict.keys == self.generating_cones(), "we only want to store the function on the maximal cones; else is just inefficient. Could make a routine to throw out others... "
            for C in self.generating_cones():
                assert C.contains(self.function_dict[C]), "the `linear function' on a given cone should be given as an element of the dual cone"
                for C2 in self.generating_cones():
                    C3 = C.intersection(C2)
                    f = self.function_dict[C]
                    f2 = self.function_dict[C2]
                    for r in C3.rays():
                        assert r * f == r * f2
    def __eq__(self, other):
        return NotImplementedError
    def __sum__(self, other):
        return NotImplementedError



class PL_function_on_stacky_fan(StackyFan):
    def __init__(self):
        return NotImplementedError



# degeneration_graph(1,2) 
# common_degenerations(G1, G2, rename = True)



# class EuclideanDomains(Category):
#      # operations on the category itself
#      def super_categories(self):
#          [Rings()]
#      def dummy(self): # TODO: find some good examples
#           pass
#      class ParentMethods: # holds the generic operations on parents
#           # TODO: find a good example of an operation
#           pass

#      class ElementMethods:# holds the generic operations on elements
#           def gcd(x,y):
#               # Euclid algorithms
#               pass

#      class MorphismMethods: # holds the generic operations on morphisms
#           # TODO: find a good example of an operation
#           pass

def positive_orthant(n):
    return Cone([[0 for j in range(0,i)] + [1] + [0 for j in range(i, n-1)] for i in range(n)])



class ModuliStableTropicalCurves(StackyFan):
    def __init__(self, g, n):
        self.g = g
        self.n = n
        self.DG = degeneration_graph(g, n)
        self.strata = [[b[0] for b in a] for a in self.DG[0]]
        self.fanlist = []
        for S in self.strata:
            self.fanlist.append(Fan(positive_orthant(S.num_edges())))
        StackyFan.__init__(self, {}, [])
        "I think this needs more thought. On the one hand StackyFan just wants the objects of the category fo be fans. On the other hand, for what we do here it is really important to remember the isomoprhism between the ambient lattive and the free group generated by edges. Shoudl think about the best way to set this up. Maybe a StackyFan together with a dictionary whose keys are stablegraphs and whose elements are the isomoprhisms between the lattice of the standard fan and the free group on the edges? But this is just the same data as an ordering of the edges, which is actualyl given to us by the graph! Hmmm..."