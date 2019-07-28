from admcycles import *
from admcycles.diffstrata import *
from sage.graphs.graph import Graph
import itertools

def SageGraph(gr):
    # converts stgraph gr in Sage graph
    legdic={i:vnum for vnum in range(len(gr.legs)) for i in gr.legs[vnum]}
    return Graph([(legdic[a], legdic[b]) for (a,b) in gr.edges],loops=True, multiedges=True)

def bics(g,orders):
    n=len(orders)
    bound=g+n
    result=[] # list of levelgraphs
    orderdict={i+1:orders[i] for i in range(n)}
  
    for e in range(1,bound+1):
        # look at which stgraphs in Mbar_g,n with e edges are bipartite
        for gr in new_list_strata(g,n,e):
            check=SageGraph(gr).is_bipartite(True)
            if check[0]:
                # check[1] contains dictionary {vertices: 0 or 1}
                vert1=[v for v in check[1] if check[1][v]==0]
                vert2=[v for v in check[1] if check[1][v]==1]
                result+=bics_on_bipgr(gr,vert1,vert2,orderdict)
                result+=bics_on_bipgr(gr,vert2,vert1,orderdict)
    return result
    
def bics_on_bipgr(gr,vertup,vertdown,orderdict):
    # takes stable graph and partition of range(len(gr.genera)) into vertup, vertdown
    # creates list of possible pole orders at edges
    result=[]
    
    numvert=len(gr.genera)
    halfedges=gr.halfedges()
    halfedgeinvers={e0:e1 for (e0,e1) in gr.edges}
    halfedgeinvers.update({e1:e0 for (e0,e1) in gr.edges})
    
    levels=[0 for i in range(numvert)]
    for i in vertdown:
        levels[i]=-1
    
    helist=[[l for l in ll if l in halfedges] for ll in gr.legs] #list of half-edges of each vertex
    degs=[] # list (with len numvert) of orders that need to be provided by pole orders of half-edges (not legs)
    for v in range(numvert):
        degs.append(2*gr.genera[v]-2-sum([orderdict[l] for l in gr.list_markings(v)]))
        if degs<0:
            return []
    
    weightparts=[]
    for v in vertup:
        vweightpart=[]
        for part in OrderedPartitions(degs[v]+len(helist[v]),len(helist[v])):
            # dictionary of weights from edges connected to vertex v
            vdic={helist[v][i]:part[i]-1 for i in range(len(helist[v]))}
            vdic.update({halfedgeinvers[helist[v][i]]:-part[i]-1 for i in range(len(helist[v]))})
            #print vdic
            vweightpart.append(vdic)
        weightparts+=[vweightpart]
        #print weightparts
    
    for parts in itertools.product(*weightparts):
        #print parts
        poleorders=admcycles.admcycles.dicunion(orderdict,*parts)
        CandGraph=LevelGraph(gr.genera,gr.legs,gr.edges,poleorders,levels,quiet=True)
        if CandGraph.is_legal(True) and CandGraph.checkadmissible(True):
            result.append(CandGraph)
    return result
    
def new_list_strata(g,n,r):
    return [lis[0] for lis in admcycles.admcycles.degeneration_graph(g,n,r)[0][r] ]
