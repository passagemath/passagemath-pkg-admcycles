from admcycles import StableGraph
from admcycles import admcycles
import collections
from collections import Counter
import itertools
import operator
from functools import lru_cache
from admcycles.admcycles import kppoly
from admcycles.admcycles import decstratum
from admcycles.admcycles import psicl
import admcycles.stable_graph as stable_graph
import admcycles.admcycles as admcycles
import time
import pickle
import sys
import copy

import numbers

from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod
from sage.misc.functional import order

from sage.categories.functor import Functor
from sage.categories.pushout import ConstructionFunctor
from sage.categories.algebras import Algebras
from sage.categories.rings import Rings

from sage.structure.unique_representation import UniqueRepresentation
from sage.structure.richcmp import op_EQ, op_NE
from sage.structure.parent import Parent
from sage.structure.element import ModuleElement, parent

from sage.rings.integer_ring import ZZ
from sage.rings.integer import Integer
from sage.rings.rational_field import QQ
from sage.combinat.all import Partitions
from sage.combinat.integer_vector import IntegerVectors
from sage.combinat.subset import Subsets

from sage.groups.perm_gps.permgroup_named import SymmetricGroup
from sage.groups.perm_gps.permgroup import PermutationGroup
from sage.categories.vector_spaces import VectorSpaces

from sage.arith.all import factorial, bernoulli, multinomial
from sage.functions.other import floor

from sage.modules.free_module_element import vector

from admcycles.tautological_ring import TautologicalClass
from admcycles.tautological_ring import TautologicalRing

from admcycles.admcycles import FZreconstruct


from admcycles.hurwitz.hurwitz_numbers import connected_hurwitz, monodromy_representations

class AdmissibleCoverGraph(object):
    r"""
    AdmissibleCoverGraph

    An admissible cover graph is a map between two connected stable graphs, described by a list
    that gives us the map on the level of vertices a list that gives us the map on the
    level of halfedges, for each label in the target graph its preimages with a list 
    of ramifications and a degree of the map
    """
    def __init__(self, source, target, vertexMap, halfedgeMap, ramification, degree, globalDegree, check=True):
        """
        INPUT:
        - source: source graph
        - target: target graph
        - vertexMap: dictionary with vertices of target, s.t. vertexMap(i) gives image of vertex i in source
        - halfedgeMap: dictionary with indices in halfedges of target, s.t. halfedgeMap(i) gives image of halfedge i in source
        - ramification: dictionary, that  of ramification profiles for every label of source
        - degree: the degree of the restirction of the map to each vertex
        
        EXAMPLES::
        
            sage: from admcycles.hurwitz.admcover import *
            sage: Delta=StableGraph([0,2,1],[[1,2,3,6,8],[4,7],[5,9]],[(6,7),(8,9)])
            sage: Gamma=StableGraph([1,1],[[1,2,4],[3,5]],[(4,5)])
            sage: verMap={0:0,1:1,2:1}
            sage: legMap={1:1,2:2,3:2,4:3,5:3,6:4,7:5,8:4,9:5}
            sage: ram={1:3,2:2,3:1,4:2,5:1,4:2,5:1,6:2,7:2,8:1,9:1}
            sage: deg={0:3,1:2,2:1}
            sage: cov=AdmissibleCoverGraph(Delta, Gamma, verMap, legMap, ram, deg, 3)
        """
        if check:
            if not isinstance(source, StableGraph) or\
               not isinstance(target, StableGraph):
                raise TypeError('source, target must be stable graphs')

            if not isinstance(vertexMap, dict) or \
               not isinstance(halfedgeMap, dict) or \
               not isinstance(degree, dict) or \
               not isinstance(ramification, dict):
                raise TypeError('vertexMap, halfedgeMap, ramification and degree must be dictionaries')
            
            if not set(vertexMap.keys()) == set(range(0, len(source._genera))) or\
               not set(degree.keys()) == set(range(0, len(source._genera))) or\
               not set(halfedgeMap.keys()) == set(elementUnion(source._legs)) or\
               not set(ramification.keys()) == set(elementUnion(source._legs)):
                   print(set(degree.keys()))
                   print(set(range(0, len(source._genera))))
                   raise ValueError('dictionaries do not have correct keys')


            #Check if vertexMap is welldefined
            for i in list(range(0, len(source._genera))):
                if not vertexMap[i] in list(range(0, len(target._genera))):
                    raise ValueError('images of vertices have to be in vertices of target curve')

            #Check if halfedgeMap is welldefined
            for i in elementUnion(source.legs()):
                if not halfedgeMap[i] in elementUnion(target.legs()):
                    raise ValueError('images of legs have to be legs of target curve')

            for i in source.list_markings():
                if not halfedgeMap[i] in target.list_markings():
                    raise ValueError('images of markings have to be markings')


            #Check if images of halfedges attached to a vertex i, are attached to f(i)
            for v in list(range(0, len(source._genera))):
                for l in source._legs[v]:
                    if not halfedgeMap[l] in target._legs[vertexMap[v]]:
                        raise ValueError('image of halfedges have to be attached to image of vertex')  

            #Check if map os well definded on edges: 
            for (i,j) in source._edges:
                if not ((halfedgeMap[i],halfedgeMap[j]) in target._edges) or ((halfedgeMap[j],halfedgeMap[i]) in target._edges):
                    raise ValueError('Map is not well defined on edges')
          
            #Check if globalDegree is integer
            if not isinstance(globalDegree, (int, Integer)):
                raise TypeError('globalDegree has to be integer')

            #Check if all local degrees are integers:
            for i in list(range(0, len(source._genera))):
                if not isinstance(degree[i], (int, Integer)):
                    raise TypeError('Every local degree has to be an integer')

            #Check if local degrees sum up to global degree
            for v in list(range(0, len(target._genera))):
                
                
                if sum([degree[j] for j in list(range(0, len(source._genera))) if vertexMap[j]==v]) != globalDegree:

                    print("preimages")
                    print(sum([degree[j] for j in list(range(0, len(source._genera))) if vertexMap[j]==v]))
                    print(v)
                    raise ValueError('Degrees over preimages of vertex have to sum up to global degree')

            #Check if ramifications sum up to local degree of each component
            for v in list(range(0, len(source._genera))):
                for m in target.list_markings(vertexMap[v]):
                    if sum([ramification[j] for j in source.list_markings(v) if halfedgeMap[j]==m]) != degree[v]:
                        
                        print(v)
                        print(m)
                        print(degree[v])
                        print(sum([ramification[j] for j in source.list_markings(v) if halfedgeMap[j]==m]))
                        raise ValueError('Ramifications over marking have to sum up to local degree')

        self._source=source.copy(mutable=False)
        self._target=target.copy(mutable=False)
        self._vertexMap=vertexMap
        self._halfedgeMap=halfedgeMap
        self._ramification=ramification
        self._degree=degree
        self._globalDegree=globalDegree
    def __eq__(self, other):
        return self._source == other._source and \
               self._target == other._target and \
               self._vertexMap == other._vertexMap and \
               self._halfedgeMap == other._halfedgeMap and \
               self._ramification == other._ramification and\
               self._degree == other._degree and\
               self._globalDegree == other._globalDegree

    def __hash__(self):
        self._hash=hash((self._source, self._target, tuple(sorted(self._vertexMap.items())), tuple(sorted(self._halfedgeMap.items())), tuple(sorted(self._ramification.items())), tuple(sorted(self._degree.items())), self._globalDegree))
        return self._hash
    
    def __repr__(self):
        return 'source curve is: '+ repr(self._source)\
        +'\ntarget curve is: '+ repr(self._target)\
        +'\nmap on vertices is: ' + repr(self._vertexMap)\
        +'\nmap on legs is: ' + repr(self._halfedgeMap)\
        +'\nramification on markings is: '+repr(self._ramification)\
        +'\ndegree on each vertex is: ' +repr(self._degree)\
        +'\nglobal degree is: ' +repr(self._globalDegree)+'\n'



 
    #decomposes cover to the normalisation such that we get a list of smooth covers
    def decompose(self):
        components=[]
        for v in list(range(0, len(self._source._genera))):
            
            topgraph=StableGraph([self._source._genera[v]], [self._source._legs[v]],[])
            downgraph=StableGraph([self._target._genera[self._vertexMap[v]]], [self._target._legs[self._vertexMap[v]]],[])
            restrictedVertexMap={0:0}
            restrictedHalfedgeMap={}
            for i in elementUnion(topgraph._legs):
                restrictedHalfedgeMap[i]=self._halfedgeMap[i]
            
            restrictedRamification={}
            for i in elementUnion(topgraph._legs):
                restrictedRamification[i]=self._ramification[i]
            

            restrictedDegree={0:self._degree[v]}
        
            newDegree=restrictedDegree[0]

            #print(v)
            #print(topgraph)
            #print(downgraph)
            #print(restrictedVertexMap)
            #print(restrictedHalfedgeMap)
            #print(restrictedRamification)
            #print(restrictedDegree)
    

            components.append(AdmissibleCoverGraph(topgraph,downgraph,restrictedVertexMap,restrictedHalfedgeMap,restrictedRamification,restrictedDegree,newDegree))
        return components
    #Checks for smooth cover whether it exists by comparing genus of top degree with result from Riemann-Hurwitz formula and checking whether the Hurwitz number is 0
    
    def smoothExists(self, check = True):
        if check:
            if len(self._target._genera) != 1:
                raise ValueError('input has to be smooth connected cover')
            if len(self._target._edges) != 0:
                raise ValueError('input has to be smooth connected cover')
        #Gives us the top degree of the cover
        topdegreeCover=self._source._genera[0]
        #Gives us top degree needed from Riemann Hurwitz formula
        topdegreeRiemann=RiemannHurwitz(self._target._genera[0],self.listRamifications(), self._globalDegree)
        if(topdegreeRiemann != topdegreeCover):
            print("wrong genus")
            print(topdegreeRiemann)
            return False
        #Computes Hurwitz number using Zekuns code
        #print('Zekun called with input:')
        #print(self._source._genera[0])
        #print(self._globalDegree)
        #print(self.listRamificationswo1())
        #print('start hurwitz comp')
        #print(self._source._genera[0])
        #print(self._globalDegree)
        #print(self.listRamificationswo1())
        hurNumb=connected_hurwitz(self._target._genera[0],self._globalDegree,self.listRamificationswo1())[0]
        #print('done comp hurwitz')
        #print("Hurwitz number is")
        #print(hurNumb)
        if hurNumb == 0:
            print('hurNumb is 0')
            return False
        return True
    #Checks if whole stratum exists by decomposing it to smooth components and checking existence on every component


    def stratumExists(self):
        smoothComponents=self.decompose()
        compExist=[i.smoothExists() for i in smoothComponents]
        print(compExist)
        if not all(compExist):
            return False
        return True

    #Computes list of ramifications over points in base curve, that can be user for computations of Hurwitz nuber or Riemann-Hurwitz formula. Makes sense only in smooth case
    def listRamifications(self, check = True):
        if check:
            if len(self._target._genera) != 1:
                raise ValueError('input has to be smooth connected cover')
            if len(self._target._edges) != 0:
                raise ValueError('input has to be smooth connected cover')

        ram=[]
        for i in self._target.list_markings():
            local_ram= [self._ramification[j] for j in self._source.list_markings() if self._halfedgeMap[j]== i]
            ram.append(local_ram)
        return ram

    def listRamificationswo1(self, check = True):
        if check:
            if len(self._target._genera) != 1:
                raise ValueError('input has to be smooth connected cover')
            if len(self._target._edges) != 0:
                raise ValueError('input has to be smooth connected cover')

        ram=[]
        for i in self._target.list_markings():
            local_ram= [self._ramification[j] for j in self._source.list_markings() if self._halfedgeMap[j]== i and self._ramification[j] != 1]
            ram.append(local_ram)
        return ram

    def glueEdge(self, e1, e2, check = True):
        if check:
            if not e1 in self._ramification.keys() or\
               not e2 in self._ramification.keys() or\
               not self._ramification[e1]==self._ramification[e2] or\
               not e1 in self._source.list_markings() or\
               not e2 in self._source.list_markings():
                   raise ValueError('(e1,e2) must be a possible edge')

        newTop=StableGraph(self._source._genera, self._source._legs, self._source._edges + [(e1,e2)])

        return AdmissibleCoverGraph(newTop, self._target, self._vertexMap, self._halfedgeMap, self._ramification, self._degree, self._globalDegree)

    def preImMarking(self,mark, check=True):
        if check:
            if not mark in elementUnion(self._target._legs):
                raise ValueError('mark has to be a marking of target curve')
        return [i for i in elementUnion(self._source._legs) if self._halfedgeMap[i]==mark]

    #checks if source curve is connected
    def isConnected(self):
        topGraph=self._source._graph()[0]
        return topGraph.is_connected()
    #returns the restriction/corestriction of cover over the base node v
    def coverOverVertex(self, v):
        #indices of verticesmapping to v
        return decompose(self)[v]

    #returns a version of the cover, where the markings of source and target curve are given by 1,...,n resp. 1,...,m
    def normalise(self):
        newTargetLegs=[[] for i in range(0, len(self._target._genera))]
        newSourceLegs=[[] for i in range(0, len(self._source._genera))]
        newTargetEdges=[]
        newSourceEdges=[]
        newHalfedgeMap={}
        newRamification={}
        curTargetIndex=1
        curSourceIndex=1
        for tarMark in sorted(self._target.list_markings()):
            newTargetLegs[self._target.vertex(tarMark)].append(curTargetIndex)
            for sourMark in sorted(self.preImMarking(tarMark)):
                newSourceLegs[self._source.vertex(sourMark)].append(curSourceIndex)
                newHalfedgeMap[curSourceIndex]=curTargetIndex
                newRamification[curSourceIndex]=self._ramification[sourMark]
                curSourceIndex += 1
            curTargetIndex += 1

        for tarEdge in sorted(self._target._edges):
            newTargetLegs[self._target.vertex(tarEdge[0])].append(curTargetIndex)
            newTargetLegs[self._target.vertex(tarEdge[1])].append(curTargetIndex+1)
            newTargetEdges.append((curTargetIndex,curTargetIndex+1))
            for sourEdgeZero in sorted(self.preImMarking(tarEdge[0])):
                newSourceLegs[self._source.vertex(sourEdgeZero)].append(curSourceIndex)
                newHalfedgeMap[curSourceIndex]=curTargetIndex
                newRamification[curSourceIndex]=self._ramification[sourEdgeZero]
                sourEdgeOne=[i for i in self._source.leglist() if (sourEdgeZero, i) in self._source._edges][0]
                newSourceLegs[self._source.vertex(sourEdgeOne)].append(curSourceIndex+1)
                newHalfedgeMap[curSourceIndex+1]=curTargetIndex+1
                newRamification[curSourceIndex+1]=self._ramification[sourEdgeOne]
                newSourceEdges.append((curSourceIndex, curSourceIndex+1))
                curSourceIndex+=2
            curTargetIndex+=2

        newSourceGraph=StableGraph(self._source._genera, newSourceLegs, newSourceEdges)
    #    print(newSourceGraph)
    #    print(newTargetLegs)
    #    print(newTargetEdges)
        newTargetGraph=StableGraph(self._target._genera, newTargetLegs, newTargetEdges)


        return AdmissibleCoverGraph(newSourceGraph, newTargetGraph, self._vertexMap, newHalfedgeMap, newRamification, self._degree, self._globalDegree)

    #keeps the target graph (so should be used only when target graph has a feasible form) and relabels the markings with 1 to n by keeping the order
    def mildNormalise(self):
        newSourceLegs=[[] for i in range(0, len(self._source._genera))]
        newSourceEdges=[]
        newHalfedgeMap={}
        newRamification={}
        curSourceIndex=1
        for sourMark in sorted(self._source.list_markings()):
            newSourceLegs[self._source.vertex(sourMark)].append(curSourceIndex)
            newHalfedgeMap[curSourceIndex]=self._halfedgeMap[sourMark]
            newRamification[curSourceIndex]=self._ramification[sourMark]
            curSourceIndex += 1

        for (i,j) in self._source._edges:
            newSourceLegs[self._source.vertex(i)].append(curSourceIndex)
            newSourceLegs[self._source.vertex(j)].append(curSourceIndex+1)
            newSourceEdges.append((curSourceIndex, curSourceIndex+1))
            newHalfedgeMap[curSourceIndex]=self._halfedgeMap[i]
            newHalfedgeMap[curSourceIndex+1]=self._halfedgeMap[j]
            newRamification[curSourceIndex]=self._ramification[i]
            newRamification[curSourceIndex+1]=self._ramification[j]
            curSourceIndex += 2


        newSourceGraph=StableGraph(self._source._genera, newSourceLegs, newSourceEdges)
        #print(self)
        #print(newSourceGraph)
        
    #    print(newTargetEdges)


        return AdmissibleCoverGraph(newSourceGraph, self._target, self._vertexMap, newHalfedgeMap, newRamification, self._degree, self._globalDegree)


    #takes an normalised cover with n markings in source curve and an element of Sn. Returns the cover after the action of Sn on the markings.
    def relabelSourceLeg(self, g, check = True):
        #print('number of markings:')
        #print(self._source.list_markings())
        startTime=time.time()
        #if check:
        #    if not isinstance(g, sage.groups.perm_gps.permgroup_element.SymmetricGroupElement):
        #        raise ValueError('g has to be an element from SymmetricGroup')

        newSourceLegs=newSourceLegs=[[] for i in range(0, len(self._source._genera))]
        newHalfedgeMap={}
        newRamification={}

        for i in self._source.list_markings():
            newSourceLegs[self._source.vertex(i)].append(g(i))
            newHalfedgeMap[g(i)]=self._halfedgeMap[i]
            newRamification[g(i)]=self._ramification[i]

        for (i,j) in self._source._edges:
            newSourceLegs[self._source.vertex(i)].append(i)
            newSourceLegs[self._source.vertex(j)].append(j)
            newHalfedgeMap[i]=self._halfedgeMap[i]
            newHalfedgeMap[j]=self._halfedgeMap[j]
            newRamification[i]=self._ramification[i]
            newRamification[j]=self._ramification[j]

        newSource=StableGraph(self._source._genera, newSourceLegs, self._source._edges)
        #print("Time for this relabeSourceLeg: ", time.time()-startTime)

        return AdmissibleCoverGraph(newSource, self._target, self._vertexMap, newHalfedgeMap, newRamification, self._degree, self._globalDegree, check=False)

    #relabels the legs of the source curve by the dictionary dict, keys: legs of self.
    def relabelSourceLegDict(self, inDict, check = True):
        #print('number of markings:')
        #print(self._source.list_markings())
        startTime=time.time()
        if check:
            if not isinstance(inDict, dict):
                raise TypeError('inDict must be dict')
            if not set(inDict.keys()) == set(elementUnion(self._source._legs)):
                raise ValueError('keys of inDict must be legs of source')
            for key in inDict.keys():
                if not isinstance(inDict[key],(int, Integer)) or not inDict[key] > 0:
                    raise ValueError('values of inDict must be positive integers')



        newSourceLegs=newSourceLegs=[[] for i in range(0, len(self._source._genera))]
        newHalfedgeMap={}
        newRamification={}
        newSourceEdges=[]

        for i in self._source.list_markings():
            newSourceLegs[self._source.vertex(i)].append(inDict[i])
            newHalfedgeMap[inDict[i]]=self._halfedgeMap[i]
            newRamification[inDict[i]]=self._ramification[i]

        for (i,j) in self._source._edges:
            newSourceLegs[self._source.vertex(i)].append(inDict[i])
            newSourceLegs[self._source.vertex(j)].append(inDict[j])
            newSourceEdges.append((inDict[i],inDict[j]))
            newHalfedgeMap[inDict[i]]=self._halfedgeMap[i]
            newHalfedgeMap[inDict[j]]=self._halfedgeMap[j]
            newRamification[inDict[i]]=self._ramification[i]
            newRamification[inDict[j]]=self._ramification[j]

        #print(newSourceLegs)
        #print(newSourceEdges)
        #print(inDict)

        newSource=StableGraph(self._source._genera, newSourceLegs, newSourceEdges)
        

        return AdmissibleCoverGraph(newSource, self._target, self._vertexMap, newHalfedgeMap, newRamification, self._degree, self._globalDegree, check=True)

    #takes a normalised cover and computes all permutations up to isomorphism
    def allSourceRelabelings(self, check = True):
        #print('start relabeling')
        if check: 
            if not set(range(1, len(self._source.list_markings())+1)) == set(self._source.list_markings()):
                raise ValueError('cover has to be normal')

        permutedCovers=[]
        for g in SymmetricGroup(len(self._source.list_markings())):
            curCov = self.relabelSourceLeg(g, check=False)
            permutedCovers.append(curCov)
        #print('done relabeling')

        return permutedCovers

    def isWellOrdered(self):
        if not set(self._target.list_markings()) == set(range(1, len(self._target.list_markings())+1)):
            return False
        count=1
        for i in range(1, len(self._target.list_markings())+1):
            curPreIm=self.preImMarking(i)
            curPreIm.sort()
            #print(curPreIm)
            if set(curPreIm) != set(range(count, count+len(curPreIm))):
                return False
                #print('wrong markings in source')
            for j in range(count, count+len(curPreIm)-1):
                if self._ramification[j] < self._ramification[j+1]:
                    #print('wrong order for ramification')
                    return False
            count = count + len(curPreIm)

        return True
    #graph has to be normalised, gives a well-ordered graph
    def orderWell(self):

        newSourceLegs=[[] for i in range(0, len(self._source._genera))]
        newHalfedgeMap={}
        newRamification={}
        curSourceIndex=1
        orderedMarkings=list(self._target.list_markings())
        list.sort(orderedMarkings)
        for i in orderedMarkings:
            
            #print(self)
            #print(i)
            preImI=self.preImMarking(i)
            while len(preImI) > 0:
                curEl=preImI[0]
                for e in preImI:
                    if self._ramification[e]>self._ramification[curEl]:
                        curEl=e
                newSourceLegs[self._source.vertex(curEl)].append(curSourceIndex)
                newHalfedgeMap[curSourceIndex] = self._halfedgeMap[curEl]
                newRamification[curSourceIndex] = self._ramification[curEl]
                preImI.remove(curEl)
                curSourceIndex += 1

        for (i,j) in self._source._edges:
            newSourceLegs[self._source.vertex(i)].append(i)
            newSourceLegs[self._source.vertex(j)].append(j)
            newHalfedgeMap[i]=self._halfedgeMap[i]
            newHalfedgeMap[j]=self._halfedgeMap[j]
            newRamification[i]=self._ramification[i]
            newRamification[j]=self._ramification[j]
        #print(self)
        #print(newSourceLegs)
        newSource=StableGraph(self._source._genera, newSourceLegs, self._source._edges)

        return AdmissibleCoverGraph(newSource, self._target, self._vertexMap, newHalfedgeMap, newRamification, self._degree, self._globalDegree)

    def canonical_label(self):
        normedGraph=self.mildNormalise()
        if normedGraph.isWellOrdered():
            return normedGraph
        else:
            return normedGraph.orderWell()


    def copy(self):
        r"""
        Return a copy of this cover.

        When it is asked for an immutable copy of an immutable graph the
        current graph is returned without copy.


        """
        copySource=self._source.copy()
        copyTarget=self._target.copy()
        copyVertexMap=self._vertexMap.copy()
        copyHalfedgeMap=self._halfedgeMap.copy()
        copyRamification=self._ramification.copy()
        copyDegree=self._degree.copy()
        copyGlobalDegree=self._globalDegree
        return AdmissibleCoverGraph(copySource, copyTarget, copyVertexMap, copyHalfedgeMap, copyRamification, copyDegree, copyGlobalDegree, check=False)

    #returns the product of all alternative Hurwitz numbers of occuring components
    def prod_of_althurwitz(self):
        smoothComp=self.decompose()
        #print(smoothComp)
        localNumbers=[altConnectedHurwitz(cov._target._genera[0], cov._globalDegree, cov.listRamifications()) for cov in smoothComp]
        #print(localNumbers)
        #input('this were the hurwitz numbers')
        return prod(localNumbers)

    #returns the product of all ramifications occuring at edges
    def prod_of_ram(self):
        cur =1
        for (i,j) in self._source._edges:
            cur= cur*self._ramification[i]
        return cur

    #computes the correction factor for pullback by computing the inverse of product of all automorphisms over edges
    def pullback_correction(self):
        edgeRam=list(self.ram_over_edges().values())
        autoCard=[cardOfRamAut(r) for r in edgeRam]
        #print(prod(autoCard))
        return ZZ(1)/prod(autoCard)

    #does not work and should not be used
    def pullback_correction2(self):
        edgeRam=list(self.ram_over_edges().values())
        notConsidered=self._source._edges.copy() #not considered edges
        for (i,j) in notConsidered:
            for (x,y) in notConsidered:
                if set([self._source.vertex(x), self._source.vertex(y)]) == set([self._source.vertex(i), self._source.vertex(j)]) and set([self._halfedgeMap(x), self._halfedgeMap(y)]) == set([self._halfedgeMap(i), self._halfedgeMap(j)]):  #iterates over all edges between adjacents of (i,j) mapping to same edge
                    print(0)
        print(prod(autoCard))
        return ZZ(1)/prod(autoCard)


    #returns a dict which contains the ramification profile over the edges
    def ram_over_edges(self):
        outDict={e:[] for e in self._target._edges}
        for (i,j) in self._source._edges:
            if (self._halfedgeMap[i], self._halfedgeMap[j]) in self._target._edges:
                outDict[(self._halfedgeMap[i], self._halfedgeMap[j])].append(self._ramification[i])
            else:
                outDict[(self._halfedgeMap[j], self._halfedgeMap[i])].append(self._ramification[i])
        return outDict

    #returns a list of those automorphisms with the identity on the target
    def relativeAutomorphisms(self):
        allAutos=listCoverIso(self, self)
        idVertex={i:i for i in range(len(self._target._genera))}
        idLegs={i:i for i in self._target.leglist()}
        relAut=[]
        for aut in allAutos:
            if aut._targetiso._vertexMap == idVertex and aut._targetiso._legMap == idLegs:
                relAut.append(aut)
        return relAut
    #sums up all Hurwitz numbers of the components over the v-th node in target:
    def hurwitzSumOverVertex(self, v):
        hurNumbs=[]
        for w in range(0,len(self._source._genera)):
            if self._vertexMap[w] == v:
                g=self._target._genera[v]
                d=self._degree[w]
                ramDic={}
                for i in self._source._legs[w]:
                    im=self._halfedgeMap[i] #image of i in target
                    if im in ramDic.keys():
                        ramDic[im].append(self._ramification[i])
                    else:
                        ramDic[im] = [self._ramification[i]]
                ramList=[sorted(ram, reverse=True) for ram in ramDic.values()]
                hurNumbs.append(altConnectedHurwitz(g,d,ramList))
        #print(hurNumbs)
        #input('this are the hurNumb')
        return sum(hurNumbs)

    #gives the product of the Hurwitz numbers of each component and divides by the automorphisms. 
    def hurwitzProdOverVertexDivideAuto(self, v):
        hurNumbs=[]
        for w in range(0,len(self._source._genera)):
            if self._vertexMap[w] == v:
                g=self._target._genera[v]
                d=self._degree[w]
                ramDic={}
                for i in self._source._legs[w]:
                    im=self._halfedgeMap[i] #image of i in target
                    if im in ramDic.keys():
                        ramDic[im].append(self._ramification[i])
                    else:
                        ramDic[im] = [self._ramification[i]]
                ramList=[sorted(ram, reverse=True) for ram in ramDic.values()]
                hurNumbs.append(altConnectedHurwitz(g,d,ramList))
        #print(hurNumbs)
        #input('this are the hurNumb')
        return sum(hurNumbs)


    def prodOfHurwitzSums(self):
        hurNumbs=[]
        for v in range(0, len(self._target._genera)):
            #print(v)
            hurNumbs.append(self.hurwitzSumOverVertex(v))
        return prod(hurNumbs)

    #returns the smooth cover with only w-th node in source
    def compOfW(self, w):
        newSource=StableGraph([self._source._genera[w]], [self._source._legs[w]], [])
        newTarget=StableGraph([self._target._genera[self._vertexMap[w]]], [self._target._legs[self._vertexMap[w]]],[])
        newVerMap={0:0}
        #print(newSource.legs())
        newHalMap={i: self._halfedgeMap[i] for i in newSource.leglist()}
        newRam={i: self._ramification[i] for i in newSource.leglist()}
        newDegree={0:self._degree[w]}
        newGlobalDegree=self._degree[w]
        newCov=AdmissibleCoverGraph(newSource, newTarget, newVerMap, newHalMap, newRam, newDegree, newGlobalDegree)
        return newCov.canonical_label()


    #returns a list of the covers of the nods over vertex v of target
    def covsOverV(self, v):
        outList=[]
        for w in range(len(self._source._genera)):
            if self._vertexMap[w] == v:
                outList.append(self.compOfW(w))
        return outList

    #returns the correction factor depending on how many components over a vertex are isomorphic
    def correctionTermfromAutos(self):
        corTerm=1
        for v in range(len(self._target._genera)):
            covsOverV=self.covsOverV(v)
            isoDic={}
            for cov in covsOverV:
                for setCov in isoDic.keys():
                    if isCoverIsomorphic(cov, setCov):
                        isoDic[setCov].append(cov)
                        break
                else:
                    isoDic[cov]=[cov]
            corTerm*=prod([factorial(len(isoClass)) for isoClass in isoDic.values()])
        return corTerm

    #keeps the markings of a fibre in component and orders them, such that lowest number has highes ramification
    def componentMildNormalise(self):
        newRam={}
        for v in range(len(self._source._genera)):
            for m in self._target.list_markings(self._vertexMap[v]): #iterates over markings that marking of v map to
                preImMarkings = [n for n in self._source.list_markings(v) if self._halfedgeMap[n] == m]
                ramOverM=[self._ramification[i] for i in preImMarkings]
                preImMarkings.sort()
                ramOverM.sort(reverse=True)
                for j in range(len(preImMarkings)):
                    newRam[preImMarkings[j]] = ramOverM[j]

        for j in self._source.halfedges():
            newRam[j] = self._ramification[j]

        return AdmissibleCoverGraph(self._source, self._target, self._vertexMap, self._halfedgeMap, newRam, self._degree, self._globalDegree)
    
    #returns a list of elements of Sd, which permute the markings only in each fibre
    def fibreAutos(self):
        genStr=[] 
        for m in self._source.list_markings():
            orbitOfM=[n for n in self._source.list_markings() if self._halfedgeMap[n] == self._halfedgeMap[m] and self._ramification[m] == self._ramification[n]] #where m can be mapped to
            for i in range(len(orbitOfM)-1):
                genStr.append(str( (orbitOfM[i], orbitOfM[i+1]) ))
        return PermutationGroup(genStr)


    #def prod_altalthurwitz(self):
    
    #returns a list of all covers that can be reached by permuting the labeling in the fibre
    def fibre_relabeling(self):
        relabelings=self.fibreAutos()
        permutedCovers=[]
        for g in relabelings.list():
            permutedCovers.append(self.relabelSourceLeg(g).componentMildNormalise())
        return removeIsomorphicObjects(permutedCovers)

    #returns the list of isomorphisms of target, which respect
    def targetIsosRespectingRam(self):
        allIso=stable_graph.GraphIsom(self._target, self._target)
        feasibleIsos=[]
        edgeRam=self.ram_over_edges()
        vertexId={i:i for i in range(len(self._target._genera))}
        for iso in allIso:
            if iso[0] == vertexId:
                okOnEdge=[]
                for (i,j) in self._target._edges:
                    if (iso[1][i], iso[1][j]) in self._target._edges and (iso[1][i], iso[1][j]) != (j,i):
                        okOnEdge.append(sorted(edgeRam[(i,j)]) == sorted(edgeRam[(iso[1][i], iso[1][j])]))
                    else:
                        okOnEdge.append(sorted(edgeRam[(i,j)]) == sorted(edgeRam[(iso[1][j], iso[1][i])]) and (iso[1][j], iso[1][i]) != (i,j))

                if all(okOnEdge):
                    feasibleIsos.append(iso)
        #print(feasibleIsos)
        return feasibleIsos



#Element of the tautological ring
class TautologicalAdmClass(ModuleElement):
    r"""
    An element of the tautological vector space.

    It is represented by a list 'terms' of objects of type decoratedTargetCoverStratumClass.
    It should not be constructed directly, but by its parent or other functions.

    EXAMPLES::

        TODO

    """
    def __init__(self, parent, terms):
        r"""
        INPUT:

        parent : a class:`TautologicalAdmRing`
        terms : a list of decorated stratum classes
        """
        #print('constr called with:')
        #print(parent)
        #print(terms)
        ModuleElement.__init__(self, parent)
        if isinstance(terms, (tuple, list)):
            for t in terms:
                if not isinstance(t, decoratedTargetCoverStratumClass):
                    raise ValueError
                t.dimension_filter()
            self._terms = {}
            for t in terms:
                #if t.gamma.is_mutable():
#                    raise ValueError('mutable stable graph in a decstratum when building TautologicalClass')
#                if t.gamma.vanishes(parent._moduli):
#                    continue
                if t._cov in self._terms:
                    self._terms[t._cov]._stratumclass.poly += t._stratumclass.poly
#                   if not self._terms[t.gamma]:
#                       del self._terms[t.gamma]
                else:
                    self._terms[t._cov] = t
                    #print('new term added')
        elif isinstance(terms, dict):
            self._terms = {t: terms[t] for t in terms}
            #print('we have dict as input, it is:')
            #print(self._terms)
        else:
            #print(type(terms))
            raise TypeError

    def _an_element_(self):
        return self.one()

    def _repr_(self):
        if not self._terms:
            return '0'
        return '\n\n'.join(repr(self._terms[g]) for g in self._terms)

    def is_empty(self):
        return not self._terms

    def copy(self):
        P = self.parent()
        return P.element_class(P, {g: t.copy() for g, t in self._terms.items()})

    def __neg__(self):
        if self.is_empty():
            return self.copy()
        P = self.parent()
        return P.element_class(P, {g: -term for g, term in self._terms.items()})    

    def _add_(self, other):
        r"""
        TESTS::
            sage: from admcycles.hurwitz.admcover import*
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False) 
            sage: R.psi(5,type='source')+R.kappa(3, type='source')                                                       
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: psi_3 + 3*(kappa_3)_0
            
        """

        if self.is_empty():
            return other.copy()

        if other.is_empty():
            return self.copy()

        P = self.parent()
        new_terms = {g: t.copy() for g, t in self._terms.items()}
        #print(new_terms.keys())
        for g, term in other._terms.items():
            #print(g)
            #print(g in new_terms.keys())
            if g in new_terms.keys():
                #print(other._terms)
                #print(term)
                #print('wanna add polys')
                #print(new_terms[g])
                #print(new_terms[g]._stratumclass.poly)
                #print(term._stratumclass.poly)
                #print(new_terms[g]._stratumclass.poly+term._stratumclass.poly)
                #new_terms[g]._stratumclass.poly=new_terms[g]._stratumclass.poly+term._stratumclass.poly
                new_terms[g]._stratumclass.poly+=term._stratumclass.poly
                #print(new_terms[g])
                if not new_terms[g]:
                    #print('deleted')
                    del new_terms[g]
            else:
                #print('add new')
                new_terms[g]=term
        #print(new_terms)
        return P.element_class(P,new_terms)

    def _lmul_(self,other):
        r"""
        Scalar multiplication by ``other``.

        TESTS::
            sage: from admcycles.hurwitz.admcover import*
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False) 
            sage: -3/5 * R.psi(3,type='source')
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: -3/5*psi_2
            
        """
        P=self.parent()
        assert parent(other) is self.base_ring()
        if other.is_zero():
            return P.zero()
        elif other.is_one():
            return self.copy()
        new_terms = {g: other * term for g, term in self._terms.items()}
        return P.element_class(P, new_terms)



    def delta_pushforward(self):
        r"""

        Pushforward of the tautological class by the map forgetting everything but the target curve

        EXAMPLES::
        
            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalRing(0,5)
            sage: gamma=StableGraph([0,0],[[1,2,3,6],[4,5,7]],[(6,7)])
            sage: b=R(gamma,psi={1:1})
            sage: S=TautologicalAdmRing(1,0,5,2,{1:[2],2:[2],3:[2],4:[2],5:[1,1]})
            sage: c=S.delta_pullback(b)
            sage: d=c.delta_pushforward()
            sage: d
            Graph :      [0, 0] [[1, 2, 3, 6], [4, 5, 7]] [(6, 7)]
            Polynomial : psi_1
        """
        P=self.parent()
        CD=P.targetRing() #codomain of map
        pushed_terms={}
        for cov,term in self._terms.items():

            if cov._target.copy(mutable=False) in pushed_terms:
                #print(pushed_terms[cov._target.copy(mutable=False)].poly)
                #print(cov.prod_of_althurwitz()*term._stratumclass.poly)
                #input('this will be added')
                pushed_terms[cov._target.copy(mutable=False)].poly+=cov.prod_of_althurwitz()*term._stratumclass.poly
                #print('poly added')
            else:
                pushed_terms[cov._target.copy(mutable=False)]=cov.prod_of_althurwitz()*term._stratumclass 
            #print(pushed_terms)
            #input('press to go on')
        #pushed_terms={cov._target: cov.prod_of_hurwitz()*term._stratumclass for cov,term in self._terms.items()}
        return CD.element_class(CD, pushed_terms)

    def evaluate(self):
        r"""
        Computes integral against the fundamental class of the admissible
        cover space, i.e. the degree as a zero cycle.

        EXAMPLES::
        
            sage: from admcycles.hurwitz.admcover import TautologicalAdmRing
            sage: from admcycles import TautologicalRing
            sage: R = TautologicalRing(2,1)
            sage: for D in R.generators(1):
            ....:     S=TautologicalAdmRing(2,1,1,3,{1:[3]})
            ....:     intnum = S.phi_pullback(D).evaluate()
            ....:     print(D)
            ....:     print(intnum)
            Graph :      [2] [[1]] []
            Polynomial : (kappa_1)_0
            3/8
            Graph :      [2] [[1]] []
            Polynomial : psi_1
            1/24
            Graph :      [1, 1] [[3], [1, 4]] [(3, 4)]
            Polynomial : 1
            0
            Graph :      [1] [[3, 4, 1]] [(3, 4)]
            Polynomial : 1
            10/3
        """
        return self.delta_pushforward().evaluate()



class TautologicalAdmRing(UniqueRepresentation, Parent):
    r"""
    The tautological vector space of the Chow group of the moduli space of admissible covers with coefficients in QQ

    EXAMPLES::

        sage: from admcycles.hurwitz.admcover import *
        sage: TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]})
        TautologicalAdmRing(h=3, g=1, n=3, d=3, ram={1: [3], 2: [2, 1], 3: [2, 1]})
                
    """
    Element = TautologicalAdmClass
    #h genus of top curve, g genus of target curve, n number of markings of target curve, d degree of cover, ram ramification as dict with markings of target as keys and boolean check existence, if it should be checked whether stratum is not empty, standard is that it is checked.
    @staticmethod
    def __classcall__(cls, *args, **kwds):
        h = kwds.pop('h', None)
        g = kwds.pop('g', None)
        n = kwds.pop('n', None)
        d = kwds.pop('d', None)
        ram = kwds.pop('ram', None)
        check_existence=kwds.pop('check_existence',None)
        #print(check_existence)
        if kwds:
            raise ValueError('unknown arguments {}'.format(list(kwds.keys())))
        if len(args) >= 1:
            if h is not None:
                raise ValueError('genus h of top curve specified twice')
            h = args[0]
        if len(args) >= 2:
            if g is not None:
                raise ValueError('genus g of target curve specified twice')
            g = args[1]
        if len(args) >= 3:
            if n is not None:
                raise ValueError('number n of marked points specified twice')
            n = args[2]
        if len(args) >= 4:
            if d is not None:
                raise ValueError('degree d specified twice')
            d = args[3]
        if len(args) >= 5:
            if ram is not None:
                raise ValueError('ramification ram is sepcified twice')
            ram=args[4]
        if len(args) >=6:
            if check_existence is not None:
                raise ValueError('existence specified twice')
            check_existence=args[5]
        if len(args) > 6:
            raise ValueError('too many arguments for TautologicalRing: {}'.format(args))

        if check_existence == None:
            check_existence = True
        #print(check_existence)
        if not isinstance(h, numbers.Integral) or h < 0:
            raise ValueError('h must be a non-negative integer')
        h=ZZ(h)

        if not isinstance(g, numbers.Integral) or g < 0:
            raise ValueError('g must be a non-negative integer')
        g=ZZ(g)

        if not isinstance(d, numbers.Integral) or d < 0:
            raise ValueError('d must be a non-negative integer')
        d=ZZ(d)

        if n is None:
            n = ZZ.zero()
            markings = ()
        elif isinstance(n, (tuple, list)):
            markings = [ZZ(i) for i in sorted(n)]
            n = len(markings)
            if set(markings) != set(range(1,n+1)):
                raise ValueError('markings have to be 1,...,n')
            markings.sort()
            if markings and markings[0] <= 0:
                raise ValueError('markings must be positive integers')
            if any(markings[i] == markings[i + 1] for i in range(n - 1)):
                raise ValueError('repeated marking')
            markings = tuple(markings)
        elif isinstance(n, numbers.Integral):
            if n < 0:
                raise ValueError('n must be a non-negative integer')
            n = ZZ(n)
            markings = tuple(range(1, n + 1))
        else:
            raise TypeError('invalid input')

        # if ramification is given by dict, make a list out of it, as markings are 1,...,n anyways
        if isinstance(ram, list):
            for i in range(len(ram)):
                if not isinstance(ram[i],list):
                    raise TypeError('all entrys of ramifications have to be lists')
                if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                    raise TypeError('all entrys of ramification have to be lists of integers')
                if not sum(ram[i]) == d:
                    raise ValueError('ramifications have to sum up to d')
            tuple_ram=tuple(ram)

        elif isinstance(ram, dict):

            if not set(ram.keys()) == set(list(markings)):
                raise ValueError('keys of ramification have to be the markings')

            for i in ram.keys():
                if not isinstance(ram[i],list):
                    raise TypeError('all entrys of ramifications have to be lists')
                if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                    raise TypeError('all entrys of ramification have to be lists of integers')
                if not sum(ram[i]) == d:
                    raise ValueError('ramifications have to sum up to d')
            list_ram=[]

            for i in range(1,len(ram)+1):
                list_ram.append(ram[i])
            tuple_ram=tuple([tuple(i) for i in list_ram])
        else:
            raise ValueError('wrong ramification')

        if (g, n) in [(0, 0), (0, 1), (0, 2), (1, 0)]:
            raise ValueError('unstable pair (g,n) = ({}, {})'.format(g, n))

        #check if stratum exists
        if check_existence:
            #print('existence_check')
            #print(d)
            b = len(elementUnion(list(tuple_ram)))
            sourceGraph=StableGraph([h], [list(range(1, b+1))],[])
            targetGraph=StableGraph([g], [list(range(1, n+1))],[])
            vertexMap={0:0}
            halfedgeMap={}
            sourceRam={}
            count=1
            for i in range(len(tuple_ram)):
                for j in range(len(tuple_ram[i])):
                    halfedgeMap[count]=i+1 
                    sourceRam[count]=tuple_ram[i][j]
                    count +=1
            degree={0:d}
            #print(halfedgeMap)
            genericCov=AdmissibleCoverGraph(sourceGraph, targetGraph, vertexMap, halfedgeMap, sourceRam, degree, d)
            #print(genericCov)
            if not genericCov.smoothExists():
                raise ValueError('described space is empty')
        



        #print(markings)
        #print(tuple_ram)

        return super(TautologicalAdmRing, cls).__classcall__(cls, h, g, markings, d, tuple_ram)

    def __init__(self, h,g, markings, d, tuple_ram):
        r"""
        INPUT:

        h : integer
          genus of source curve
        g : integer
          genus of target curve
        markings : tuple of distinct positive integers
          list of markings of the target curve
        d : integer
            degree of cover
        tuple_ram:
            a dictionary containg the ram

        """
        #R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]}) 
        #print('init called')
        Parent.__init__(self, base=QQ, category=VectorSpaces(QQ))
        #print('reached after parent')
        self._h = h
        self._g = g
        self._n=len(markings)
        self._d=d

        ram={}
        for i in range(1,self._n+1):
            ram[i]=list(tuple_ram[i-1])
        self._ram = ram
        self._tuple_ram=tuple_ram
        self._b = len(elementUnion(list(self._ram.values())))  # number of markings of source curve

    def _repr_(self):
        return 'TautologicalAdmRing(h={}, g={}, n={}, d={}, ram={})'.format(self._h, self._g, self._n, self._d, self._ram)

    def sourceRing(self):
        return TautologicalRing(self._h,self._b)

    def targetRing(self):
        return TautologicalRing(self._g,self._n)


    def zero(self):
        return self.element_class(self,[])

    #returns the graph cover corresponding to the full stratum 
    def trivial_cov(self):
        sourceGraph=StableGraph([self._h], [list(range(1, self._b+1))],[])
        targetGraph=StableGraph([self._g], [list(range(1, self._n+1))],[])
        vertexMap={0:0}
        halfedgeMap={}
        sourceRam={}
        count=1
        for i in range(len(self._tuple_ram)):
            for j in range(len(self._tuple_ram[i])):
                halfedgeMap[count]=i+1 
                sourceRam[count]=self._tuple_ram[i][j]
                count +=1
        #print(self._d)
        degree={0:self._d}
        #print(halfedgeMap)
        return AdmissibleCoverGraph(sourceGraph, targetGraph, vertexMap, halfedgeMap, sourceRam, degree, self._d)

    def zero(self):
        r"""
        Return the zero element.

        EXAMPLES::
            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False)        
            sage: R.zero()                                                                  
            0

        """
        return self.element_class(self,[])

    def fundamental_class(self):
        r"""
        Returns trivial cover with no decoration.

        EXAMPLES::

            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False)
            sage: R.fundamental_class()
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: 1
            
        """
        return self(self.trivial_cov())

    one = fundamental_class

    def psi(self, i, type='target'):
        r"""
        Return the class `\psi_i` on `\Adm_{h,g,n,d,lambda}` as pullback form source if type is source. 
        If type is target 

        INPUT:

        i : integer
            the leg number associated to the psi class
        type:
            specifies if input is source or target decoration

        EXAMPLES::

            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False)
            sage: R.psi(5, type='source')
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: psi_3

            sage: R.psi(1)                                                                  
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: psi_1
            
            sage: R.psi(1,type='source')                                                    
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: 1/3*psi_1
            

            

        """
        if type == 'source':
            return self.phi_pullback(self.sourceRing().psi(i))
        
        elif type == 'target':
            return self.delta_pullback(self.targetRing().psi(i))

        else:
            raise ValueError('type of decoration needs to be either target or source')


    def kappa(self, a, type = 'target'):
        r"""
        Return the class `\kappa_a` on `\Adm_{h,g,n,d,lambda}` (as pullback form source).

        INPUT:

        a : integer
            the vertex number associated to the psi class

        EXAMPLES::

            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalAdmRing(3,1,[1,2,3],3,{1:[3],2:[2,1],3:[2,1]},False)
            sage: R.kappa(2, type='source')
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: 3*(kappa_2)_0
            
            sage: R.kappa(2)                                                                
            cover is: source curve is: [3] [[1, 2, 3, 4, 5]] []
            target curve is: [1] [[1, 2, 3]] []
            map on vertices is: {0: 0}
            map on legs is: {1: 1, 2: 2, 3: 2, 4: 3, 5: 3}
            ramification on markings is: {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
            degree on each vertex is: {0: 3}
            global degree is: 3
            
            decoration on target is: (kappa_2)_0
            
            

        """
        
        if type == 'source':
            return self.phi_pullback(self.sourceRing().kappa(a))
        
        elif type == 'target':
            return self.delta_pullback(self.targetRing().kappa(a))

        else:
            raise ValueError('type of decoration needs to be either target or source')



    def generators(self, r=None):
        r"""
        INPUT:

        r : integer (optional)
            the degree. If provided, only returns the generators of a given degree.

        EXAMPLES::

            sage: from admcycles.hurwitz.admcover import TautologicalAdmRing
            sage: R=TautologicalAdmRing(2,1,1,3,{1:[3]})                                    
            sage: R.generators()                                                            
            [cover is: source curve is: [2] [[1]] []
             target curve is: [1] [[1]] []
             map on vertices is: {0: 0}
             map on legs is: {1: 1}
             ramification on markings is: {1: 3}
             degree on each vertex is: {0: 3}
             global degree is: 3
            <BLANKLINE>
             decoration on target is: 1
             ,
             cover is: source curve is: [2] [[1]] []
             target curve is: [1] [[1]] []
             map on vertices is: {0: 0}
             map on legs is: {1: 1}
             ramification on markings is: {1: 3}
             degree on each vertex is: {0: 3}
             global degree is: 3
            <BLANKLINE>
             decoration on target is: (kappa_1)_0
             ,
             cover is: source curve is: [2] [[1]] []
             target curve is: [1] [[1]] []
             map on vertices is: {0: 0}
             map on legs is: {1: 1}
             ramification on markings is: {1: 3}
             degree on each vertex is: {0: 3}
             global degree is: 3
            <BLANKLINE>
             decoration on target is: psi_1
             ,
             cover is: source curve is: [1] [[1, 2, 3]] [(2, 3)]
             target curve is: [0] [[3, 4, 1]] [(3, 4)]
             map on vertices is: {0: 0}
             map on legs is: {1: 1, 2: 3, 3: 4}
             ramification on markings is: {1: 3, 2: 3, 3: 3}
             degree on each vertex is: {0: 3}
             global degree is: 3
            <BLANKLINE>
             decoration on target is: 1
             ,
             cover is: source curve is: [0] [[1, 2, 3, 4, 5]] [(2, 3), (4, 5)]
             target curve is: [0] [[3, 4, 1]] [(3, 4)]
             map on vertices is: {0: 0}
             map on legs is: {1: 1, 2: 3, 3: 4, 4: 3, 5: 4}
             ramification on markings is: {1: 3, 2: 2, 3: 2, 4: 1, 5: 1}
             degree on each vertex is: {0: 3}
             global degree is: 3
            <BLANKLINE>
             decoration on target is: 1
             ]

        NOTE:
        
        For now, the generators are not guaranteed to be pairwise non-isomorphic. As an
        example, the two following generators are equivalent::
        
            sage: from admcycles.hurwitz.admcover import isCoverIsomorphic
            sage: R=TautologicalAdmRing(3,2,0,2,dict())
            sage: L = R.generators(1)   
            sage: a = L[1]; a
            cover is: source curve is: [1, 1, 1] [[1], [3], [2, 4]] [(1, 2), (3, 4)]
            target curve is: [1, 1] [[2], [3]] [(2, 3)]
            map on vertices is: {0: 0, 1: 0, 2: 1}
            map on legs is: {1: 2, 2: 3, 3: 2, 4: 3}
            ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
            degree on each vertex is: {0: 1, 1: 1, 2: 2}
            global degree is: 2
            <BLANKLINE>
            decoration on target is: 1
            <BLANKLINE>
            sage: b = L[2]; b
            cover is: source curve is: [1, 1, 1] [[1, 3], [2], [4]] [(1, 2), (3, 4)]
            target curve is: [1, 1] [[2], [3]] [(2, 3)]
            map on vertices is: {0: 0, 1: 1, 2: 1}
            map on legs is: {1: 2, 2: 3, 3: 2, 4: 3}
            ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
            degree on each vertex is: {0: 2, 1: 1, 2: 1}
            global degree is: 2
            <BLANKLINE>
            decoration on target is: 1
            <BLANKLINE>
            sage: ga = list(a._terms.keys())[0]
            sage: gb = list(b._terms.keys())[0]  
            sage: isCoverIsomorphic(ga, gb)
            True   
        """
        target=self.targetRing()
        tar_gens=target.generators(r)
        outList=[]
        for gen in tar_gens:
            pulled_back=self.delta_pullback(gen, check=False)
            for k, t in pulled_back._terms.items():
                c = t._stratumclass.poly.coeff[0]
                outList.append(ZZ(1)/c*self.element_class(self,{k: t}))
        return outList
        

        

    def _element_constructor_(self, arg, kappa=None, psi=None, poly=None):
        if isinstance(arg, TautologicalAdmClass):
            P=arg.parent()
            if P._h != self._h or P._g != self._g or P._n != self._n or P._d != self._d:
                raise ValueError('wrong moduli')
            return self.element_class(self, {cov: term.copy() for cov, term in arg._terms.items()})

        elif not arg:
            return self.zero()
        elif isinstance(arg, AdmissibleCoverGraph):
            dec=decstratum(arg._source, kappa=kappa, psi=psi, poly=poly)
            #print(dec)
            decSource=decoratedSourceCoverStratumClass(arg, dec)
            #print(decSource)
            decTarget=decSource.correspDecTargetStratum()
            #print(decTarget)
            return self.element_class(self, [decTarget])
        elif isinstance(arg, (tuple, list)):
            for term in arg:
                if not isinstance(term, decordelta_atedTargetCoverStratumClass):
                    raise TypeError('must be a list of decorated target cover stratum classes')
            return self.element_class(self, arg)
        else:
            raise NotImplementedError('unknown argument of type arg={}'.format(arg))

    def delta_pullback(self,cl,check=True):
        r"""
        Computes the pullback of a tautological class by the target map delta to the current ring

        INPUT:

        -cl: a tautological class


        EXAMPLES::
        
            sage: from admcycles.hurwitz.admcover import *
            sage: R=TautologicalRing(0,5)
            sage: gamma=StableGraph([0,0],[[1,2,3,6],[4,5,7]],[(6,7)])
            sage: b=R(gamma,psi={1:1})  
            sage: S=TautologicalAdmRing(1,0,5,2,{1:[2],2:[2],3:[2],4:[2],5:[1,1]})
            sage: c=S.delta_pullback(b)
            sage: c
            cover is: 
            source curve is: [1, 0] [[1, 2, 3, 7], [4, 5, 6, 8]] [(7, 8)]
            target curve is: [0, 0] [[1, 2, 3, 6], [4, 5, 7]] [(6, 7)]
            map on vertices is: {0: 0, 1: 1}
            map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 5, 7: 6, 8: 7}
            ramification on markings is: {1: 2, 2: 2, 3: 2, 4: 2, 5: 1, 6: 1, 7: 2, 8: 2}
            degree on each vertex is: {0: 2, 1: 2}
            global degree is: 2
            decoration on target is: 2*psi_1
        """
        pulled_terms={}
        for gamma,term in cl._terms.items():
            covsOverGamma=covOverGraphMarkRam(gamma, self._ram, self._d, connected=True, topGenus=self._h, check=True, remove=True, overId = True)
            for cov in covsOverGamma:
                classOfCov=decoratedTargetCoverStratumClass(cov,term)
                #print(len(cov.targetIsosRespectingRam()))
                #input('this is new term')
                if cov in pulled_terms:
                    pulled_terms[cov]._stratumclass.poly+=ZZ(1)/len(cov.relativeAutomorphisms())* cov.prod_of_ram()*classOfCov._stratumclass.poly
                else:
                    pulled_terms[cov]=ZZ(1)/len(cov.relativeAutomorphisms())*  cov.prod_of_ram()*classOfCov

        return self.element_class(self, pulled_terms)


    def phi_pullback(self,cl,check=True):
        r"""
        Computes the pullback of a tautological class by the source map phi.

        INPUT:

        -cl: a tautological class


        EXAMPLES::

            sage: from admcycles.hurwitz.admcover import *
            sage: gamma=StableGraph([1,1],[[3,5],[1,2,4,6]],[(3,4),(5,6)])
            sage: R=TautologicalRing(3,2)
            sage: a=R(gamma,psi={3:2})
            sage: S=TautologicalAdmRing(3,1,2,3,{1:[3],2:[3]})
            sage: S.phi_pullback(a)
            cover is:
            source curve is: [0, 1, 1] [[1, 2, 3, 5, 7], [4], [6, 8]]
            [(3, 4), (5, 6), (7, 8)]
            target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
            map on vertices is: {0: 0, 1: 1, 2: 1}
            map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
            ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1,
            6: 1, 7: 1, 8: 1}
            degree on each vertex is: {0: 3, 1: 1, 2: 2}
            global degree is: 3
            decoration on target is: -psi_3*psi_4^2 - psi_4^3
        """
        P=cl.parent()
        pulled_terms={}

        for A,term in cl._terms.items():
            #print('some term found')
            polyOnA=term.poly
            AStructList=computePullback2(P._g,self._g,self._d,A,ram=self._ram, overId=True)
            #print(AStructList)
            #input("press to continue")
            for struct in AStructList:
                curCov=struct._cov
                pullofPoly=term.poly.graphpullback(struct._dicv, struct._dicl) #pulls back decoration on A to a polynomialm, which is a decoration of the source of the cover
                sourceDeco=decstratum(struct._cov._source, poly=pullofPoly) #decoration on source graph
                targetPoly=1 #computes excess parts without coeffs
                for (i,j),m in struct.howOftenTargeted().items():
                    targetPoly*=(-psicl(i,len(struct._cov._target.leglist()))+(-psicl(j,len(struct._cov._target.leglist()))))**(m-1)
                excessDeco=decstratum(struct._cov._target, poly=targetPoly) #decoration on target
                excessDecoTargetClass=decoratedTargetCoverStratumClass(struct._cov, excessDeco) #class of last decoration
                #print(struct.coeffOfPhiPullback())
                excessDecoTargetClass.addSourceDecoration(sourceDeco) #add poly from pullback to decorated source class
                finalClass=struct.coeffOfPhiPullback()*excessDecoTargetClass #computation of final class
                #if len(struct.AinvAutos()) != 1:
                    #print('non trivial coeff from autos!')
                    #print(len(struct.AinvAutos()) )
                    #print([aut._targetiso._vertexMap for aut in struct.AinvAutos()])
                if curCov in pulled_terms:
                    pulled_terms[curCov]._stratumclass.poly+= ZZ(1)/len(struct.AinvAutos())*finalClass._stratumclass.poly
                else:
                    pulled_terms[curCov]=ZZ(1)/len(struct.AinvAutos())*finalClass

        return self.element_class(self,pulled_terms)


# def delta_pullback(cl,h,d,ram,check=True):
#     r"""
#     Computes the pullback of a tautological class by the target map delta.

#     INPUT:

#     -cl: a tautological class
#     -h: an integer: genus of the target curves
#     -d: an integer: degree of the morphisms
#     -ram: a dictionary with markings as keys and ramification lists as values

#     EXAMPLES::
    
#         sage: from admcycles.hurwitz.admcover import *
#         sage: R=TautologicalRing(0,5)
#         sage: gamma=StableGraph([0,0],[[1,2,3,6],[4,5,7]],[(6,7)])
#         sage: b=R(gamma,psi={1:1})  
#         sage: c=delta_pullback(b,1,2,{1:[2],2:[2],3:[2],4:[2],5:[1,1]})
#         sage: c
#         cover is: 
#         source curve is: [1, 0] [[1, 2, 3, 7], [4, 5, 6, 8]] [(7, 8)]
#         target curve is: [0, 0] [[1, 2, 3, 6], [4, 5, 7]] [(6, 7)]
#         map on vertices is: {0: 0, 1: 1}
#         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 5, 7: 6, 8: 7}
#         ramification on markings is: {1: 2, 2: 2, 3: 2, 4: 2, 5: 1, 6: 1, 7: 2, 8: 2}
#         degree on each vertex is: {0: 2, 1: 2}
#         global degree is: 2
#         decoration on target is: 2*psi_1
#     """
#     P=cl.parent()
#     CD= TautologicalAdmRing(h,P._g, P._n, d, ram, check_existence=check) #codomain
#     #print('ring created')
#     pulled_terms={}
#     for gamma,term in cl._terms.items():
#         covsOverGamma=covOverGraphMarkRam(gamma, ram, d, connected=True, topGenus=h, check=True, remove=True, overId = True)
#         for cov in covsOverGamma:
#             classOfCov=decoratedTargetCoverStratumClass(cov,term)
#             #print(len(cov.targetIsosRespectingRam()))
#             #input('this is new term')
#             if cov in pulled_terms:
#                 pulled_terms[cov]._stratumclass.poly+=ZZ(1)/len(cov.relativeAutomorphisms())* cov.prod_of_ram()*classOfCov._stratumclass.poly
#             else:
#                 pulled_terms[cov]=ZZ(1)/len(cov.relativeAutomorphisms())*  cov.prod_of_ram()*classOfCov

#     return CD.element_class(CD, pulled_terms)






# #computes the phi pullback of a TautologicalClass to Adm h,g,n,d,ram, where h is specified by the input
# def phi_pullback(cl,g,n,d,ram,check=True):
#     r"""
#     Computes the pullback of a tautological class by the source map phi.

#     INPUT:

#     -cl: a tautological class
#     -g: an integer: genus of the target curves
#     -n: an integer: number of markings of target curve
#     -d: an integer: degree of the morphisms
#     -ram: a dictionary with markings as keys and ramification lists as values



#     EXAMPLES::

#         sage: from admcycles.hurwitz.admcover import *
#         sage: gamma=StableGraph([1,1],[[3,5],[1,2,4,6]],[(3,4),(5,6)])
#         sage: R=TautologicalRing(3,2)
#         sage: a=R(gamma,psi={3:2})
#         sage: phi_pullback(a,1,2,3,{1:[3],2:[3]})
#         cover is:
#         source curve is: [0, 1, 1] [[1, 2, 3, 5, 7], [4], [6, 8]]
#         [(3, 4), (5, 6), (7, 8)]
#         target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
#         map on vertices is: {0: 0, 1: 1, 2: 1}
#         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
#         ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1,
#         6: 1, 7: 1, 8: 1}
#         degree on each vertex is: {0: 3, 1: 1, 2: 2}
#         global degree is: 3
#         decoration on target is: -psi_3*psi_4^2 - psi_4^3
#     """
#     P=cl.parent()
#     CD=TautologicalAdmRing(P._g,g,n,d,ram,check_existence=check) #codomain
#     pulled_terms={}

#     for A,term in cl._terms.items():
#         #print('some term found')
#         polyOnA=term.poly
#         AStructList=computePullback2(P._g,g,d,A,ram=ram, overId=True)
#         #print(AStructList)
#         #input("press to continue")
#         for struct in AStructList:
#             curCov=struct._cov
#             pullofPoly=term.poly.graphpullback(struct._dicv, struct._dicl) #pulls back decoration on A to a polynomialm, which is a decoration of the source of the cover
#             sourceDeco=decstratum(struct._cov._source, poly=pullofPoly) #decoration on source graph
#             targetPoly=1 #computes excess parts without coeffs
#             for (i,j),m in struct.howOftenTargeted().items():
#                 targetPoly*=(-psicl(i,len(struct._cov._target.leglist()))+(-psicl(j,len(struct._cov._target.leglist()))))**(m-1)
#             excessDeco=decstratum(struct._cov._target, poly=targetPoly) #decoration on target
#             excessDecoTargetClass=decoratedTargetCoverStratumClass(struct._cov, excessDeco) #class of last decoration
#             #print(struct.coeffOfPhiPullback())
#             excessDecoTargetClass.addSourceDecoration(sourceDeco) #add poly from pullback to decorated source class
#             finalClass=struct.coeffOfPhiPullback()*excessDecoTargetClass #computation of final class
#             #if len(struct.AinvAutos()) != 1:
#                 #print('non trivial coeff from autos!')
#                 #print(len(struct.AinvAutos()) )
#                 #print([aut._targetiso._vertexMap for aut in struct.AinvAutos()])
#             if curCov in pulled_terms:
#                 pulled_terms[curCov]._stratumclass.poly+= ZZ(1)/len(struct.AinvAutos())*finalClass._stratumclass.poly
#             else:
#                 pulled_terms[curCov]=ZZ(1)/len(struct.AinvAutos())*finalClass

#     return CD.element_class(CD,pulled_terms)




class AdmissibleCoverIso(object):
    r"""
    AdmissibleCoverIso

    An admissible cover isomorphism consists of a source and a target admissible cover and isomorphisms of the top, resp the source, resp. the target curves that make everything commute
        """
    def __init__(self, sourceCover, targetCover, sourceIso, targetIso, check = True):

        if check:
            if not isinstance(sourceCover, AdmissibleCoverGraph) or\
               not isinstance(targetCover, AdmissibleCoverGraph):
                raise TypeError('source, target must be admissible covers')

            if not isinstance(sourceIso, stableGraphIso) or \
               not isinstance(targetIso, stableGraphIso):
                raise TypeError('sourceIso, targetIso have to be isomorphisms of curves')

            if not sourceCover._source == sourceIso._source or \
               not sourceCover._target == targetIso._source or \
               not targetCover._source == sourceIso._target or \
               not targetCover._target == targetIso._target:
                   raise ValueError('targets and sources of isos do not match with coverings')

            for l in elementUnion(sourceCover._source._legs):
                if not sourceCover._ramification[l]==targetCover._ramification[sourceIso._legMap[l]]:
                    raise ValueError('iso does not resprect ramification')

            for v in range(0, len(sourceCover._source._genera)):
                firstCovThenIso=targetIso._vertexMap[sourceCover._vertexMap[v]]
                firstIsoThenCov=targetCover._vertexMap[sourceIso._vertexMap[v]]
                if not firstCovThenIso == firstIsoThenCov:
                    raise ValueError('square does not commute for vertices')

            for l in elementUnion(sourceCover._source._legs):
                firstCovThenIso=targetIso._legMap[sourceCover._halfedgeMap[l]]
                firstIsoThenCov=targetCover._halfedgeMap[sourceIso._legMap[l]]
                if not firstCovThenIso == firstIsoThenCov:
                    raise ValueError('square does not commute for legs')

        self._sourceCover = sourceCover
        self._targetCover = targetCover
        self._sourceIso = sourceIso
        self._targetiso = targetIso






 

class stableGraphIso(object):
    r"""
    a stable graph iso object consists of a source graph and a target graph and has two dictionaries describing the map on the level of vertices and edges
    """
    def __init__(self, source, target, vertexMap, legMap, check = True):
        if check:
            if not isinstance(source, StableGraph) or\
               not isinstance(target, StableGraph):
                raise TypeError('source, target must be stable graphs')

            if not isinstance(vertexMap, dict) or \
               not isinstance(legMap, dict):
                raise TypeError('vertexMap, legMap must be dictionaries')

            if not len(source._genera) == len(target._genera) or \
               not len(elementUnion(source._legs)) == len(elementUnion(target._legs)):
                   raise ValueError("source graphes cannot be isomorphic")
            
            if not set(vertexMap.keys()) == set(range(0, len(source._genera))) or\
               not set(legMap.keys()) == set(elementUnion(source._legs)):
                   raise ValueError('dictionaries do not have correct keys')


            if not set(vertexMap.values()) == set(range(0, len(target._genera))) or\
               not set(legMap.values()) == set(elementUnion(target._legs)):
                   raise ValueError('dictionaries do not have correct values')

            for v in list(range(0, len(source._genera))):
                for l in source._legs[v]:
                    if not legMap[l] in target._legs[vertexMap[v]]:
                        raise ValueError('image of halfedges have to be attached to image of vertex')  

            for (i,j) in source._edges:
                if not (((legMap[i],legMap[j]) in target._edges) or ((legMap[j],legMap[i]) in target._edges)):
                    print(source._edges)
                    print(target._edges)
                    print(legMap[i])
                    print(legMap[j])
                    print(((legMap[i],legMap[j]) in target._edges) or ((legMap[j],legMap[i]) in target._edges))
                    print(vertexMap)
                    print(legMap)
                    print(i,j)
                    raise ValueError('Map is not well defined on edges')

            for v in list(range(0, len(source._genera))):
                if not source._genera[v] == target._genera[vertexMap[v]]:
                    raise ValueError('vertices are not mapped to vertices with same genus')

        self._source=source
        self._target=target
        self._vertexMap=vertexMap
        self._legMap=legMap





class almSurjAStruct(object):
    r"""
    consists of a cover a stable graph A and an A-structure on the source, stored by dicv (dictionary that maps vertices of source to vertices of A) 
    and dicl (dictionary that maps halfedges of A to halfedges of source)
    """
    def __init__(self, cov, A, dicv, dicl, check = True):
        if check:
            if not isinstance(cov, AdmissibleCoverGraph):
                raise TypeError('cov has to be an admissible cover graph')
            if not isinstance(A, StableGraph):
                raise TypeError('A has to be a stable graph')
            if not isinstance(dicv, dict):
                raise TypeError('dicv has to be a dictionary')
            if not isinstance(dicl, dict):
                raise TypeError('dicl has to be a dictionary')
            if not set(dicv.keys())==set(range(0, len(cov._source._genera))):
                raise TypeError('keys of dicv have to be vertices of source of cover')
            for i in range(0, len(cov._source._genera)):
                if not dicv[i] in range(0, len(A._genera)):
                    raise TypeError('dicv has to map to the vertices of A')

            if not set(dicl.keys())==set(elementUnion(A.legs())):
                raise TypeError('keys of dicl have to be halfedges of A')
            for i in elementUnion(A.legs()):
                if not dicl[i] in elementUnion(cov._source.legs()):
                    raise TypeError('dicl has to map to the halfedges of source')

            if not len(set(dicl.values())) == len(dicl.values()):
                raise ValueError('dicl has to be injective')

            for (i,j) in A._edges:
                if not( (dicl[i], dicl[j]) in cov._source._edges or (dicl[j], dicl[i]) in cov._source._edges):
                    print(cov._source)
                    print(A)
                    print(dicl)
                    print(i)
                    print(j)
                    raise ValueError('dicl has to map edges to edges')

            for i in A.list_markings():
                if not dicl[i] == i:
                    raise ValueError('dicl[i] is not corresponding edge in source')

            if not set(dicv.values()) == set(range(0,len(A._genera))):
                raise ValueError('dicv has to be surjective')

            for h in elementUnion(A.legs()):
                if not A.vertex(h) == dicv[cov._source.vertex(dicl[h])]:
                    raise ValueError('dicv and dicl not compatible')

            for v in range(0, len(A._genera)):
                newGen=[]
                newLeg=[]
                for w in range(0, len(cov._source._genera)):
                    if dicv[w] == v:
                        newGen.append(cov._source._genera[w])
                        newLeg.append(cov._source._legs[w])
                newEdge=[]
                for (i,j) in cov._source._edges:
                    if i in elementUnion(newLeg) and j in elementUnion(newLeg) and i not in dicl.values():
                        newEdge.append((i,j))
                preImGraph=StableGraph(newGen,newLeg,newEdge)

                if not preImGraph.g()==A._genera[v]:
                    raise ValueError('genus of preimGraph is not genus at v')

                if not preImGraph.n()==len(A.legs(v)):
                    raise ValueError('number of legs of preimGraph is not number of legs at v')

            imEdges=[]
            for (i,j) in A._edges:
                imI=cov._halfedgeMap[dicl[i]]
                imJ=cov._halfedgeMap[dicl[j]]
                if (imI, imJ) in cov._target._edges:
                    imEdges.append((imI, imJ))
                elif (imJ, imI) in cov._target._edges:
                    imEdges.append((imJ, imI))
                else:
                    raise ValueError('something is weird here')
            if not set(imEdges) == set(cov._target._edges):
                raise ValueError('A structure is not almost surjective')

        self._cov=cov
        self._A=A
        self._dicv=dicv
        self._dicl=dicl

    def __repr__(self):
        return 'cover is: \n'+ repr(self._cov)\
        +'\nA is: '+ repr(self._A)\
        +'\nmap on vertices is: ' + repr(self._dicv)\
        +'\nmap on legs is: ' + repr(self._dicl) + '\n'

    #we implement the formula from Schmidt-vanZelm 4.7. for degree 2 (as then we have a Z/2Z action for sure)
    def topChernClass(self):
        if not self._cov._globalDegree == 2:
            raise ValueError('works only for degree 2 so far')

        ImOfBeta=[]
        for (i,j) in A._edges:
            if (dicl[i], dicl[j]) in cov._source._edges:
                ImOfBeta.append((dicl[i], dicl[j]))
            else:
                ImOfBeta.append((dicl[j], dicl[i]))
        finalSet=[]
        for (i,j) in ImOfBeta:
            if self._cov._ramification[i] == 2:
                finalSet.append((i,j))
            else:
                finalSet.append((i,j))
                #other edge over base
                otherEdge=[(l,k) for (l,k) in ImOfBeta._edges if self._cov._halfedgeMap[l] == self._cov._halfedgeMap[i] or self._cov._halfedgeMap[l] == self._cov._halfedgeMap[j]]
                for e in otherEdge:
                    ImOfBeta.pop(e)

        numvert=len(self._cov._source._genera)
        excesspoly=admcycles.onekppoly(numvert)
        for (e0,e1) in finalSet:
            excesspoly*=( (-1)*(admcycles.psicl(e0,numvert)+admcycles.psicl(e1,numvert)))

    #returns a dict with keys the edges of the target and as value the cardinality of how many edges of A map to it:
    def howOftenTargeted(self):
        outDict={e:0 for e in self._cov._target._edges}
        for (i,j) in self._A._edges:
            if (self._dicl[i], self._dicl[j]) in self._cov._source._edges:
                (x,y)=(self._dicl[i], self._dicl[j])  #current Edge
            elif (self._dicl[j], self._dicl[i]) in self._cov._source._edges:
                (x,y)=(self._dicl[j], self._dicl[i])
            else: 
                raise ValueError
            if (self._cov._halfedgeMap[x], self._cov._halfedgeMap[y]) in self._cov._target._edges:
                outDict[(self._cov._halfedgeMap[x], self._cov._halfedgeMap[y])]+=1
            else:
                outDict[(self._cov._halfedgeMap[y], self._cov._halfedgeMap[x])]+=1
        return outDict
    #computes the product of the fraction of the ramification of those edges, which are not in the image of A
    def coeffOfPhiPullback(self):
        edgeImOfAStruct=[]
        for (i,j) in self._A._edges:
            if (self._dicl[i], self._dicl[j]) in self._cov._source._edges:
                edgeImOfAStruct.append((self._dicl[i], self._dicl[j]))
            else:
                edgeImOfAStruct.append((self._dicl[j], self._dicl[i]))
        compOfEdgeIm=[(i,j) for (i,j) in self._cov._source._edges if (i,j) not in edgeImOfAStruct]

        return prod([self._cov._ramification[i] for (i,j) in compOfEdgeIm])

    #returns a list of all isos of the cover, which leave the image of A invariant    
    def AinvAutos(self):
        allAutos=listCoverIso(self._cov, self._cov)
        invarAuts=[]
        edgeImOfA = [] #edges in the image of firstAstruct
        for (i,j) in self._A._edges:
            if (self._dicl[i], self._dicl[j]) in self._cov._source._edges:
                edgeImOfA.append((self._dicl[i], self._dicl[j]))
            elif (self._dicl[j], self._dicl[i]) in self._cov._source._edges:
                edgeImOfA.append((self._dicl[j], self._dicl[i]))
            else:
                raise ValueError('sth wrong here')
        
        for aut in allAutos:
            if all([aut._sourceIso._legMap[i] == i for (i,j) in edgeImOfA]):
                invarAuts.append(aut)
        
        return invarAuts




#takes as input a cover in normal form and a kappa psi polynomial on the source curve
class decoratedSourceCoverStratumClass(object):
    r"""
    """
    def __init__(self, cov, stratumclass, check=True):
        if check:
            if not isinstance(cov, AdmissibleCoverGraph):
                raise TypeError('cov has to be an admissible cover graph')
            if not isinstance(stratumclass, decstratum):
                raise TypeError('poly has to be a decorated stratum class')
            if not stratumclass.gamma == cov._source:
                raise ValueError('graph of stratum class has to be source graph from cover')
        self._cov= cov
        self._stratumclass=stratumclass

    def __repr__(self):
        return 'cover is: '+ repr(self._cov)\
        +'\ndecoration on source is: ' + repr(self._stratumclass.poly)+'\n'

    def correspDecTargetStratum(self):
        newMonoms=[]
        newCoeff=[]
        inMonoms=self._stratumclass.poly.monom
        inCoeffs=self._stratumclass.poly.coeff
        for i in range(len(inMonoms)):
            
            curCoeff=inCoeffs[i]
            inKappas=inMonoms[i][0]
            maxKappa=max([len(k) for k in inKappas]) #highest kappa occuring in monoial
            #inPsi=inMonoms[i][1]
            newKappa = [[0 for k in range(maxKappa)] for j in range(len(self._cov._target._genera))] #initialise image of monomial
            for j in range(len(inKappas)):
                ckl=inKappas[j] #currentkappaclass 
                imOfJ=self._cov._vertexMap[j] #image of j under cover
                for l in range(len(ckl)):
                    newKappa[imOfJ][l]+=ckl[l]
                    curCoeff=curCoeff*(self._cov._degree[j]**(ckl[l]))

            inPsis=inMonoms[i][1]
            newPsiWithZero={m:0 for m in self._cov._target.leglist()} #initialises empty dictionary, later have to remove zeros
            for j in inPsis.keys():
                newPsiWithZero[self._cov._halfedgeMap[j]]+=inPsis[j]
                curCoeff=curCoeff*((ZZ(1)/self._cov._ramification[j])**inPsis[j])
            newPsi={m: newPsiWithZero[m] for m in self._cov._target.leglist() if newPsiWithZero[m] != 0}
            newMonoms.append((newKappa,newPsi))
            newCoeff.append(curCoeff)

        newPoly=kppoly(newMonoms,newCoeff)
        newStratumClass=decstratum(self._cov._target, poly=newPoly)
        return decoratedTargetCoverStratumClass(self._cov, newStratumClass)

    #canonical form with kappa classes on lowest vertices and psi classes on lowest markings
    def canonicalForm(self):
        return self.correspDecTargetStratum().correspDecSourceStratum()



class decoratedTargetCoverStratumClass(object):
    r"""
    """
    def __init__(self, cov, stratumclass, check=True):
        if check:
            if not isinstance(cov, AdmissibleCoverGraph):
                raise TypeError('cov has to be an admissible cover graph')
            if not isinstance(stratumclass, decstratum):
                raise TypeError('poly has to be a decorated stratum class')
            if not stratumclass.gamma == cov._target:
                raise ValueError('graph of stratum class has to be source graph from cover')
        self._cov= cov
        self._stratumclass=stratumclass

    def __repr__(self):
        return 'cover is: '+ repr(self._cov)\
        +'\ndecoration on target is: ' + repr(self._stratumclass.poly)+'\n'

    def copy(self):
        return decoratedTargetCoverStratumClass(self._cov.copy(), self._stratumclass.copy(), check=False)

    def __neg__(self):
        return decoratedTargetCoverStratumClass(self._cov, -self._stratumclass)

    def __mul__(self, other):
        return self.__rmul__(other)

    def __rmul__(self,other):
        #print('hoi')
        return decoratedTargetCoverStratumClass(self._cov, other*self._stratumclass)

    def correspDecSourceStratum(self):
        newMonoms=[]
        newCoeff=[]
        inMonoms=self._stratumclass.poly.monom
        inCoeffs=self._stratumclass.poly.coeff
        for i in range(len(inMonoms)):
            
            curCoeff=inCoeffs[i]
            inKappas=inMonoms[i][0]
            
            #inPsi=inMonoms[i][1]
            newKappa = [[] for j in range(len(self._cov._source._genera))] #initialise image of monomial
            for j in range(len(inKappas)):
                ckl=inKappas[j] #currentkappaclass 
                preimOfJ=min([v for v in range(len(self._cov._source._genera)) if self._cov._vertexMap[v] == j])  #image of j under cover
                newKappa[preimOfJ]=ckl
                for l in range(len(ckl)):
                    curCoeff=curCoeff*((ZZ(1)/self._cov._degree[preimOfJ])**(ckl[l]))

            inPsis=inMonoms[i][1]
            newPsi={} 
            for j in inPsis.keys():
                print(j)
                print(self._cov._source.leglist())
                print(self._cov)
                preImOfJ=min([k for k in self._cov._source.leglist() if self._cov._halfedgeMap[k] == j])
                newPsi[preImOfJ] = inPsis[j]
                curCoeff=curCoeff*(self._cov._ramification[preImOfJ]**inPsis[j])
            newMonoms.append((newKappa,newPsi))
            newCoeff.append(curCoeff)

        newPoly=kppoly(newMonoms,newCoeff)
        newStratumClass=decstratum(self._cov._source, poly=newPoly)
        return decoratedSourceCoverStratumClass(self._cov, newStratumClass)

    #takes as input a decorated stratum class on the source and brings it into the form as a decoratedTargetCoverStratumClass
    def addSourceDecoration(self, sourceClass, check=True):
        if check:
            if not isinstance(sourceClass, decstratum):
                raise TypeError('sourceClass needs to be a decorated stratum class')
            if not sourceClass.gamma == self._cov._source:
                raise ValueError('graph of stratum class has to be source graph from cover')
        newMonoms=[]
        newCoeff=[]
        inMonoms=sourceClass.poly.monom
        inCoeffs=sourceClass.poly.coeff
        for i in range(len(inMonoms)):
            
            curCoeff=inCoeffs[i]
            inKappas=inMonoms[i][0]
            maxKappa=max([len(k) for k in inKappas]) #highest kappa occuring in monoial
            #inPsi=inMonoms[i][1]
            newKappa = [[0 for k in range(maxKappa)] for j in range(len(self._cov._target._genera))] #initialise image of monomial
            for j in range(len(inKappas)):
                ckl=inKappas[j] #currentkappaclass 
                imOfJ=self._cov._vertexMap[j] #image of j under cover
                for l in range(len(ckl)):
                    newKappa[imOfJ][l]+=ckl[l]
                    curCoeff=curCoeff*(self._cov._degree[j]**(ckl[l]))

            inPsis=inMonoms[i][1]
            newPsiWithZero={m:0 for m in self._cov._target.leglist()} #initialises empty dictionary, later have to remove zeros
            for j in inPsis.keys():
                newPsiWithZero[self._cov._halfedgeMap[j]]+=inPsis[j]
                curCoeff=curCoeff*((ZZ(1)/self._cov._ramification[j])**inPsis[j])
            newPsi={m: newPsiWithZero[m] for m in self._cov._target.leglist() if newPsiWithZero[m] != 0}
            newMonoms.append((newKappa,newPsi))
            newCoeff.append(curCoeff)

        newPoly=kppoly(newMonoms,newCoeff)
        multipliedPoly=newPoly*self._stratumclass.poly
        self._stratumclass.poly=multipliedPoly

    def dimension_filter(self):
        self._stratumclass.dimension_filter()












        

#returns a list of all non separating edges at v
def listNonSeparatingEdges(inGraph, v=None):
    outList=[]
    if v != None:
        
        for (i,j) in inGraph._edges:
            if inGraph.vertex(i) == v and inGraph.vertex(j) == v:
                outList.append((i,j))
        return outList
    else:
        for w in range(0, len(inGraph._genera)):
            outList=outList+listNonSeparatingEdges(inGraph, w)
        return outList




#Creates out of the data of the inGraph, the degree of the map, a dictionary giving the monodromy representation and a list of elements describing the monodromy for the parts coming from the genus a cover.
def CreateSmoothCover(inGraph, d ,mon, monFromGenus = []): 
    #print("This is create function")
    #print("monodromy at ramification is:")
    #print(mon)
    #print("mondromy from genus is:")
    #print(monFromGenus)
    Sd=SymmetricGroup(d)
    genOfSubGroup=[]
    for i in mon.keys():
        genOfSubGroup.append(mon[i])
    for el in monFromGenus:
        genOfSubGroup.append(el)

    generatedSubGroup=Sd.subgroup(genOfSubGroup)
    #print("Orbit of 1 is:")
    #print(generatedSubGroup.orbit(1))

    listOfOrbits=[]
    for i in range(1,d+1):
        listOfOrbits.append(frozenset(generatedSubGroup.orbit(i)))
    listOfOrbits = list(dict.fromkeys(listOfOrbits))
    #print("list of orbits is:")
    #print(listOfOrbits)
    cardConComp=len(listOfOrbits)
    #assign to each connected component the local degree
    localDegree={}
    for comp in listOfOrbits:
        localDegree[comp]=len(comp)
    #ramInComp is a dictionary indexed by the connected components, which contains itsself ditionaries with indices the markings in the base curve and the ramification index as entry
    ramInComp={}
    
    for comp in listOfOrbits:
        ramInComp[comp]={}
    
        for i in inGraph.list_markings():
            ramInComp[comp][i]=[]
            

    for i in inGraph.list_markings():
        curRam=mon[i]
        
        #print("curRam is:")
        #print(curRam)
        for elemCycl in curRam:
            firstEntry=elemCycl.cycle_tuples()[0][0]
            #print("First entry is")
            #print(firstEntry)
            compOfFirstEntry = frozenset(generatedSubGroup.orbit(firstEntry))
            #print(ramInComp[compOfFirstEntry])
            ramInComp[compOfFirstEntry][i].append(len(elemCycl.cycle_tuples()[0]))
        #have to add missing ones
        
        for comp in listOfOrbits:
            onesToAdd=localDegree[comp]-sum(ramInComp[comp][i])
            ramInComp[comp][i]=ramInComp[comp][i]+[1]*onesToAdd
    #print("raminComp is:")
    #print(ramInComp)
    #print("localDegree is:")
    #print(localDegree)
    #now we will compute the genus of the top curves and store them in a dictionary:
    generaOfTop={}
    #alternative dictionary with indices as keys for the local degree:
    altLocalDegree={}
    counter = 0
    for comp in listOfOrbits:
        listRamForHur=list(ramInComp[comp].values())
        computedGenus=RiemannHurwitz(inGraph._genera[0],listRamForHur,localDegree[comp])
        if not computedGenus in ZZ:
            raise ValueError('we would get not integer degree, most likely does not make sense')
        #print(listOfOrbits)
        #print(computedGenus)
        #print(ramInComp)
        #print(mon)
        generaOfTop[comp]=int(computedGenus)
        altLocalDegree[counter]=localDegree[comp]
        counter+=1
    #print("generaOfTop Curve are:")
    #print(generaOfTop)
    #create list of markings markigsInTop, and dictionaries markingMap and markingRam with keys the markings and entries the image, resp. the ramification at this point
    markingsInTop=[]
    markingMap={}
    markingRam={}
    counter=1
    for comp in listOfOrbits:
        listRamPointInComp=[]
        for baseMarking in ramInComp[comp].keys():
            for i in ramInComp[comp][baseMarking]:
                listRamPointInComp.append(counter)
                markingMap[counter]=baseMarking
                markingRam[counter]=i 
                counter+=1


        markingsInTop.append(listRamPointInComp)
    #print("genera of top curve are:")
    #print(list(generaOfTop.values()))
    #print("stimmt datentyp?:")
    #print(type(list(generaOfTop.values())[0]))
    #print("markingsInTop are:")
    #print(markingsInTop)
    topGraph=StableGraph(list(generaOfTop.values()), markingsInTop,[])

    mapForVertices={}
    for i in range(0, len(topGraph._genera)):
        mapForVertices[i]=0
    #print('length of topGraph genera is:')
    #print(len(topGraph._genera))
    #print(topGraph)
    #print(inGraph)
    #print(mapForVertices)
    #print(markingRam)
    #print(markingMap)
    #print("local degree is")
    
    computedCover=AdmissibleCoverGraph(topGraph, inGraph,mapForVertices,markingMap, markingRam,altLocalDegree,d)


    

    return computedCover


def RiemannHurwitz(downgenus, ramifications, d, check=True):
    r"""
    Computes out of the genus of a source curve and a list of ramification and the degree genus of a possibly existing top curve
    """
    #Could check more here, but one should know how to use it...
    if check:
        for i in ramifications:
            if sum(i) != d:
                raise ValueError('Ramifications have to sum up to global degree')

    totalBranchOrder=sum([i-1 for i in elementUnion(ramifications)])

    return (totalBranchOrder+d*(2*downgenus-2)+2)/ZZ(2)

@lru_cache(maxsize=None)
def cached_monodromy_representation_hurwitz(downGenus,d,ramification,check=True):
    if check:
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not isinstance(downGenus, (int, Integer)):
            raise TypeError('downGenus has to be integer')
        if not isinstance(ramification, tuple):
            raise TypeError('ramification must be a tuple')
        for i in range(len(ramification)):
            if not isinstance(ramification[i],tuple):
                raise TypeError('all entrys of ramifications have to be tuples')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in range(len(ramification[i]))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')
    list_ram=[list(i) for i in ramification]
    monList= list(monodromy_representations(downGenus,d,list_ram, connected=False))
    if monList == []:
        return []
    else:
        #we want to reduce monDict by removing elements in same conjugacy class
        firstEntry=monList[0]
        #print(monList)
        cardConjDict={i: numOfConjugates(firstEntry[i],d) for i in range(2*downGenus, 2*downGenus+len(ramification))}
        if len(cardConjDict) > 0:
            bestToFix=max(cardConjDict.items(), key=operator.itemgetter(1))[0]
            monListNoConj=[mon for mon in monList if mon[bestToFix] == firstEntry[bestToFix]]
        else:
            monListNoConj=monList
        Sd=SymmetricGroup(d)
        # now we want to make sure, that we do not have elements with same orbit
        uniqueMon=[]
        uniqueOrbits=[]
        for mon in monListNoConj:
            generatedSubGroup=Sd.subgroup(mon)
            orbits={i:generatedSubGroup.orbit(i) for i in range(1,d+1)}
            if not orbits in uniqueOrbits:
                uniqueOrbits.append(orbits)
                uniqueMon.append(mon)

        
        return uniqueMon

def listSmoothCovers(inGraph, ramifications, d, unorderedDict = {}, check = True):
    r"""
    Takes as an input a smooth stabke graph and a dictionary of ramification profiles at each point and the degree. 
    Returns a list that contains all admissible graph covers up to relabeling the source curve with these properties.
    """
    startTime=time.time()

    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if len(inGraph._edges) > 1:
            raise ValueError('base graph has to be smooth')
        if not isinstance(ramifications, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramifications.keys()) == set(elementUnion(inGraph._legs)):
            raise ValueError('keys of ramification have to be the legs of inGraph')
        
        for i in ramifications.keys():
            if not isinstance(ramifications[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramifications[i][j], (int, Integer)) for j in list(range(0, len(ramifications[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramifications[i]) == d:
                raise ValueError('ramifications have to sum up to d')
    #Prepare use of 
    
    downGenus=inGraph._genera[0]
    ramList={}
    
    for i in list(ramifications.keys()):
        cur=[j for j in ramifications[i] if j != 1]
        ramList[i]=cur
        
    #get a list of monddromyrepresentations with the given profiles, from that we will create our cover graphs

    #print(downGenus)
    

    for i in ramifications.keys():
        ramifications[i].sort(reverse=True)

    #print("Time for everything before monodromy_representation_hurwitz: ", time.time()-startTime)
    #hurwitzTime=time.time()
    sortedRam=sorted(ramifications.values())
    preTupleRam=[tuple(i) for i in sortedRam]
    tupleRam=tuple(preTupleRam)
    posKey=(downGenus, d, tupleRam)

    unorderedMon=cached_monodromy_representation_hurwitz(posKey[0],posKey[1],posKey[2],check=True)


    #translate output into dictionary
    monDicts=[monDictFromList(inGraph,ramifications,mon) for mon in unorderedMon.copy()]


    listOfCovers=[]

    for mon in monDicts:
        if all(correctRam(mon[0][i], ramifications[i] ,d) for i in inGraph._legs[0]):
            #print('we do something')
            #time.sleep(0.3)
            listOfCovers.append(CreateSmoothCover(inGraph,d,mon[0],mon[1]))

    #cleanedCoverList=removeIsomorphicObjects(listOfCovers)
    #print("Time for everyting after monodromy_representation_hurwitz", time.time()-afterHurwitzTime)
    return listOfCovers


            


    uncompleteMon=listUncompMonRep(ramifications,d)

    if downGenus==0:
    #if genus is 0 check that product over all elements is 0 and take empty set as second entry
        completeMon=[]
        #print(completeMon)
        for mon in uncompleteMon:
        #    print(mon)
            curProd=SymmetricGroup(d)('')
            for i in mon.keys():
                curProd=mon[i]*curProd
            if curProd == SymmetricGroup(d)(''):
                completeMon.append(mon)

        listOfCovers=[]
        for l1 in completeMon:
            listOfCovers.append(CreateSmoothCover(inGraph,d, l1))

        return removeIsomorphicObjects(listOfCovers)
    else:
        #if genus is greater than one, everything is feasible and we just have to add all possible monodromies coming from the genus, so in general 2g-1 many ones
        completeMon=uncompleteMon
        Sd=SymmetricGroup(d).list()
        monFromGen=[]
        for el in Sd:
            monFromGen.append((el))
        #print("monFromGen after onelement is")
        #print(monFromGen)

        for i in range(2, 2*downGenus):
            monFromGen= monFromGen + list(itertools.combinations(Sd, i))
        listOfCovers=[]
        #print("monFromGen is")
        #print(monFromGen)
        for l1 in completeMon:
            for l2 in monFromGen:
                listOfCovers.append(CreateSmoothCover(inGraph,d,l1,l2))


    #Now we want to create a list that contains a list with entrys of the following form:
    #they are tuples, where the first one is a dictionary with keys the legs of inGraph and entries the group element of the monodromy representation at this point.
    #The second entry is a set of the other elements of the monodromy representation, which are not contained in the dictionary

#creates a dictionary by keeping the order from a list of mondromies over the markings
def monDictFromList(inGraph, ramifications, ramList):
    monDict={}
    neededKeys=inGraph._legs[0].copy()
    copRamList=ramList.copy()
    monFromGen=[]
    while len(copRamList)>0:
        toPlace=copRamList[0]
        canBeSet=False
        for j in neededKeys:
            if set(ramifications[j])==set([len(tup) for tup in toPlace.cycle_tuples(singletons=True)]):
                monDict[j]=toPlace
                neededKeys.remove(j)
                copRamList.remove(toPlace)
                canBeSet=True
                break
        if not canBeSet:
            #print(toPlace)
            #print(copRamList)
            monFromGen.append(toPlace)
            copRamList.remove(toPlace)
    #print('we have computed')
    #print(inGraph)
    #print(ramList)
    #print(ramifications)
    #print(monDict)
    #print(monFromGen)
    

    return (monDict,monFromGen)





def recMonFill(leftRamType, leftMon,d, curRep={}, listSolutions=[]):
    r"""
        a recursive method that finds all ways of fitting monodromies into a given base curve, so all monodromy representations over the base curve
        leftRamType is the dictionary of ramifications that are still to fill, leftMon has the monodromies that we can still use and curRep carries the current monodromy representation
        it ends, when there are no more monodromies to fill, so if leftRamType is empty. In this case it returns the dictionary with the monodromy representation and a list of the ununsed mondromies,
        which we wull need, as they correspond to the nontrivial path on the curve.
    """
    #print("Input is")
    #print(leftRamType)
    #print(leftMon)
    #print(curRep)
    if len(leftRamType)==0:
        listSolutions.append((curRep, leftMon))

    else:
        toFill = list(leftRamType.keys())[0]
        #print("This is tofill")
        #print(toFill)
        #print(leftMon)
        for j in list(range(0, len(leftMon))):
            if correctRam(leftMon[j], leftRamType[toFill],d):
                #print("leftMon in loop")
                #print(leftMon)
                newRamType=leftRamType.copy()
                del newRamType[toFill]
                newleftMon =leftMon.copy()
                del newleftMon[j]
                newCurRep=curRep.copy()
                #print("curDate")
                #print(newleftMon)
                #print(newRamType)
                #print(newCurRep)
                #print("j and leftmon are")
                #print(j)
                #print(leftMon)
                newCurRep[toFill]=leftMon[j]
                recMonFill(newRamType, newleftMon,d,newCurRep,listSolutions)
    return listSolutions




#Method that checks, if an element of S_d has the desired ramification Type
def correctRam(SdElement, ramType, d):

    elCycles=SdElement.cycle_tuples()
    
    cycleList=[len(i) for i in elCycles]


    for j in list(range(0, d-sum(cycleList))):
        cycleList.append(1)
    #print(cycleList)
    if collections.Counter(ramType) == collections.Counter(cycleList):
        return True
    return False

def listUncompMonRep(leftRamType,d,curRep={}, listSolutions=[]):
    r"""
        a recursive method that finds all ways of fitting monodromies into a given base curve, so all monodromy representations over the base curve in the following way
        Takes as an input the list of ramifications, the genus of the targetCurve and the degee of the map, and, possibly also an already existing monodromy representation
        Outputs a tuple, with the dictionary giving the mondromy over a marking. This does not include the elements coming from the fundamental group of the base curve, they have to be considered later
    """
    if len(leftRamType)==0:
        listSolutions.append(curRep)
    else:
        toFill= list(leftRamType.keys())[0]
        for g in SymmetricGroup(d).list():
            if correctRam(g, leftRamType[toFill],d):
                newRamType=leftRamType.copy()
                del newRamType[toFill]
                newCurRep=curRep.copy()
                newCurRep[toFill]=g
                listUncompMonRep(newRamType,d,newCurRep,listSolutions)
    return listSolutions


def listCoverIso(sourceCover, targetCover, check = True):
    r"""
        lists all isos between two given admissible covers 
    """
    if check:
        if not isinstance(sourceCover, AdmissibleCoverGraph) or\
           not isinstance(targetCover, AdmissibleCoverGraph):
            raise TypeError('source, target must be admissible covers')

    isoList=[]
    topIsos=stable_graph.GraphIsom(sourceCover._source, targetCover._source)
    targetIsos=stable_graph.GraphIsom(sourceCover._target, targetCover._target)

    for isoTop in topIsos:
        for isoDown in targetIsos:


            correctOnRam=all([sourceCover._ramification[l]==targetCover._ramification[isoTop[1][l]] for l in elementUnion(sourceCover._source._legs)])
            vertexCommute=all([isoDown[0][sourceCover._vertexMap[v]] == targetCover._vertexMap[isoTop[0][v]] for v in range(0, len(sourceCover._source._genera))])
            legCommute=all([isoDown[1][sourceCover._halfedgeMap[l]] == targetCover._halfedgeMap[isoTop[1][l]] for l in elementUnion(sourceCover._source._legs)])

            if correctOnRam and vertexCommute and legCommute:
                newIsoTop=stableGraphIso(sourceCover._source, targetCover._source, isoTop[0], isoTop[1])
                newIsoDown=stableGraphIso(sourceCover._target, targetCover._target, isoDown[0], isoDown[1])
                isoList.append(AdmissibleCoverIso(sourceCover, targetCover, newIsoTop, newIsoDown))

    return isoList 

#horrible complicated way to decide whether two covers are isomorphic or not, should be reviewed somewhen in future
def isCoverIsomorphic(sourceCover, targetCover, overId=False, check=True):
    if check:
        if not isinstance(sourceCover, AdmissibleCoverGraph) or\
           not isinstance(targetCover, AdmissibleCoverGraph):
            raise TypeError('source, target must be admissible covers')

    topIsos=stable_graph.GraphIsom(sourceCover._source, targetCover._source)
    targetIsos=stable_graph.GraphIsom(sourceCover._target, targetCover._target)
    if not overId:
        for isoTop in topIsos:
            for isoDown in targetIsos:


                correctOnRam=all([sourceCover._ramification[l]==targetCover._ramification[isoTop[1][l]] for l in elementUnion(sourceCover._source._legs)])
                vertexCommute=all([isoDown[0][sourceCover._vertexMap[v]] == targetCover._vertexMap[isoTop[0][v]] for v in range(0, len(sourceCover._source._genera))])
                legCommute=all([isoDown[1][sourceCover._halfedgeMap[l]] == targetCover._halfedgeMap[isoTop[1][l]] for l in elementUnion(sourceCover._source._legs)])

                if correctOnRam and vertexCommute and legCommute:
                    return True

        return False
    else:
        if not sourceCover._target == targetCover._target:
            return False
        for isoTop in topIsos:
            correctOnRam=all([sourceCover._ramification[l]==targetCover._ramification[isoTop[1][l]] for l in elementUnion(sourceCover._source._legs)])
            vertexOverId=all([sourceCover._vertexMap[v] == targetCover._vertexMap[isoTop[0][v]] for v in range(0, len(sourceCover._source._genera))])
            legOverId=all([sourceCover._halfedgeMap[l] == targetCover._halfedgeMap[isoTop[1][l]] for l in sourceCover._source.leglist()])

            if correctOnRam and vertexOverId and legOverId:
                return True

        return False

def removeIsomorphicObjects(coverList, canBeOptimized=True, overId = False ,check = True):
    r"""
        Takes a list of admissiblecovergraphs and removes isomorphic objects
    """
    if check:
        if not isinstance(coverList, list):
            raise TypeError('coverList has to be list')
        for i in range(0, len(coverList)):
            if not isinstance(coverList[i], AdmissibleCoverGraph):
                raise TypeError('entries of list has to be admissible cover graphs')

    if canBeOptimized and len(coverList) > 500 and not overId:
        #print('input passed to alternative function')
        return altRemoveIsomorphicObjects(coverList, check=False)
    uniqueCoverings=[] #list of isomorophsism types
    toBeConsidered=coverList.copy()
    #if len(coverList) > 500:
        #print('length of to Be Considered:')
        #print('removeIsomorphicObjects called with length ', len(toBeConsidered))
    while len(toBeConsidered) > 0:
        currentCover=toBeConsidered[0]

        if any([isCoverIsomorphic(currentCover,other, overId = overId, check =False) for other in uniqueCoverings]):
            toBeConsidered.remove(currentCover)
            #print('removed')
        else:
            uniqueCoverings.append(currentCover)
            toBeConsidered.remove(currentCover)
            #print('added')

    return uniqueCoverings

def isStructureIsomorphic(firstStructure, secondStructure, strongIso=False, check=True):
    #if check:
        #if not isinstance(firstStructure, almSurjAStruct):
        #    raise TypeError('first input has to be almost surjective A structure')
        #if not isinstance(firstStructure, almSurjAStruct):
        #    raise TypeError('first input has to be almost surjective A structure')

        #if strongIso is true, we want our the iso to be over Id and to strongly commute with the A-structure in the sense that it should be constant on the edges (even with the labeling)

    if not firstStructure._A == secondStructure._A:
        return False

    if not firstStructure._cov._source.is_isomorphic(secondStructure._cov._source):
        return False


    if not firstStructure._cov._target.is_isomorphic(secondStructure._cov._target):
        return False

    topIsos=stable_graph.GraphIsom(firstStructure._cov._source, secondStructure._cov._source)
    targetIsos=stable_graph.GraphIsom(firstStructure._cov._target, secondStructure._cov._target)
    #AIsos=stable_graph.GraphIsom(firstStructure._A, secondStructure._A)
    if not strongIso:
        #print('hoi')
        for isoTop in topIsos:
            AvertexCommute=all([secondStructure._dicv[isoTop[0][v]]==firstStructure._dicv[v] for v in range(0, len(firstStructure._cov._source._genera))])
            AlegCommute=all([isoTop[1][firstStructure._dicl[l]] == secondStructure._dicl[l] for l in elementUnion(firstStructure._A._legs)])
            if AvertexCommute and AlegCommute and not strongIso:
                for isoDown in targetIsos:

                    correctOnRam=all([firstStructure._cov._ramification[l]==secondStructure._cov._ramification[isoTop[1][l]] for l in elementUnion(firstStructure._cov._source._legs)])
                    vertexCommute=all([isoDown[0][firstStructure._cov._vertexMap[v]] == secondStructure._cov._vertexMap[isoTop[0][v]] for v in range(0, len(firstStructure._cov._source._genera))])
                    legCommute=all([isoDown[1][firstStructure._cov._halfedgeMap[l]] == secondStructure._cov._halfedgeMap[isoTop[1][l]] for l in elementUnion(firstStructure._cov._source._legs)])

                    if correctOnRam and vertexCommute and legCommute:
                        return True
    else:

        edgeImOfA = [] #edges in the image of firstAstruct
        for (i,j) in firstStructure._A._edges:
            if (firstStructure._dicl[i], firstStructure._dicl[j]) in firstStructure._cov._source._edges:
                edgeImOfA.append((firstStructure._dicl[i], firstStructure._dicl[j]))
            elif (firstStructure._dicl[j], firstStructure._dicl[i]) in firstStructure._cov._source._edges:
                edgeImOfA.append((firstStructure._dicl[j], firstStructure._dicl[i]))
            else:
                raise ValueError('sth wrong here')

        for iso in topIsos:
            correctOnRam=all([firstStructure._cov._ramification[l]==secondStructure._cov._ramification[iso[1][l]] for l in elementUnion(firstStructure._cov._source._legs)])
            #vertexOverId=all([firstStructure._cov._vertexMap[v] == secondStructure._cov._vertexMap[iso[0][v]] for v in range(0, len(firstStructure._cov._source._genera))])
            #legOverId=all([firstStructure._cov._halfedgeMap[l] == secondStructure._cov._halfedgeMap[iso[1][l]] for l in elementUnion(firstStructure._cov._source._legs)])
            AvertexCommute=all([secondStructure._dicv[iso[0][v]]==firstStructure._dicv[v] for v in range(0, len(firstStructure._cov._source._genera))])
            AlegCommute=all([iso[1][firstStructure._dicl[l]] == secondStructure._dicl[l] for l in elementUnion(firstStructure._A._legs)])
            for isoDown in targetIsos:    
                vertexCommute=all([isoDown[0][firstStructure._cov._vertexMap[v]] == secondStructure._cov._vertexMap[iso[0][v]] for v in range(0, len(firstStructure._cov._source._genera))])
                legCommute=all([isoDown[1][firstStructure._cov._halfedgeMap[l]] == secondStructure._cov._halfedgeMap[iso[1][l]] for l in elementUnion(firstStructure._cov._source._legs)])
            
                if AvertexCommute and AlegCommute and correctOnRam and vertexCommute and legCommute:
                    #print(iso)
                    return True 
        else: 
            return False

def removeIsomorphicAStruct(structList, strongIso=False, check=True):
    if check:
        if not isinstance(structList, list):
            raise TypeError('coverList has to be list')
    #    for i in range(0, len(structList)):
    #        if not isinstance(structList[i], almSurjAStruct):
    #            raise TypeError('entries of list has to be almost surjective A structures')

    uniqueStruct=[] #list of isomorophsism types
    toBeConsidered=structList

    while len(toBeConsidered) > 0:
        #print('length of to Be Considered:')
        #print(len(toBeConsidered))
        currentStruct=toBeConsidered[0]
        if any([isStructureIsomorphic(currentStruct,other, strongIso=strongIso) for other in uniqueStruct]):
            toBeConsidered.remove(currentStruct)
            #print('removed')
        else:
            uniqueStruct.append(currentStruct)
            toBeConsidered.remove(currentStruct)
            #print('added')

    return uniqueStruct

#takes as an input an admissible cover graph and glues the two given points in the base curve
#returns a list of the corresponding admissible covers
def degenerateNonSeperating(inCover, e1, e2, check=True):
    if check:
        if not e1 in inCover._target.list_markings() or\
           not e2 in inCover._target.list_markings():
               raise ValueError('e1, e2 have to be markings of ground curve')

        preImRame1=[inCover._ramification[i] for i in inCover._source.list_markings() if inCover._halfedgeMap[i]==e1]
        preImRame2=[inCover._ramification[i] for i in inCover._source.list_markings() if inCover._halfedgeMap[i]==e2]

        if not collections.Counter(preImRame1) == collections.Counter(preImRame2):
            raise ValueError('e1, e2 do not have the same ramification over them')

    ramPointsOve1={l:inCover._ramification[l] for l in elementUnion(inCover._source._legs) if inCover._halfedgeMap[l]==e1}
    ramPointsOve2={l:inCover._ramification[l] for l in elementUnion(inCover._source._legs) if inCover._halfedgeMap[l]==e2}
    #now compute all ways how over the preimages can be glued
    gluings=possibleGluings(ramPointsOve1, ramPointsOve2)
    #now glue in all feasible ways, note that the targetGraph always is the same
    newTargetGraph=StableGraph(inCover._target._genera, inCover._target._legs, inCover._target._edges + [(e1,e2)])
    gluedCovers=[]
    for glu in gluings:
        gluedSource=StableGraph(inCover._source._genera, inCover._source._legs, inCover._source._edges + glu)
        gluedCover=AdmissibleCoverGraph(gluedSource, newTargetGraph, inCover._vertexMap, inCover._halfedgeMap, inCover._ramification, inCover._degree, inCover._globalDegree)
        gluedCovers.append(gluedCover)
    return gluedCovers

#degenerate in a seperating way is harder, as we might have to rename the indices, so we introduce a method that does this for us.
#It takes as an input two admissible cover graphs, a marking l1 of the first one and a marking l2 of the second and list that tells how to glue on the preimages.
def glueCover(inCover1, inCover2, e1, e2, topGluing, check=True):
    if check: 
        if not isinstance(inCover1, AdmissibleCoverGraph) or\
           not isinstance(inCover2, AdmissibleCoverGraph):
               raise TypeError('inputs must be admissible cover graphs')

        if not inCover1._globalDegree == inCover2._globalDegree:
            raise ValueError('covers have to have same degree')

        if not e1 in inCover1._target.list_markings() or\
           not e2 in inCover2._target.list_markings():
               raise ValueError('e1, e2 have to be markings of inCover1 resp. inCover2')

        for pair in topGluing:
            if not isinstance(pair, tuple):
                raise ValueError('topGluing must be list of pairs')

        preIme1=inCover1.preImMarking(e1)
        preIme2=inCover2.preImMarking(e2)
        leftGluing=[pair[0] for pair in topGluing]
        rightGluing=[pair[1] for pair in topGluing]

        if not collections.Counter(preIme1) == collections.Counter(leftGluing) or\
           not collections.Counter(preIme2) == collections.Counter(rightGluing):
               raise ValueError('left side of topGluing resp. right side has to consist of the preimage of e1 resp. e2')
    #introduce shifts to make the legs of the covers disjoint
    targetLegShift=max(elementUnion(inCover1._target._legs),default=0)
    sourceLegShift=max(elementUnion(inCover1._source._legs),default=0)
    targetVertexShift=len(inCover1._target._genera)
    sourceVertexShift=len(inCover1._source._genera)

    newSourceGenera= inCover1._source._genera + inCover2._source._genera
    newTargetGenera= inCover1._target._genera + inCover2._target._genera

    shiftedSourceLegs=[]
    for legList in inCover2._source._legs:
        shiftedLegs=[i+sourceLegShift for i in legList]
        shiftedSourceLegs.append(shiftedLegs)
    newSourceLegs=inCover1._source._legs + shiftedSourceLegs

    shiftedTargetLegs=[]
    for legList in inCover2._target._legs:
        shiftedLegs=[i+targetLegShift for i in legList]
        shiftedTargetLegs.append(shiftedLegs)
    newTargetLegs=inCover1._target._legs + shiftedTargetLegs

    shiftedTargetEdgesFromSecondCover=[]
    for (i,j) in inCover2._target._edges:
        shiftedTargetEdgesFromSecondCover.append((i+targetLegShift, j+targetLegShift))
    shiftedTargetEdgesFromGluing = [(e1, e2+ targetLegShift)]

    newTargetGraph=StableGraph(newTargetGenera, newTargetLegs, inCover1._target._edges + shiftedTargetEdgesFromSecondCover + shiftedTargetEdgesFromGluing)

    shiftedSourceEdgesFromSecondCover=[]
    for (i,j) in inCover2._source._edges:
        shiftedSourceEdgesFromSecondCover.append((i+sourceLegShift, j+sourceLegShift))
    shiftedSourceEdgesFromGluing = [(i,j+sourceLegShift) for (i,j) in topGluing]

    newSourceGraph=StableGraph(newSourceGenera, newSourceLegs, inCover1._source._edges + shiftedSourceEdgesFromSecondCover + shiftedSourceEdgesFromGluing)

    newVertexMap=inCover1._vertexMap.copy()
    for i in inCover2._vertexMap.keys():
        newVertexMap[i + sourceVertexShift]=inCover2._vertexMap[i]+targetVertexShift

    newHalfEdgeMap=inCover1._halfedgeMap.copy()
    for i in elementUnion(inCover2._source._legs):
        newHalfEdgeMap[i+sourceLegShift]=inCover2._halfedgeMap[i]+targetLegShift

    newRamification=inCover1._ramification.copy()
    for i in elementUnion(inCover2._source._legs):
        newRamification[i +sourceLegShift]=inCover2._ramification[i]

    newDegree=inCover1._degree.copy()
    for i in range(0, len(inCover2._source._genera)):
        newDegree[i+sourceVertexShift]=inCover2._degree[i]

    #print(newSourceGraph)
    #print(newTargetGraph)
    #print(newVertexMap)
    #print(newDegree)

    return AdmissibleCoverGraph(newSourceGraph, newTargetGraph, newVertexMap, newHalfEdgeMap, newRamification, newDegree, inCover1._globalDegree)

#with this we can also consider the gluing over a seperating node
def degenerateSeperating(inCover1, inCover2, e1,e2,check=True):
    if check:
        if not e1 in inCover1._target.list_markings() or\
           not e2 in inCover2._target.list_markings():
               raise ValueError('e1, e2 have to be markings of inCover1 resp. inCover2')

        preImRame1=[inCover1._ramification[i] for i in inCover1._source.list_markings() if inCover1._halfedgeMap[i]==e1]
        preImRame2=[inCover2._ramification[i] for i in inCover2._source.list_markings() if inCover2._halfedgeMap[i]==e2]

        if not collections.Counter(preImRame1) == collections.Counter(preImRame2):
            raise ValueError('e1, e2 do not have the same ramification over them')

    ramPointsOve1={l:inCover1._ramification[l] for l in elementUnion(inCover1._source._legs) if inCover1._halfedgeMap[l]==e1}
    ramPointsOve2={l:inCover2._ramification[l] for l in elementUnion(inCover2._source._legs) if inCover2._halfedgeMap[l]==e2}

    gluings=possibleGluings(ramPointsOve1, ramPointsOve2)

    gluedCovers= []

    for glu in gluings:
        gluedCovers.append(glueCover(inCover1, inCover2, e1, e2, glu))

    return gluedCovers


def listOneNonSeperating(inGraph, ramification, d, connected=False, check=True):
    r"""
    Takes as input a stable graph with one non-seperating edge, a dictionary with the ramification at each leg, a degree and says if the covers should be connected
    returns a list of all coverings with inGraph as target and given ramification
    """

    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if len(inGraph._edges) != 1 or \
           len(inGraph._genera) >1:
            raise ValueError('base graph has to have one seperating edge')
        if not isinstance(ramification, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramification.keys()) == set(elementUnion(inGraph._legs)):
            raise ValueError('keys of ramification have to be the legs of inGraph')
        
        for i in ramification.keys():
            if not isinstance(ramification[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')

    #if over the edge we have different ramification behavior, such a cover cannot exist
    for (i,j) in inGraph._edges:
        if collections.Counter(ramification[i]) != collections.Counter(ramification[j]):
            return []

    normalisedGraph=StableGraph(inGraph._genera, inGraph._legs, [])
    normalisedCovers=listSmoothCovers(normalisedGraph, ramification, d)


    covers=[]

    for cov in normalisedCovers:
        covers= covers + degenerateNonSeperating(cov,inGraph._edges[0][0], inGraph._edges[0][1])

    if connected:
        covers =[cov for cov in covers if cov.isConnected()]

    return removeIsomorphicObjects(covers)

#this does 

def listOneSeperating(inGraph, ramification, d, connected=False, check=True):
    r"""
    Takes as input a stable graph with one non-seperating edge, a dictionary with the ramification at each leg, a degree and says if the covers should be connected
    returns a list of all coverings with inGraph as target and given ramification
    """
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if len(inGraph._edges) != 1 or \
           len(inGraph._genera) !=2:
            raise ValueError('base graph has to have one seperating edge')
        if not isinstance(ramification, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramification.keys()) == set(elementUnion(inGraph._legs)):
            raise ValueError('keys of ramification have to be the legs of inGraph')
        
        for i in ramification.keys():
            if not isinstance(ramification[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')


    firstBaseComponent= StableGraph([inGraph._genera[0]], [inGraph._legs[0]], [])
    secondBaseComponent=StableGraph([inGraph._genera[1]], [inGraph._legs[1]], [])

    ramRestrFirst= {i: ramification[i] for i in inGraph._legs[0]}
    ramRestrSecond={i : ramification[i] for i in inGraph._legs[1]}

    firstCovers= listSmoothCovers(firstBaseComponent, ramRestrFirst, d)
    secondCovers = listSmoothCovers(secondBaseComponent, ramRestrSecond, d)

    covers=[]

    for cov1 in firstCovers:
        for cov2 in secondCovers:
            covers = covers +degenerateSeperating(cov1, cov2, inGraph._edges[0][0], inGraph._edges[0][1])

    if connected:
        covers =[cov for cov in covers if cov.isConnected()]

    return removeIsomorphicObjects(covers)




def degenerateOneEdgeWithRam(inGraph, ramification,d, connected=False, check=True):
    r"""
    Lists all possible covers over a graph with one edge and fixed ramification over markings and edges
    """
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if len(inGraph._edges) != 1 or \
              len(inGraph._genera) >2:
            raise ValueError('base graph has to have one edge and must be connected')
        if not isinstance(ramification, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramification.keys()) == set(elementUnion(inGraph._legs)):
            raise ValueError('keys of ramification have to be the legs of inGraph')
    
        for i in ramification.keys():
            if not isinstance(ramification[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')

    if len(inGraph._genera) == 1:
        return listOneNonSeperating(inGraph, ramification,d,connected)
    else:
        return listOneSeperating(inGraph, ramification,d,connected)

#a routine, that lists all possible ramifications, without checking if they exist.
def posRams(inGraph,d):
    parts=Partitions(d).list()
    markings=inGraph.list_markings()
    edges=inGraph._edges
    #print(product(parts,repeat=len(markings)))
    markingMap=[list(zip(markings, ram)) for ram in list(itertools.product(parts,repeat=len(markings)))]
    edgeMap=[list(zip(edges,ram)) for ram in list(itertools.product(parts, repeat=len(edges)))]
    #print(markingMap)
    #print(edgeMap)
    possibleRams=[]
    
    if len(inGraph._edges)>0:
        #print("first is called")
        for m in markingMap:
            for e in edgeMap:
                d={}
                for i in range(len(m)):
                    d[m[i][0]]=list(m[i][1])
                for j in range(len(e)):
                    d[e[j][0][0]]=list(e[j][1])
                    d[e[j][0][1]]=list(e[j][1])
                possibleRams.append(d)
        #print(edgeMap)
        return possibleRams
    else:
        for m in markingMap:
            d={}
            for i in range(len(m)):
                d[m[i][0]]=list(m[i][1])
            possibleRams.append(d)
        return possibleRams

#computes a list of all admissible covers of inGraph of degree d if inGraph has exactly one edge
def allGraphCoverings(inGraph, d, connected=False, check=True):
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if len(inGraph._edges) != 1 or \
              len(inGraph._genera) >2:
            raise ValueError('base graph has to have one edge and must be connected')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')

    ramifications=posRams(inGraph,d)
    coverList=[]
    for ram in ramifications:
        coverList=coverList+degenerateOneEdgeWithRam(inGraph,ram,d,connected)
    return removeIsomorphicObjects(coverList)

def covOverGraphMarkRam(inGraph, ramification, d, connected=False, topGenus=-1, check=True, remove=False, overId=False):
    r"""
    Lists all covers over a fixed graph with given ramification over its markings of degree d, which describe a nonempty stratum.

    INPUT:

    inGraph: a stable graph
    ramification: a dictionary storing the ramification with markings as keys and lists as values
    d: an integer for the degree
    connected: boolean checking whether source is connected
    topGenus: an integer, genus of the curve
    check: boolean checking whether input makes sense
    remove: boolean whether to remove isomorphic covers
    overId: boolean whether to consider isomorphisms allowing non trivial auto of target

    EXAMPLES::

        sage: from admcycles.hurwitz.admcover import *
        sage: gamma=StableGraph([0,1],[[1,2,4],[3,5]],[(2,3),(4,5)])
        sage: dic={1:[3]}
        sage: covOverGraphMarkRam(gamma,dic,3) 
        [source curve is: [1, 3] [[1, 2, 4], [3, 5]] [(2, 3), (4, 5)]
         target curve is: [0, 1] [[1, 2, 4], [3, 5]] [(2, 3), (4, 5)]
         map on vertices is: {0: 0, 1: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 5}
         ramification on markings is: {1: 3, 2: 3, 3: 3, 4: 3, 5: 3}
         degree on each vertex is: {0: 3, 1: 3}
         global degree is: 3
         ,
         source curve is: [0, 2] [[1, 2, 4, 6, 8], [3, 5, 7, 9]] [(2, 3), (4, 5), (6, 7), (8, 9)]
         target curve is: [0, 1] [[1, 2, 4], [3, 5]] [(2, 3), (4, 5)]
         map on vertices is: {0: 0, 1: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 4, 7: 5, 8: 4, 9: 5}
         ramification on markings is: {1: 3, 2: 3, 3: 3, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1, 9: 1}
         degree on each vertex is: {0: 3, 1: 3}
         global degree is: 3
         ,
         source curve is: [0, 1, 2] [[1, 2, 4, 6, 8], [5, 9], [3, 7]] [(2, 3), (4, 5), (6, 7), (8, 9)]
         target curve is: [0, 1] [[1, 2, 4], [3, 5]] [(2, 3), (4, 5)]
         map on vertices is: {0: 0, 1: 1, 2: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 2, 5: 3, 6: 4, 7: 5, 8: 4, 9: 5}
         ramification on markings is: {1: 3, 2: 2, 3: 2, 4: 1, 5: 1, 6: 2, 7: 2, 8: 1, 9: 1}
         degree on each vertex is: {0: 3, 1: 1, 2: 2}
         global degree is: 3
         ,
         source curve is: [0, 2] [[1, 2, 4, 6, 8], [3, 5, 7, 9]] [(2, 3), (4, 5), (6, 7), (8, 9)]
         target curve is: [0, 1] [[1, 2, 4], [3, 5]] [(2, 3), (4, 5)]
         map on vertices is: {0: 0, 1: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 2, 5: 3, 6: 4, 7: 5, 8: 4, 9: 5}
         ramification on markings is: {1: 3, 2: 1, 3: 1, 4: 2, 5: 2, 6: 1, 7: 1, 8: 2, 9: 2}
         degree on each vertex is: {0: 3, 1: 3}
         global degree is: 3
         ]

    TESTS::

        sage: from admcycles.hurwitz.admcover import *      
        sage: gamma=StableGraph([1],[[1,2]],[(1,2)])
        sage: covOverGraphMarkRam(gamma,{},2)                                                                                                                                                                                  
        [source curve is: [2] [[1, 2]] [(1, 2)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2}
         ramification on markings is: {1: 2, 2: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [1, 1] [[1, 2], [3, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0, 1: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 1, 1: 1}
         global degree is: 2
         ,
         source curve is: [1, 1] [[2, 3], [1, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0, 1: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 1, 1: 1}
         global degree is: 2
         ,
         source curve is: [1] [[1, 2, 3, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ]
    """
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if not isinstance(ramification, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramification.keys()) == set(elementUnion([inGraph.list_markings(i) for i in range(0, len(inGraph._genera))])):
            raise ValueError('keys of ramification have to be the markings of inGraph')
        if not isinstance(topGenus, (int, Integer)):
            raise TypeError('genus of top curve has to be integer')
        
        for i in ramification.keys():
            if not isinstance(ramification[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')
    partition=Partitions(d).list()
    ramOverEdge=list(itertools.product(partition, repeat=len(inGraph._edges)))
    #print(ramOverEdge)

    #print(len(ramOverEdge))
    
    covList=[]
    for edgeRam in ramOverEdge:
        cureRam=ramification.copy()
        for e in range(0, len(inGraph._edges)):
            cureRam[inGraph._edges[e][0]]=list(edgeRam[e])
            cureRam[inGraph._edges[e][1]]=list(edgeRam[e])
        newCovers=covOverGraphAllRam(inGraph.copy(),cureRam,d, overId=overId)
        #print(cureRam)
        #input('this is cureRam')
        covList=covList+newCovers
    
        #if cureRam == ramLargeTest and inGraph == G41 and d==3:
            #print('curRam is:')
            #print(cureRam)
            #print(covList)
            #time.sleep(1000)
            #print('alternative:')

            #print(covOverGraphAllRam(inGraph,cureRam,3))
            #print('we have computed:')
            #print(covOverGraphAllRam(inGraph,ramLargeTest,d))
            #if list(cureRam.keys()) != list(ramLargeTest.keys()):
            #    print('key order not the same')
                #time.sleep(100)
            
            #time.sleep(100)

        
        #print(covList)
    #print('covList is:')
    #print(covList)
    newCovList=covList.copy()

    if connected:
        newCovList=[cov for cov in covList if cov.isConnected()].copy()
        covList=newCovList.copy()
    
    if topGenus !=-1:
        newCovList=[cov for cov in covList if cov._source.g()==topGenus].copy()

    normalisedCoverings=[cov.canonical_label() for cov in newCovList]

    #print('newCovList is:')
    #print(newCovList)

    #print('normalisedCoverings are:')
    #print(normalisedCoverings)

    #print(len(newCovList))
    #print(len(normalisedCoverings))

    #if len(removeIsomorphicObjects(normalisedCoverings.copy())) != len(removeIsomorphicObjects(newCovList.copy())):
    #    raise ValueError('serious problem with theory')

    #print('normalisedCoverings are:')
    #print(normalisedCoverings)
    #permutedList=[]
    #for cov in normalisedCoverings:
    #    permutedList=permutedList+cov.orderWell()
    cleanedList=removeIsomorphicObjects(normalisedCoverings, overId = overId)
    permutedList=[]
    for cov in cleanedList:
        permutedList = permutedList + cov.fibre_relabeling()
    #print(permutedList)
    #input('this is permuted list')
    return removeIsomorphicObjects(permutedList, overId = overId)







#takes as input a base graph, ramification over it also on edges and returns all possible cover of these graph with this ramification
def covOverGraphAllRam(inGraph, ramification,d, overId = False, check=True):
    if check:
            if not isinstance(inGraph, StableGraph):
                raise TypeError('inGraph has to be a stable Graph')
            if not isinstance(ramification, dict):
                raise TypeError('ramification has to be a dictionary')
            if not isinstance(d, (int, Integer)):
                raise TypeError('degree has to be integer')
            if not set(ramification.keys()) == set(elementUnion(inGraph._legs)):
                raise ValueError('keys of ramification have to be the legs of inGraph')
        
            for i in ramification.keys():
                if not isinstance(ramification[i],list):
                    raise TypeError('all entrys of ramifications have to be lists')
                if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                    raise TypeError('all entrys of ramification have to be lists of integers')
                if not sum(ramification[i]) == d:
                    raise ValueError('ramifications have to sum up to d')

            

    for (i,j) in inGraph._edges:
        if collections.Counter(ramification[i]) != collections.Counter(ramification[j]):
            return []

    targetComp=[]
    ramComp=[]
    smoothList=[]
    for i in range(0,len(inGraph._genera)):
        targetComp.append(StableGraph([inGraph._genera[i]], [inGraph._legs[i]],[]))
        compRam={}
        for j in ramification.keys():
            if inGraph.vertex(j)==i:
                compRam[j]=ramification[j]
        ramComp.append(compRam)
        #print('smooth cover')
        #print(targetComp[i])
        #print(ramComp[i])
        #print(listSmoothCovers(targetComp[i], ramComp[i],d))
        #time.sleep(10)
        smoothList.append(listSmoothCovers(targetComp[i], ramComp[i],d))
    covList=[]
    #print('smoothList is')
    #print(smoothList)
    #time.sleep(1000)
    allCombOfCov=list(itertools.product(*smoothList))
    for combOfCov in allCombOfCov:
        allGluings={}
        for (i,j) in inGraph._edges:
            vOfI=inGraph.vertex(i)
            vOfJ=inGraph.vertex(j)
            ramPointsOvI={l:combOfCov[vOfI]._ramification[l] for l in elementUnion(combOfCov[vOfI]._source._legs) if combOfCov[vOfI]._halfedgeMap[l]==i}
            ramPointsOvJ={l:combOfCov[vOfJ]._ramification[l] for l in elementUnion(combOfCov[vOfJ]._source._legs) if combOfCov[vOfJ]._halfedgeMap[l]==j}
            gluIJ=possibleGluings(ramPointsOvI, ramPointsOvJ)
            #print((i,j))
            #print('glueIJ is:')
            #print(gluIJ)
            #time.sleep(1)
            allGluings[(i,j)]=[]
            for el in gluIJ:
                allGluings[(i,j)].append(((i,j),el))
        #print('allGluings is:')
        #print(allGluings)
        #time.sleep(1)
        listGluings=[]
        prodGluings=list(itertools.product(*allGluings.values()))
        #print('prodGluings is:')
        #print(prodGluings)
        #time.sleep(1)
        for pro in prodGluings:
            curGlu={}
            for i in range(0,len(pro)):
                curGlu[pro[i][0]]=pro[i][1]
            listGluings.append(curGlu)
        for glu in listGluings:
        #    print('Hello')
            #time.sleep(100)
            #print(combOfCov)
            covList.append(glueCoversWithDict(inGraph,list(combOfCov),glu))
    return removeIsomorphicObjects(covList, overId=overId)


def codimOneBoundAdm(g,n,d, connected=False):
    r"""
    returns all boundary strate of Admghndl describing non-empty boundary starta of codimension one
    """
    targetGraphs=admcycles.list_strata(g,n,1)
    coverList=[]
    for tar in targetGraphs:
        coverList=coverList+allGraphCoverings(tar,d,connected)
    return removeIsomorphicObjects(coverList)

def glueCoversWithDict(inGraph, smoothCovers, glueDict, check = True):
    r"""
    computes the admissible covers of inGraph that is constructed by gluing together
    the components of smoothCovers according to glue dict
    """
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if not isinstance(smoothCovers,list):
            raise TypeError('smoothCovers must be a list of covers')
        if not isinstance(glueDict, dict):
            raise TypeError('ramification has to be a dictionary')
        if not len(inGraph._genera) == len(smoothCovers):
            raise ValueError('inGraph has to have as many components as smoothCovers')
        for i in range(0,len(inGraph._genera)):
            inGraphComp=StableGraph([inGraph._genera[i]], [inGraph._legs[i]],[])
            if inGraphComp != smoothCovers[i]._target:
                #print(i)
                raise ValueError('ith element of smoothCovers has to cover i th vertex of inGraph')
        if not all(cov._globalDegree == smoothCovers[0]._globalDegree for cov in smoothCovers):
            raise ValueError('all covers have to have the same degree')
        if not set(inGraph._edges) == set(glueDict.keys()):
            raise ValueError('edges of inGraph have to be keys of glueDict')
        for (i,j) in glueDict.keys():
            if not isinstance(glueDict[(i,j)], list):
                raise ValueError('values of glueDict have to be lists')
            for p in glueDict[(i,j)]:
                if not isinstance(p, tuple) or len(p) != 2:
                    raise ValueError('values of glueDict have to be possible edges')
                if not smoothCovers[inGraph.vertex(i)]._ramification[p[0]]==smoothCovers[inGraph.vertex(j)]._ramification[p[1]]:
                    raise ValueError('we need same ramification at each edge that we want to introduce')
            degOverI=sum([smoothCovers[inGraph.vertex(i)]._ramification[x] for x in smoothCovers[inGraph.vertex(i)]._source.list_markings() if smoothCovers[inGraph.vertex(i)]._halfedgeMap[x]==i])
            degOverJ=sum([smoothCovers[inGraph.vertex(j)]._ramification[x] for x in smoothCovers[inGraph.vertex(j)]._source.list_markings() if smoothCovers[inGraph.vertex(j)]._halfedgeMap[x]==j])

            if degOverI != smoothCovers[0]._globalDegree:
                raise ValueError('degree over i not correct')
            if degOverJ != smoothCovers[0]._globalDegree:
                #print(j)
                #print(degOverJ)
                raise ValueError('degree over j not correct')
    #we introduce shifts for the level of vertices and halfedges
    vertexShift=[0]
    halfedgeShift=[0]
    for i in range(1,len(smoothCovers)):
        vertexShift.append(vertexShift[i-1]+len(smoothCovers[i-1]._source._genera))
        halfedgeShift.append(halfedgeShift[i-1]+max(elementUnion(smoothCovers[i-1]._source._legs),default=0))
    #print(vertexShift)
    #print(halfedgeShift)

    globalSourceVertices=[]
    globalSourceHalfedges=[]
    globalSourceEdges=[]
    globalVertexMap={} 
    globalHalfedgeMap={}
    globalRamification={}
    newDegree={}
    for i in range(0,len(smoothCovers)):
        globalSourceVertices=globalSourceVertices+smoothCovers[i]._source._genera
        shiftedHalfedges=[]
        for h in smoothCovers[i]._source._legs:
            shiftedHalfedges.append([j + halfedgeShift[i] for j in h])
        globalSourceHalfedges=globalSourceHalfedges+shiftedHalfedges
        for v in range(0,len(smoothCovers[i]._source._genera)):
            globalVertexMap[v+vertexShift[i]]=smoothCovers[i]._vertexMap[v]+i
            newDegree[v+vertexShift[i]]=smoothCovers[i]._degree[v]
        for m in elementUnion(smoothCovers[i]._source._legs):
            globalHalfedgeMap[m+halfedgeShift[i]]=smoothCovers[i]._halfedgeMap[m]
            globalRamification[m+halfedgeShift[i]]=smoothCovers[i]._ramification[m]
    for (i,j) in glueDict.keys():
        vOfI=inGraph.vertex(i)
        vOfJ=inGraph.vertex(j)
        for (x,y) in glueDict[(i,j)]:
            globalSourceEdges.append((x+halfedgeShift[vOfI],y+halfedgeShift[vOfJ]))

    globalSource=StableGraph(globalSourceVertices,globalSourceHalfedges,globalSourceEdges)
    #print(globalSource)
    #print(inGraph)
    #print(globalVertexMap)
    #print(globalHalfedgeMap)
    #print(globalRamification)
    #print(newDegree)
    return AdmissibleCoverGraph(globalSource,inGraph,globalVertexMap,globalHalfedgeMap,globalRamification,newDegree,smoothCovers[0]._globalDegree)


def codimOneBoundAdmRam(g,n,ram,d,h=-1,connected=True,check=True):
    r"""
    computes all non-empty boundary strata of Admhgndl of codimension one.
    """
    if check:
        if not isinstance(g, (int, Integer)):
            raise TypeError('genus g has to be integer')
        if not isinstance(ram, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not (isinstance(h, (int, Integer)) or h ==-1):
            raise TypeError('genus h has to be integer or undefined (-1)')
        if not set(ram.keys()) == set(range(1,n+1)):
            raise TypeError('keys of ram have to be 1,...,n')

        for i in ram.keys():
            if not isinstance(ram[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ram[i]) == d:
                raise ValueError('ramifications have to sum up to d')

    targetGraphs=admcycles.list_strata(g,n,1)
    coverList=[]
    for edgeRam in Partitions(d).list():
        curRam=ram.copy()
        curRam[n+1]=list(edgeRam)
        curRam[n+2]=list(edgeRam)
        for tar in targetGraphs:
            #print('call degenerateOneEdgeWithRam')
            coverList=coverList+degenerateOneEdgeWithRam(tar, curRam ,d, connected, check=True)
            #print('done')

    if h != -1:
        coverList =[cov for cov in coverList if cov._source.g()==h]

    return removeIsomorphicObjects(coverList)

def glueInCover(largeGraphCover, smallGraphCover,sourceDict, targetDict,v,check=True):
    r"""
    takes as an input an admissible cover graph called largeGraphCover a vertex and another admissible cover graph called smallGraphCover that is glued in, 
    the gluing is described on the level of the source curve by sourceDict and on the level of the target curve by targetDict
    the keys of targetDict are those legs, that belong to an edge of largeGraphCover that end in v
    """
    if check == True:
        if not isinstance(largeGraphCover, AdmissibleCoverGraph):
            raise TypeError('largeGraphCover must be AdmissibleCoverGraph')
        if not isinstance(smallGraphCover, AdmissibleCoverGraph):
            raise TypeError('smallGraphCover must be AdmissibleCoverGraph')
        if not v in range(0, len(largeGraphCover._target._genera)):
            raise TypeError('v has to be vertex of down curve')
        if not isinstance(sourceDict, dict):
            raise TypeError('sourceDict has to be a dictionary')
        if not isinstance(targetDict, dict):
            raise TypeError('targetDict has to be dictionary')

        halfEdgesKeysSource=[i for (i,j) in largeGraphCover._source._edges if largeGraphCover._halfedgeMap[j] in largeGraphCover._target._legs[v]]+[j for (i,j) in largeGraphCover._source._edges if largeGraphCover._halfedgeMap[i] in largeGraphCover._target._legs[v]]
        halfEdgesKeysTarget=[i for (i,j) in largeGraphCover._target._edges if j in largeGraphCover._target._legs[v]]+[j for (i,j) in largeGraphCover._target._edges if i in largeGraphCover._target._legs[v]]

        if not set(sourceDict.keys())== set(halfEdgesKeysSource):
            raise ValueError('gluing not well-defined')
        if not set(targetDict.keys())== set(halfEdgesKeysTarget):
            raise ValueError('gluing not well-defined')

        if not all([i in smallGraphCover._source.list_markings() for i in sourceDict.values()]):
            raise ValueError('gluing on source not well defined')
        if not all([i in smallGraphCover._target.list_markings() for i in targetDict.values()]):
            raise ValueError('gluing on target not well defined')

        for i in sourceDict.keys():
            if not largeGraphCover._ramification[i] == smallGraphCover._ramification[sourceDict[i]]:
                raise ValueError('gluing not possible because ramification different')
    # at first we relabel everything, so the legs of largeGraphCover and smallGraphCover are disjoint, we write smallGraphCover in the first position, so then we do not need to change it at all
    targetLegShift=max(elementUnion(smallGraphCover._target._legs),default=0)
    sourceLegShift=max(elementUnion(smallGraphCover._source._legs),default=0)
    

    #oldGeneraDown=largeGraphCover._target._genera.copy()
    #newGeneraDown=smallGraphCover._target._genera+oldGeneraTop.remove(oldGeneraTop[v])

    shiftedSourceLegs=[]
    for legList in largeGraphCover._source._legs:
        shiftedLegs=[i+sourceLegShift for i in legList]
        shiftedSourceLegs.append(shiftedLegs)
    

    shiftedTargetLegs=[]
    for legList in largeGraphCover._target._legs:
        shiftedLegs=[i+targetLegShift for i in legList]
        shiftedTargetLegs.append(shiftedLegs)
    
    newSource=smallGraphCover._source
    newTarget=smallGraphCover._target
    newVertexMap=smallGraphCover._vertexMap
    newHalfedgeMap=smallGraphCover._halfedgeMap
    newRamification=smallGraphCover._ramification
    newDegree=smallGraphCover._degree
    newGlobalDegree=smallGraphCover._globalDegree

    for w in range(0,len(largeGraphCover._target._genera)):
        if w != v:
            newTarget._genera.append(largeGraphCover._target._genera[w])
            newTarget._legs.append(shiftedTargetLegs[w])
            for x in range(0,len(largeGraphCover._source._genera)):
                if largeGraphCover._vertexMap[x] ==w:
                    newSource._genera.append(largeGraphCover._source._genera[x])
                    newVertexMap[len(newSource._genera)-1]=len(newTarget._genera)-1
                    newDegree[len(newSource._genera)-1]=largeGraphCover._degree[x]
                    newSource._legs.append(shiftedSourceLegs[x])
                    for i in shiftedSourceLegs[x]:
                        newHalfedgeMap[i]=largeGraphCover._halfedgeMap[i-sourceLegShift]+targetLegShift
                        newRamification[i]=largeGraphCover._ramification[i- sourceLegShift]

    for (i,j) in largeGraphCover._target._edges:
        if largeGraphCover._target.vertex(i) != v and largeGraphCover._target.vertex(j) != v:
            newTarget._edges.append((i+targetLegShift, j+targetLegShift))
    
    for i in targetDict.keys():
        newTarget._edges.append((i+targetLegShift, targetDict[i]))

    preImV=[i for i in range(0,len(largeGraphCover._source._genera)) if largeGraphCover._vertexMap[i]==v]

    for (i,j) in largeGraphCover._source._edges:
        if largeGraphCover._source.vertex(i) not in preImV and largeGraphCover._source.vertex(j) not in preImV:
            newSource._edges.append((i+sourceLegShift, j+sourceLegShift))

    for i in sourceDict.keys():
        newSource._edges.append((i+sourceLegShift, sourceDict[i]))

    newSource=StableGraph(newSource._genera, newSource._legs, newSource._edges)
    newTarget=StableGraph(newTarget._genera, newTarget._legs, newTarget._edges)
    #print('start input')
    #print(newSource)
    #print(newTarget)
    #print(newVertexMap)
    #print(newHalfedgeMap)
    #print(newRamification)
    #print(newDegree)
    #print(newGlobalDegree)
    #print('end input')
    gluedCover= AdmissibleCoverGraph(newSource, newTarget, newVertexMap, newHalfedgeMap, newRamification, newDegree, newGlobalDegree)
    return gluedCover.copy()


#takes as an input an admissible cover graph called largeGraph a vertex and another admissible cover graph called smallGraph, that is glued in, the gluing 
#is described on the level of the source curve by sourceDict and on the level of the target curve by targetDict
#the keys of targetDict are those legs, that belong to an edge of largeGraphCover that end in v
def glueInCoverNoTargetShift(largeGraphCover, smallGraphCover,sourceDict, targetDict,v,check=True):
    if check == True:
        if not isinstance(largeGraphCover, AdmissibleCoverGraph):
            raise TypeError('largeGraphCover must be AdmissibleCoverGraph')
        if not isinstance(smallGraphCover, AdmissibleCoverGraph):
            raise TypeError('smallGraphCover must be AdmissibleCoverGraph')
        if not v in range(0, len(largeGraphCover._target._genera)):
            raise TypeError('v has to be vertex of down curve')
        if not isinstance(sourceDict, dict):
            raise TypeError('sourceDict has to be a dictionary')
        if not isinstance(targetDict, dict):
            raise TypeError('targetDict has to be dictionary')

        halfEdgesKeysSource=[i for (i,j) in largeGraphCover._source._edges if largeGraphCover._halfedgeMap[j] in largeGraphCover._target._legs[v] and  largeGraphCover._halfedgeMap[i] not in largeGraphCover._target._legs[v] ]+[j for (i,j) in largeGraphCover._source._edges if largeGraphCover._halfedgeMap[i] in largeGraphCover._target._legs[v] and largeGraphCover._halfedgeMap[j] not in largeGraphCover._target._legs[v]]
        halfEdgesKeysTarget=[i for (i,j) in largeGraphCover._target._edges if j in largeGraphCover._target._legs[v] and i not in largeGraphCover._target._legs[v]]+[j for (i,j) in largeGraphCover._target._edges if i in largeGraphCover._target._legs[v] and j not in largeGraphCover._target._legs[v]]

        if not set(sourceDict.keys())== set(halfEdgesKeysSource):
            raise ValueError('gluing not well-defined')
        if not set(targetDict.keys())== set(halfEdgesKeysTarget):
            raise ValueError('gluing not well-defined')

        if not all([i in smallGraphCover._source.list_markings() for i in sourceDict.values()]):
            raise ValueError('gluing on source not well defined')
        if not all([i in smallGraphCover._target.list_markings() for i in targetDict.values()]):
            raise ValueError('gluing on target not well defined')

        for i in sourceDict.keys():
            if not largeGraphCover._ramification[i] == smallGraphCover._ramification[sourceDict[i]]:
                raise ValueError('gluing not possible because ramification different')
    # at first we relabel everything, so the legs of largeGraphCover and smallGraphCover are disjoint, we write smallGraphCover in the first position, so then we do not need to change it at all
    targetLegShift=0
    sourceLegShift=max(elementUnion(smallGraphCover._source._legs),default=0)
    

    shiftedSourceLegs=[]
    for legList in largeGraphCover._source._legs:
        shiftedLegs=[i+sourceLegShift for i in legList]
        shiftedSourceLegs.append(shiftedLegs)
    

    shiftedTargetLegs=[]
    for legList in largeGraphCover._target._legs:
        shiftedLegs=[i+targetLegShift for i in legList]
        shiftedTargetLegs.append(shiftedLegs)
    
    newSource=smallGraphCover._source
    newTarget=smallGraphCover._target
    newVertexMap=smallGraphCover._vertexMap
    newHalfedgeMap=smallGraphCover._halfedgeMap
    newRamification=smallGraphCover._ramification
    newDegree=smallGraphCover._degree
    newGlobalDegree=smallGraphCover._globalDegree

    for w in range(0,len(largeGraphCover._target._genera)):
        if w != v:
            newTarget._genera.append(largeGraphCover._target._genera[w])
            newTarget._legs.append(shiftedTargetLegs[w])
            for x in range(0,len(largeGraphCover._source._genera)):
                if largeGraphCover._vertexMap[x] ==w:
                    newSource._genera.append(largeGraphCover._source._genera[x])
                    newVertexMap[len(newSource._genera)-1]=len(newTarget._genera)-1
                    newDegree[len(newSource._genera)-1]=largeGraphCover._degree[x]
                    newSource._legs.append(shiftedSourceLegs[x])
                    for i in shiftedSourceLegs[x]:
                        newHalfedgeMap[i]=largeGraphCover._halfedgeMap[i-sourceLegShift]+targetLegShift
                        newRamification[i]=largeGraphCover._ramification[i- sourceLegShift]

    for (i,j) in largeGraphCover._target._edges:
        if largeGraphCover._target.vertex(i) != v and largeGraphCover._target.vertex(j) != v:
            newTarget._edges.append((i+targetLegShift, j+targetLegShift))
    
    for i in targetDict.keys():
        newTarget._edges.append((i+targetLegShift, targetDict[i]))

    preImV=[i for i in range(0,len(largeGraphCover._source._genera)) if largeGraphCover._vertexMap[i]==v]

    for (i,j) in largeGraphCover._source._edges:
        if largeGraphCover._source.vertex(i) not in preImV and largeGraphCover._source.vertex(j) not in preImV:
            newSource._edges.append((i+sourceLegShift, j+sourceLegShift))

    for i in sourceDict.keys():
        newSource._edges.append((i+sourceLegShift, sourceDict[i]))

    newSource=StableGraph(newSource._genera, newSource._legs, newSource._edges)
    newTarget=StableGraph(newTarget._genera, newTarget._legs, newTarget._edges)
    #print('start input')
    #print(newSource)
    #print(newTarget)
    #print(newVertexMap)
    #print(newHalfedgeMap)
    #print(newRamification)
    #print(newDegree)
    #print(newGlobalDegree)
    #print('end input')
    gluedCover= AdmissibleCoverGraph(newSource, newTarget, newVertexMap, newHalfedgeMap, newRamification, newDegree, newGlobalDegree)
    return gluedCover.copy()

def allOverMhn1(h,n,d,ram,k, conn=True, genusTop=-1, check = True):
    r"""
    lists all cover of degree d over Mhnbar up to k edges with given ramification by using gluing

    EXAMPLES::

        sage: from admcycles.hurwitz.admcover import *
        sage: allOverMhn1(1,2,2,{1:[2],2:[2]},1)
        [source curve is: [2] [[1, 2]] []
         target curve is: [1] [[1, 2]] []
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2}
         ramification on markings is: {1: 2, 2: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [1] [[1, 2, 3, 4]] [(3, 4)]
         target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 2, 4: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [0] [[1, 2, 3, 4, 5, 6]] [(3, 4), (5, 6)]
         target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [0, 1, 1] [[1, 2, 3, 5], [4], [6]] [(3, 4), (5, 6)]
         target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
         map on vertices is: {0: 0, 1: 1, 2: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2, 1: 1, 2: 1}
         global degree is: 2
         ,
         source curve is: [0, 1] [[1, 2, 3, 5], [4, 6]] [(3, 4), (5, 6)]
         target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
         map on vertices is: {0: 0, 1: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2, 1: 2}
         global degree is: 2
         ]

    TESTS::

        sage: from admcycles.hurwitz.admcover import *
        sage: a=allOverMhn1(2,0,2,{},3)  
        sage: len(a)
        22
        sage: b=allOverMhn1(1,3,3,{1:[3],2:[3],3:[3]},2)
        sage: len(b) 
        60
    """
    if check:
        if not isinstance(h, (int, Integer)):
            raise TypeError('genus h of target curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d of target curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d needs to be integer')
        if not isinstance(ram, dict):
            raise TypeError('ram has to be a dictionary')

        if not set(ram.keys()) == set(range(1, len(ram)+1)):
            raise ValueError('keys of ram have to be 1,...,n')

        for i in ram.keys():
            if not isinstance(ram[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ram[i]) == d:
                raise ValueError('ramifications have to sum up to d')

        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')
    #print('start computing possible target graphs')
    possibleTargetGraphes=[]
    for i in range(0,k+1):
        possibleTargetGraphes=possibleTargetGraphes+admcycles.list_strata(h,len(ram),i)
    #print('number of possible target graphs:')
    #print(len(possibleTargetGraphes))
    outCov=[]
    i=1
    for gamma in possibleTargetGraphes:
        #print('start covOverGraphMarkRam')
        #print('computing ', i , ' of', len(possibleTargetGraphes))
        #time.sleep(5)
        outCov=outCov+covOverGraphMarkRam(gamma, ram, d, connected=conn, topGenus=genusTop, check=True)
        #print(outCov)
        #print('len of outCov:')
        #print(len(outCov))
        i+=1
    return removeIsomorphicObjects(outCov)

def allOverMhn2(h,n,d,ram,k, conn=True, genusTop=-1, useDict=True, overId=False, check = True):
    r"""
    lists all cover of degree d over Mhnbar up to k edges with given ramification by using degeneration

    EXAMPLES::

        sage: from admcycles.hurwitz.admcover import *
        sage: allOverMhn2(1,2,2,{1:[2],2:[2]},1)
        [source curve is: [2] [[1, 2]] []
         target curve is: [1] [[1, 2]] []
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2}
         ramification on markings is: {1: 2, 2: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [1] [[1, 2, 3, 4]] [(3, 4)]
         target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 2, 4: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [0] [[1, 2, 3, 4, 5, 6]] [(3, 4), (5, 6)]
         target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [0, 1, 1] [[1, 2, 3, 5], [4], [6]] [(3, 4), (5, 6)]
         target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
         map on vertices is: {0: 0, 1: 1, 2: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2, 1: 1, 2: 1}
         global degree is: 2
         ,
         source curve is: [0, 1] [[1, 2, 3, 5], [4, 6]] [(3, 4), (5, 6)]
         target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
         map on vertices is: {0: 0, 1: 1}
         map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
         ramification on markings is: {1: 2, 2: 2, 3: 1, 4: 1, 5: 1, 6: 1}
         degree on each vertex is: {0: 2, 1: 2}
         global degree is: 2
         ]

    
    TESTS::

        sage: from admcycles.hurwitz.admcover import *
        sage: a=allOverMhn2(2,0,2,{},3)  
        sage: len(a)
        22
        sage: b=allOverMhn2(1,3,3,{1:[3],2:[3],3:[3]},2)
        sage: len(b) 
        60
    """
    if check:
        if not isinstance(h, (int, Integer)):
            raise TypeError('genus h of target curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d of target curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d needs to be integer')
        if not isinstance(ram, dict):
            raise TypeError('ram has to be a dictionary')

        if not set(ram.keys()) == set(range(1, len(ram)+1)):
            raise ValueError('keys of ram have to be 1,...,n')

        for i in ram.keys():
            if not isinstance(ram[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ram[i]) == d:
                raise ValueError('ramifications have to sum up to d')

        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')

    genericBase=StableGraph([h], [list(range(1,n+1))], [])
    outList=[]
    if useDict:
        global smoothDict
        smoothDict={}
    curStage=listSmoothCovers(genericBase, ram, d)
    cleanedCurStage=removeIsomorphicObjects(curStage, overId=overId)

    outList=outList+cleanedCurStage
    for i in range(0,k):
        oldStage=cleanedCurStage.copy()
        curStage=[]
        j=1
        for cov in oldStage:
            #print('we degenrate cover', j, ' out of ', len(oldStage),':')
            #print(cov)
            curStage=curStage+degenerateOnceEverywhere(cov)
            j+=1
        beforealtTime=time.time()
        cleanedCurStage=removeIsomorphicObjects(curStage.copy(), overId=overId)
        altTime=time.time()-beforealtTime
        
        #beforeClassTime=time.time()
        #cleanedCurStage=removeIsomorphicObjects(curStage.copy())
        #classTime=time.time()-beforeClassTime

        #print('time for alternative cleaning:', altTime)
        #print('time for classical cleaning:', classTime)
        #input("\n enter to continue")
        outList=outList+cleanedCurStage.copy()
    if conn:
        outList=[cov for cov in outList if cov.isConnected()]
    if genusTop != -1:
        outList=[cov for cov in outList if cov._source.g() == genusTop]
    
    #still have to permute top
    permutedList=[]
    for cov in outList:
        permutedList = permutedList + cov.fibre_relabeling()
    #print('this is permuted list')
    #print(len(permutedList))
    #input('enter to continue')
    return removeIsomorphicObjects(permutedList, overId=overId)



def compareDicUse(h,n,d,ram,k, conn=True, genusTop=-1, check = True):
    r"""
    A testing method, which compares if dicuse in allOverMhn2 makes sense
    """
    if check:
        if not isinstance(h, (int, Integer)):
            raise TypeError('genus h of target curve has to be integer')
        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d needs to be integer')
        if not isinstance(ram, dict):
            raise TypeError('ram has to be a dictionary')

        if not set(ram.keys()) == set(range(1, n+1)):
            raise ValueError('keys of ram have to be 1,...,n')

        for i in ram.keys():
            if not isinstance(ram[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ram[i]) == d:
                raise ValueError('ramifications have to sum up to d')

        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')

    startTime1=time.time()
    list1=allOverMhn2(h,n,d,ram,k, conn=conn, genusTop=genusTop, useDict=False, check = True)
    #input("\n enter to continue")
    #print(list1)
    #input("\n enter to continue")
    firstTime=time.time()-startTime1
    

    startTime2=time.time()
    list2=allOverMhn2(h,n,d,ram,k, conn=conn, genusTop=genusTop, useDict=True, check = True)
    
    secondTime=time.time()-startTime2


    if checkifSame(list1.copy(), list2.copy()):
        print('everything seems to work')
    else:
        print('some serious problem here')
        return 0
    print("Time for firstMethod (degenerate without dict): ", firstTime)
    print("Time for secondMethod (degenerate with dict): ", secondTime)
    input("\n enter to continue")
    print('computed list is:')
    print(list1)
    print('length of computed list is:')
    print(len(list1))

def compareOverMhn(h,n,d,ram,k, conn=True, genusTop=-1, check = True):
    r"""
    A testing method, which compares degenerating method with gluing method
    """
    if check:
        if not isinstance(h, (int, Integer)):
            raise TypeError('genus h of target curve has to be integer')
        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d needs to be integer')
        if not isinstance(ram, dict):
            raise TypeError('ram has to be a dictionary')

        if not set(ram.keys()) == set(range(1, n+1)):
            raise ValueError('keys of ram have to be 1,...,n')

        for i in ram.keys():
            if not isinstance(ram[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ram[i]) == d:
                raise ValueError('ramifications have to sum up to d')

        if not isinstance(genusTop, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')

    startTime1=time.time()
    list1=allOverMhn1(h,n,d,ram,k, conn=conn, genusTop=genusTop, check = True)
    #input("\n enter to continue")
    #print(list1)
    #input("\n enter to continue")
    firstTime=time.time()-startTime1
    

    startTime2=time.time()
    list2=allOverMhn2(h,n,d,ram,k, conn=conn, genusTop=genusTop, check = True)
    
    secondTime=time.time()-startTime2


    if checkifSame(list1.copy(), list2.copy()):
        print('everything seems to work')
    else:
        print('some serious problem here')
        return 0
    print("Time for firstMethod (computing targets explicitly): ", firstTime)
    print("Time for secondMethod (degenerating generic graph): ", secondTime)
    input("\n enter to continue")
    print('computed list is:')
    print(list1)
    print('length of computed list is:')
    print(len(list1))


def computePullback2(g,h,d,A,ram = None, overId = False, check=True):
    r"""
    computes the pullback in the sense of Carl Lian with genus h in target, g in source degree d and for the stable graph A.

    EXAMPLES::
    sage: from admcycles.hurwitz.admcover import *
    sage: A=StableGraph([2],[[1,2,3,4]],[(3,4)])
    sage: computePullback2(3,1,3,A,{1:[3],2:[3]})                                                                                                                                                                      
    [cover is: 
     source curve is: [2] [[1, 2, 3, 4]] [(3, 4)]
     target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 3, 4: 3}
     degree on each vertex is: {0: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4}
     ,
     cover is: 
     source curve is: [1] [[1, 2, 3, 4, 5, 6]] [(3, 4), (5, 6)]
     target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 2, 6: 2}
     degree on each vertex is: {0: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 5, 4: 6}
     ,
     cover is: 
     source curve is: [1] [[1, 2, 3, 4, 5, 6]] [(3, 4), (5, 6)]
     target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 2, 6: 2}
     degree on each vertex is: {0: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4}
     ,
     cover is: 
     source curve is: [0] [[1, 2, 3, 4, 5, 6, 7, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 7, 4: 8}
     ,
     cover is: 
     source curve is: [0, 1] [[1, 2, 3, 5, 7], [4, 6, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 1}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3, 1: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 0}
     map on legs is: {1: 1, 2: 2, 3: 7, 4: 8}
     ,
     cover is: 
     source curve is: [0, 1] [[1, 2, 3, 5, 7], [4, 6, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 1}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3, 1: 3}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 0}
     map on legs is: {1: 1, 2: 2, 4: 7, 3: 8}
     ,
     cover is: 
     source curve is: [0, 1, 1] [[1, 2, 3, 5, 7], [4], [6, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 1, 2: 1}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3, 1: 1, 2: 2}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 0, 2: 0}
     map on legs is: {1: 1, 2: 2, 3: 7, 4: 8}
     ,
     cover is: 
     source curve is: [0, 1, 1] [[1, 2, 3, 5, 7], [4], [6, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 1, 2: 1}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3, 1: 1, 2: 2}
     global degree is: 3
     
     A is: [2] [[1, 2, 3, 4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 0, 2: 0}
     map on legs is: {1: 1, 2: 2, 4: 7, 3: 8}
     ]

    TESTS::
    sage: from admcycles.hurwitz.admcover import *
    sage: A=StableGraph([1,1],[[3,5],[1,2,4,6]],[(3,4),(5,6)])
    sage: computePullback2(3,1,3,A,{1:[3],2:[3]}) 
    [cover is: 
     source curve is: [0, 1, 1] [[1, 2, 3, 5, 7], [4], [6, 8]] [(3, 4), (5, 6), (7, 8)]
     target curve is: [0, 1] [[1, 2, 3], [4]] [(3, 4)]
     map on vertices is: {0: 0, 1: 1, 2: 1}
     map on legs is: {1: 1, 2: 2, 3: 3, 4: 4, 5: 3, 6: 4, 7: 3, 8: 4}
     ramification on markings is: {1: 3, 2: 3, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
     degree on each vertex is: {0: 3, 1: 1, 2: 2}
     global degree is: 3
     
     A is: [1, 1] [[3, 5], [1, 2, 4, 6]] [(3, 4), (5, 6)]
     map on vertices is: {0: 1, 1: 1, 2: 0}
     map on legs is: {1: 1, 2: 2, 4: 5, 6: 7, 3: 6, 5: 8}
     ]

    sage: A=StableGraph([2],[[1,2]],[(1,2)])                                                                                                                                                                           
    sage: computePullback2(3,2,2,A,{})                                                                                                                                                                                 
    [cover is: 
     source curve is: [2] [[1, 2]] [(1, 2)]
     target curve is: [1] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2}
     ramification on markings is: {1: 2, 2: 2}
     degree on each vertex is: {0: 2}
     global degree is: 2
     
     A is: [2] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2}
     ,
     cover is: 
     source curve is: [1, 1] [[2, 3], [1, 4]] [(1, 2), (3, 4)]
     target curve is: [1] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0, 1: 0}
     map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
     ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
     degree on each vertex is: {0: 1, 1: 1}
     global degree is: 2
     
     A is: [2] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0, 1: 0}
     map on legs is: {1: 3, 2: 4}
     ,
     cover is: 
     source curve is: [1] [[1, 2, 3, 4]] [(1, 2), (3, 4)]
     target curve is: [1] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0}
     map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
     ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
     degree on each vertex is: {0: 2}
     global degree is: 2
     
     A is: [2] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0}
     map on legs is: {1: 3, 2: 4}
     ,
     cover is: 
     source curve is: [1, 1] [[1, 3], [2, 4]] [(1, 2), (3, 4)]
     target curve is: [1, 1] [[1], [2]] [(1, 2)]
     map on vertices is: {0: 0, 1: 1}
     map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
     ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
     degree on each vertex is: {0: 2, 1: 2}
     global degree is: 2
     
     A is: [2] [[1, 2]] [(1, 2)]
     map on vertices is: {0: 0, 1: 0}
     map on legs is: {1: 3, 2: 4}
     ]                                                                                                                                                   
    """
    if check:
        if not isinstance(g, (int, Integer)):
            raise TypeError('genus g of source curve has to be integer')
        if not isinstance(h, (int, Integer)):
            raise TypeError('genus h of target curve has to be integer')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree d of target curve has to be integer')
        if not isinstance(A, StableGraph):
            raise TypeError('A has to be stable graph')
        if not A.g()==g:
            raise ValueError('genus of source of cover has to be genus of A')
        if ram != None:
            if not isinstance(ram, dict):
                raise TypeError('ram has to be a dictionary')

            if not set(ram.keys()) == set(range(1, len(ram)+1)):
                raise ValueError('keys of ram have to be 1,...,n')

            for i in ram.keys():
                if not isinstance(ram[i],list):
                    raise TypeError('all entrys of ramifications have to be lists')
                if not all([isinstance(ram[i][j], (int, Integer)) for j in list(range(0, len(ram[i])))]):
                    raise TypeError('all entrys of ramification have to be lists of integers')
                if not sum(ram[i]) == d:
                    raise ValueError('ramifications have to sum up to d')

    #b is number of marked points in target
    #N is number of marked points in source
    if ram == None:
        b = (2*g-2)-d*(2*h-2)
        N = (d-1)*b
        simRam=[2]+[1 for i in range(0,d-2)]
        ram={i: simRam for i in range(1, b+1)}
    else:
        b=len(ram)
        N=sum([len(ram[i]) for i in ram.keys()])

    numEdgeA=len(A._edges)
    #print(N)

    if not set(A.list_markings()) == set(range(1, N+1)):
        print(N)
        print(A.list_markings())
        return []



    
    possibleUnorderedCoverings=allOverMhn2(h,b,d,ram, numEdgeA,conn=True, genusTop=g, overId=overId)

    unorderLength=len(possibleUnorderedCoverings)
    i=1
    AStructList=[]
    for cov in possibleUnorderedCoverings:
        #print(i, 'of', unorderLength)
        AStructList=AStructList+listFeasibleAStructures(cov,A)
        #print('cur state of AStructList')
        #print(AStructList)
        #print('length of AStructList')
        #print(len(AStructList))
        i+=1

    isoClasses=removeIsomorphicAStruct(AStructList, strongIso=overId)
    #sys.stdout = open('output.txt', 'w')
    #print(isoClasses)
    #sys.stdout.close()
    return isoClasses



computePullback=computePullback2

def isFeasibleAStructure(cov1, A, dicv, dicl):
    r"""
    takes as an input a cover, a stable graph A, and an A structure on the source graph, returns true, if the A structure is feasible in the sense of Carl Lian and false otherwise.
    """
    #print('call of isFeasibleAStructure')
    imEdges=[]
    for (i,j) in A._edges:
        imI=cov1._halfedgeMap[dicl[i]]
        imJ=cov1._halfedgeMap[dicl[j]]
        if (imI, imJ) in cov1._target._edges:
            imEdges.append((imI, imJ))
        elif (imJ, imI) in cov1._target._edges:
            imEdges.append((imJ, imI))
        else:
            raise ValueError('something is weird here')
    if set(imEdges) == set(cov1._target._edges):
        return True
    else:
        return False

#takes as input a cover and a stable graphs, lists all isomorphism classes for feasible A structures in the sense of Lian for cov1
def listFeasibleAStructures(cov1, A, check = True):
    if check:
        if not isinstance(cov1, AdmissibleCoverGraph):
            raise ValueError('cov1 has to be admissible cover graph')
        if not isinstance(A, StableGraph):
            raise ValueError('A has to be a stable graph')
    source=cov1._source
    target=cov1._target
    #print('call of Astructures from admcycles')
    #print(cov1)
    #AstructTop=admcycles.Astructures(source,A)
    AstructTop=altAStruct(source,A)
    #print('done')
    #print('A strucutres are:')
    #print(AstructTop)
    #time.sleep(10)
    feasibleList=[]
    for (dicv, dicl) in AstructTop:
        if isFeasibleAStructure(cov1,A, dicv, dicl):
            feasibleList.append(almSurjAStruct(cov1,A,dicv,dicl))

    return feasibleList


def doublePossibleGluings(dict1, dict2, allGluings=[], currentGluing=[]):
    r"""
    takes as an input dictionaries with points as keys and their ramifications as value and computes all possible ways to glue the vertices together
    """
    if len(dict1) == 0:
        allGluings.append(currentGluing)
        #currentGluing.clear()
    else:
        for i in dict1.keys():
            for j in dict2.keys():
                if dict1[i] == dict2[j]:
                    nc = currentGluing.copy()
                    nc.append((i,j))
                    newDict1=dict1.copy()
                    newDict2=dict2.copy()
                    newDict1.pop(i, None)
                    newDict2.pop(j, None)
                    doublePossibleGluings(newDict1,newDict2,allGluings,nc)
    return allGluings

def possibleGluings(dict1, dict2, allGluings=[], currentGluing=[]):
    r"""
    takes as an input dictionaries with points as keys and their ramifications as value and computes all possible ways to glue the vertices together and removes same things
    """
    gluings=doublePossibleGluings(dict1, dict2, allGluings=[], currentGluing=[])
    listOfSet=[frozenset(glu) for glu in gluings]
    cleanedListofSet=list(dict.fromkeys(listOfSet))
    return [list(glu) for glu in cleanedListofSet]

        
def elementUnion(inList):
    r"""
    Takes a list of lists as input and gives out the union of all elements
    """
    outList=[]
    for i in list(range(0, len(inList))):
        for j in list(range(0, len(inList[i]))):
            outList.append(inList[i][j])
    return outList

def degenerateSeparating2(inCover, v, g1, M, check=True):
    r"""
    degenerate vertex v of target into two vertices with genera g1 and g(v)-g1 and legs M and complement and glue in all possible covers over this new pair of vertices
    cannot deal with situation, where v has a non-seperating edge yet
    """
    if check:
        if not isinstance(inCover, AdmissibleCoverGraph):
            raise TypeError('inCover has to be AdmissibleCoverGraph')
        if not isinstance(v, (int, Integer)):
            raise TypeError('vertex v has to be vertex of target')
        if not isinstance(g1, (int, Integer)):
            raise TypeError('g1 has to be integer')
        if not isinstance(M, list):
            raise TypeError('M has to be a list')
        for i in M:
            if not i in inCover._target._legs[v]:
                raise ValueError('elements of M have to be markings of v')
        if g1 > inCover._target._genera[v]:
            raise ValueError('genus of new vertex is greater than genus of replaced one')
        #for (i,j) in inCover._target._edges:
        #    if inCover._target.vertex(i) == v and inCover._target.vertex(j)==v:
        #        raise ValueError('this method does not work, if there is a non-seperating edge at v')

    #we start by creating the graph that we want to glue in instead of v
    maxTargetLeg=max(elementUnion(inCover._target._legs),default=0)
    smallTargetGenera=[g1, inCover._target._genera[v]-g1]
    complementM=[i for i in inCover._target._legs[v] if i not in M]
    smallTargetLegs=[M+[maxTargetLeg+1], complementM+[maxTargetLeg+2]]
    smallTargetEdges=[(maxTargetLeg+1, maxTargetLeg+2)]+listNonSeparatingEdges(inCover._target, v)
    smallTarget=StableGraph(smallTargetGenera.copy(), smallTargetLegs.copy(), smallTargetEdges.copy())


    #print(inCover)
    #print(smallTarget)
    targetGlue={} #stores how the small graph is glued inside the large graph
    for (i,j) in inCover._target._edges:
        if i in inCover._target._legs[v] and j not in inCover._target._legs[v]:
            targetGlue[j]=i 
        elif j in inCover._target._legs[v] and i not in inCover._target._legs[v]:
            targetGlue[i]=j
    #print('target glue is:')
    #print(targetGlue)
    #input("\n enter to continue")

    ramOverV={} #stores which ramification type there is over each leg of v
    for i in inCover._target._legs[v]:
        ramOverV[i]=[]
    for j in elementUnion(inCover._source._legs):
        if inCover._halfedgeMap[j] in inCover._target._legs[v]:
            ramOverV[inCover._halfedgeMap[j]].append(inCover._ramification[j])
            #print(j)
            #print(ramOverV)
    #print(smallTarget)
    #print(ramOverV)
    uncleanCandidates=[]
    
    for part in Partitions(inCover._globalDegree).list():
        ramOverVcomplete=ramOverV.copy()
        ramOverVcomplete[maxTargetLeg+1]=list(part)
        ramOverVcomplete[maxTargetLeg+2]=list(part)
        uncleanCandidates=uncleanCandidates+covOverGraphAllRam(smallTarget, ramOverVcomplete,inCover._globalDegree)
    #print('unclean Candidates are')
#    uncleanCandidates=covOverGraphMarkRam(smallTarget.copy(), ramOverV, inCover._globalDegree)
    #print(uncleanCandidates)
    #input("\n enter to continue")
    #print('clean candidates are')
    cleanCandidates=removeIsomorphicObjects([cov.canonical_label() for cov in uncleanCandidates])
    #print(cleanCandidates)
    #input("\n enter to continue")
    #print('done computing cleanCandidates')
    #time.sleep(10)
    #print('second elment of cleanCandidates is:')
    #input("\n enter to continue")
    #print(cleanCandidates[1])
    #input("\n enter to continue")
    copiedList=[cov.copy() for cov in cleanCandidates]
    gluedCovers=[]
    for cov in copiedList:
        #print('second elment of cleanCandidates is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        #print('inCov is')
        #print(inCover)
        #print('current Cov is')
        #print(cov)
        sourceRelabel=identifyDegenSubgraph(inCover,cov,v)
        #print('source relabel is')
        #print(sourceRelabel)
        relabeledSource=cov.relabelSourceLegDict(sourceRelabel)
        
        #print(relabeledSource)
        #print('done relabeling source')
        #input("\n enter to continue")
        #print('second elment of cleanCandidates after relabeling source is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        sourceGlue={}
        for (i,j) in inCover._source._edges:
            if inCover._halfedgeMap[i] in inCover._target._legs[v] and inCover._halfedgeMap[j] not in inCover._target._legs[v]:
                sourceGlue[j] = i
            elif inCover._halfedgeMap[j] in inCover._target._legs[v] and inCover._halfedgeMap[i] not in inCover._target._legs[v]:
                sourceGlue[i] = j
        #print('second elment of cleanCandidates after source glue is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        #print('start glue in cover')
        #print(inCover)
        #print(relabeledSource)
        #print(sourceGlue)
        #print(targetGlue)
        #input("\n enter to continue")
        curGluedCover=glueInCoverNoTargetShift(inCover, relabeledSource,sourceGlue, targetGlue,v)
        #print('curGluedCover is:')
        #print(curGluedCover)
        #print('second elment of cleanCandidates after gluing in is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        gluedCovers.append(curGluedCover)
        #print('done gluing once')
        #input("\n enter to continue")
        
        

    labeledGluedCovers=[cov.canonical_label() for cov in gluedCovers]
    return removeIsomorphicObjects(labeledGluedCovers)

def degenerateNonSeparating2(inCover, v, check=True):
    r"""
    degenerate vertex v of target into one vertex with genus g-1 and a new self-edge and glue in all possible covers over this new pair of vertices
    cannot deal with situation, where v has a non-seperating edge yet
    """
    if check:
        if not isinstance(inCover, AdmissibleCoverGraph):
            raise TypeError('inCover has to be AdmissibleCoverGraph')
        if not isinstance(v, (int, Integer)):
            raise TypeError('vertex v has to be vertex of target')
        if not inCover._target._genera[v] > 0:
            raise ValueError('vertex that we want to degenerate must have positive genus')
    maxTargetLeg=max(elementUnion(inCover._target._legs),default=0)
    smallTargetGenera=[inCover._target._genera[v]-1]
    smallTargetLegs=[inCover._target._legs[v]+[maxTargetLeg+1,maxTargetLeg+2]]
    smallTargetEdges=[(maxTargetLeg+1, maxTargetLeg+2)]+listNonSeparatingEdges(inCover._target, v)
    smallTarget=StableGraph(smallTargetGenera.copy(), smallTargetLegs.copy(), smallTargetEdges.copy())
    targetGlue={} #stores how the small graph is glued inside the large graph
    for (i,j) in inCover._target._edges:
        if i in inCover._target._legs[v] and j not in inCover._target._legs[v]:
            targetGlue[j]=i 
        elif j in inCover._target._legs[v] and i not in inCover._target._legs[v]:
            targetGlue[i]=j
    #print('target glue is:')
    #print(targetGlue)

    ramOverV={} #stores which ramification type there is over each leg of v
    for i in inCover._target._legs[v]:
        ramOverV[i]=[]
    for j in elementUnion(inCover._source._legs):
        if inCover._halfedgeMap[j] in inCover._target._legs[v]:
            ramOverV[inCover._halfedgeMap[j]].append(inCover._ramification[j])
            #print(j)
            #print(ramOverV)
    
    uncleanCandidates=[]
    
    for part in Partitions(inCover._globalDegree).list():
        ramOverVcomplete=ramOverV.copy()
        ramOverVcomplete[maxTargetLeg+1]=list(part)
        ramOverVcomplete[maxTargetLeg+2]=list(part)
        uncleanCandidates=uncleanCandidates+covOverGraphAllRam(smallTarget, ramOverVcomplete,inCover._globalDegree)

    #print('clean candidates are')
    cleanCandidates=removeIsomorphicObjects([cov.canonical_label() for cov in uncleanCandidates])
    copiedList=[cov.copy() for cov in cleanCandidates]
    gluedCovers=[]
    for cov in copiedList:
    
        #print('inCov is')
        #print(inCover)
        #print('current Cov is')
        #print(cov)
        #input("\n enter to continue")
        sourceRelabel=identifyDegenSubgraph(inCover,cov,v)
        #print('source relabel is')
        #print(sourceRelabel)
        relabeledSource=cov.relabelSourceLegDict(sourceRelabel)
        #print(relabeledSource)
        #print('done relabeling source')
        #input("\n enter to continue")
        #print('second elment of cleanCandidates after relabeling source is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        sourceGlue={}
        for (i,j) in inCover._source._edges:
            if inCover._halfedgeMap[i] in inCover._target._legs[v] and inCover._halfedgeMap[j] not in inCover._target._legs[v]:
                sourceGlue[j] = i
            elif inCover._halfedgeMap[j] in inCover._target._legs[v] and inCover._halfedgeMap[i] not in inCover._target._legs[v]:
                sourceGlue[i] = j
        #print('second elment of cleanCandidates after source glue is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        #print('start glue in cover')
        #print(inCover)
        #print(relabeledSource)
        #print(sourceGlue)
        #print(targetGlue)
        #print('before gluing')
        #input("\n enter to continue")
        curGluedCover=glueInCoverNoTargetShift(inCover, relabeledSource,sourceGlue, targetGlue,v)
        #print('curGluedCover is:')
        #print(curGluedCover)
        #print('second elment of cleanCandidates after gluing in is:')
        #input("\n enter to continue")
        #print(copiedList[1])
        #input("\n enter to continue")
        gluedCovers.append(curGluedCover)
        #print('done gluing once')
        #input("\n enter to continue")
        
        

    labeledGluedCovers=[cov.canonical_label() for cov in gluedCovers]
    return removeIsomorphicObjects(labeledGluedCovers)



def identifyDegenSubgraph(largeCover,smallCover,v):
    r"""
    largeCover is a cover and smallCover is a cover that is glued in over v (vertex of target of largeCover),
    returns a dictionary with keys the halfedges of the source of smallCover and value the corresponding halfedge in the source of largeCover, leaves edges invariant
    """
    #print('start identify sub graph')
    #print(largeCover)
    #print(smallCover)
    #print(v)
    #input("\n enter to continue")
    outDict={}
    toBeSet=list(smallCover._source.list_markings())
    #print(toBeSet)
    possibleValues=[i for i in elementUnion(largeCover._source._legs) if largeCover._halfedgeMap[i] in largeCover._target._legs[v]]
    #print(possibleValues)
    #time.sleep(10)
    while len(toBeSet) > 0:
        #print(toBeSet)
        #print(possibleValues)
        toSet=toBeSet[0]
        for i in possibleValues:
            if smallCover._halfedgeMap[toSet] == largeCover._halfedgeMap[i] and smallCover._ramification[toSet] == largeCover._ramification[i]:
                outDict[toSet] = i
                toBeSet.remove(toSet)
                possibleValues.remove(i)
            #    print(outDict)
                #input("\n enter to continue")
                break
    #print('outDict after tobeSet part')
    #print(outDict)
    maxValue=max(elementUnion(largeCover._source._legs)+elementUnion(smallCover._source._legs),default=0)
    for (i,j) in smallCover._source._edges:
        outDict[i]=i+maxValue 
        outDict[j]=j+maxValue

    #print(outDict)
    #time.sleep(10)
    return outDict



def covOverGraphMarkRam2(inGraph, ramification, d, connected=False, topGenus=-1, check=True, remove=False):
    r"""
    computes all covers of degree d with given ramification of inGraph by degenerating the generic cover. 
    In general much slower than covOverGraphMarkRam, but useful for testing
    INPUT:

    inGraph: a stable graph
    ramification: a dictionary storing the ramification with markings as keys and lists as values
    d: an integer for the degree
    connected: boolean checking whether source is connected
    topGenus: an integer, genus of the curve
    check: boolean checking whether input makes sense
    remove: boolean whether to remove isomorphic covers
    overId: boolean whether to consider isomorphisms allowing non trivial auto of target

    EXAMPLES::

        sage: from admcycles.hurwitz.admcover import *      
        sage: gamma=StableGraph([1],[[1,2]],[(1,2)])
        sage: covOverGraphMarkRam2(gamma,{},2,remove=True)                                                                      
        [source curve is: [2] [[1, 2]] [(1, 2)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2}
         ramification on markings is: {1: 2, 2: 2}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ,
         source curve is: [1, 1] [[1, 2], [3, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0, 1: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 1, 1: 1}
         global degree is: 2
         ,
         source curve is: [1, 1] [[2, 3], [1, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0, 1: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 1, 1: 1}
         global degree is: 2
         ,
         source curve is: [1] [[1, 2, 3, 4]] [(1, 2), (3, 4)]
         target curve is: [1] [[1, 2]] [(1, 2)]
         map on vertices is: {0: 0}
         map on legs is: {1: 1, 2: 2, 3: 1, 4: 2}
         ramification on markings is: {1: 1, 2: 1, 3: 1, 4: 1}
         degree on each vertex is: {0: 2}
         global degree is: 2
         ]

    """
    if check:
        if not isinstance(inGraph, StableGraph):
            raise TypeError('inGraph has to be a stable Graph')
        if not isinstance(ramification, dict):
            raise TypeError('ramification has to be a dictionary')
        if not isinstance(d, (int, Integer)):
            raise TypeError('degree has to be integer')
        if not set(ramification.keys()) == set(elementUnion([inGraph.list_markings(i) for i in range(0, len(inGraph._genera))])):
            raise ValueError('keys of ramification have to be the markings of inGraph')
        if not isinstance(topGenus, (int, Integer)):
            raise TypeError('genus of top curve has to be integer')
        
        for i in ramification.keys():
            if not isinstance(ramification[i],list):
                raise TypeError('all entrys of ramifications have to be lists')
            if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
                raise TypeError('all entrys of ramification have to be lists of integers')
            if not sum(ramification[i]) == d:
                raise ValueError('ramifications have to sum up to d')

        if not set(inGraph.list_markings())==set(range(1, len(inGraph.list_markings())+1)):
            raise ValueError('inGraph must be canonical labeled')
    
    edgesCopy=inGraph._edges.copy()
    contractingGraph=inGraph.copy()
    list.sort(edgesCopy, reverse=True)
    contractData=[]

    for e in edgesCopy:
        curData=contractingGraph.contract_edge(e, adddata=True)
        contractData.append(curData)

    curCov=listSmoothCovers(contractingGraph, ramification, d)

    for i in range(len(edgesCopy)):
        oldCov=curCov.copy()
        curCov=[]
        for cov in oldCov:
            curCov=curCov+covInvertContraction(cov, contractData[len(edgesCopy)-1-i])

    newCovList=curCov.copy()

    if connected:
        newCovList=[cov for cov in covList if cov.isConnected()].copy()
        covList=newCovList.copy()
    
    if topGenus !=-1:
        newCovList=[cov for cov in covList if cov._source.g()==topGenus].copy()

    normalisedCoverings=[cov.canonical_label() for cov in newCovList]

    if remove:
        return removeIsomorphicObjects(normalisedCoverings)
    else:
        return normalisedCoverings

def degenerateOnceEverywhere(inCov, v= None):
    r"""
    glues in instead of v all covers of generations, if v is not set it degenerates at all possible v
    """
    if v == None:
        outList=[]
        for w in range(0, len(inCov._target._genera)):
            outList=outList+degenerateOnceEverywhere(inCov,w)
        return outList

    outList=[]
    g = inCov._target._genera[v]
    l = len(inCov._target._legs[v])
    if g > 0:
        outList=outList+degenerateNonSeparating2(inCov, v)

    for g1 in range(floor(g/2)+1):
        for M in Subsets(set(inCov._target._legs[v])):
            if (g1 == 0  and len(M) < 2) or \
               (g == g1 and l-len(M) < 2) or \
               (2*g1 == g and l > 0 and (not inCov._target._legs[v][0] in M)):
                continue
            outList=outList+degenerateSeparating2(inCov, v, g1, list(M))
    
    return outList

def compareTwoMethods(inGraph, ramification, d,connected=False, topGenus=-1, remove=False):
    r"""
    compares covOverGraphMarkRam and covOverGraphMarkRam by checking that they return the same and also shows their time
    """
    startTime1=time.time()
    list1=covOverGraphMarkRam(inGraph, ramification, d, connected=connected, topGenus=topGenus, remove=remove)
    
    firstTime=time.time()-startTime1

    print('done with direct computation')
    startTime2=time.time()
    list2=covOverGraphMarkRam2(inGraph, ramification, d, connected=connected, topGenus=topGenus, remove=remove)
    secondTime=time.time()-startTime2
    #input("\n enter to continue")

    if checkifSame(list1.copy(), list2.copy()):
        print('everything seems to work')
    else:
        print('some serious problem here')
        return 0
    print("Time for firstMethod (computing over components): ", firstTime)
    print("Time for secondMethod (degenerating generic graph): ", secondTime)
    input("\n enter to continue")
    print('computed list is:')
    print(list1)
    print('length of computed list is:')
    print(len(list1))

        






def checkifSame(inList1, inList2):
    r"""
    checks whether two lists contain the same elements
    """
    cleanedList1=removeIsomorphicObjects(inList1)
    cleanedList2=removeIsomorphicObjects(inList2)

    if len(cleanedList1) != len(cleanedList2):
        print('length not correct')
        return False
    #print(cleanedList1)
    #print('second list is:')
    #print(cleanedList2)
    input("\n enter to continue")
    while len(cleanedList1) > 0:
        #print('new call')
        curCov=cleanedList1[0]
        for cov in cleanedList2:
            if isCoverIsomorphic(curCov,cov):
                #print('sth found')
                cleanedList1.remove(curCov)
                cleanedList2.remove(cov)
                break
        else:
                print('nothing found for')
                print(curCov)
                print('cleanedList2 was:')
                print(cleanedList2)
                return False
    return True

def invertContraction(inGraph, adddata):
    r"""
    gets out of a contracted graph and the adddata given by contract_edge the original graph
    """
    av=adddata[0]
    edgegraph=adddata[1]
    vnum=adddata[2]
    diccv=adddata[3]
    outGraph=inGraph.copy()
    #non-separating case
    if len(vnum) == 1:
        
        outGraph.degenerate_nonsep(av)

    
    #separating case
    if len(vnum) == 2:
        outGraph.degenerate_sep(av,edgegraph._genera[0], edgegraph.list_markings(0))
        

    return outGraph

def covInvertContraction(inCov, adddata):
    r"""
    takes an inCov and adddata from a contraction that leads to the target in inCov, lists all degenerations of inCov over the target we started from
    """
    av=adddata[0]
    edgegraph=adddata[1]
    vnum=adddata[2]
    diccv=adddata[3]

    if len(vnum) == 1:
        return degenerateNonSeparating2(inCov,av)
    if len(vnum) == 2:
        #print('inCov:')
        #print(inCov)
        #print('adddata:')
        #print(adddata)
        return degenerateSeparating2(inCov,av,edgegraph._genera[0],list(edgegraph.list_markings(0)))

def AStructuresContract(inGraph, A, edgeList, check = True):
    r"""
    gives a list of A structures on a graph G that comes from contracting the edgelist
    """
    if check:
        for e in edgeList:
            if e not in inGraph._edges:
                raise ValueError('edges of edgelist have to be edges of inGraph')
    contractedGraph=inGraph.copy()
    vertexDictContract={i:i for i in range(len(inGraph._genera))} #stores where the vertices are mapped to after the contractions
    for e in edgeList:
        contractData=contractedGraph.contract_edge(e, adddata=True)
        vertexDictContractCopy=vertexDictContract.copy()
        vertexDictContract={i: contractData[3][vertexDictContractCopy[i]] for i in range(len(inGraph._genera))}
    #print('vertexDictContract is:')
    #print(vertexDictContract)
    graphIsos=admcycles.GraphIsom(contractedGraph, A)
    structList=[]
    for iso in graphIsos:
        #print(iso[1].keys())
        #print(iso[1])
        dicl={iso[1][i]:i for i in iso[1].keys()}
        dicv={i: iso[0][vertexDictContract[i]] for i in range(len(inGraph._genera))}
        #print(dicv)
        structList.append((dicv, dicl))
        #print('structList is')
        #print(structList)
    return structList

def altAStruct(inGraph, A):
    r"""
    an alternative method that computes all AStrucutres on Gamma
    """
    if A.num_edges() > inGraph.num_edges():
        return []
    g = inGraph.g()
    mark = inGraph.list_markings()
    n=len(mark)

    if g != A.g():
        print('Error, Astructuring graphs of different genera')
        print(inGraph)
        print(A)
        raise ValueError('A very specific bad thing happened')
        return []
    if set(mark) != set(A.list_markings()):
        print('Error, Astructuring graphs with different markings')
        return []
    

    numEdgeDif = len(inGraph._edges)-len(A._edges)
    toContract = list(itertools.combinations(inGraph._edges, numEdgeDif))
    outList=[]
    for edgeList in toContract:
        outList=outList+AStructuresContract(inGraph, A, edgeList)

    return outList


def altRemoveIsomorphicObjects(coverList, check=True):
    r"""
    Takes a list of admissible cover graphs and returns a list of isomorphism types
    """
    if check:
        if not isinstance(coverList, list):
            raise TypeError('coverList has to be list')
        for i in range(0, len(coverList)):
            if not isinstance(coverList[i], AdmissibleCoverGraph):
                raise TypeError('entries of list has to be admissible cover graphs')
    #print('altRemoveIsomorphicObjects called with length', len(coverList))
    #input("\n enter to continue")
    targetDict={}
    i=1
    for cov in coverList:
        #print('we order in target cover no. ', i, ' out of ', len(coverList))
        for key in targetDict.keys():
            if key.is_isomorphic(cov._target):
                targetDict[key].append(cov)
                i+=1
                break
        else:
            targetDict[cov._target.copy(mutable=False)]=[cov]
            i+=1
    preSorted=list(targetDict.values())
    #print(preSorted)
    #print(len(preSorted))
    uniqueCoverings=[]
    #print('len of preSorted is:')
    #print(len(preSorted))
    #input("\n enter to continue")
    i=1
    for preList in preSorted:
        #print('we clean preList ', i ,' out of ', len(preSorted), ' with length ', len(preList))
        sourceDict={}
        for cov in preList:
            for key in sourceDict.keys():
                if key.is_isomorphic(cov._source):
                    sourceDict[key].append(cov)
                    break
            else:
                sourceDict[cov._source.copy(mutable=False)]=[cov]
        prepreSorted=list(sourceDict.values())
        for prepreList in prepreSorted:
            #print('we call removeIsomorphicObjects with length:')
            #print(len(prepreList))
            #input("\n enter to continue")

            uniqueCoverings=uniqueCoverings+removeIsomorphicObjects(prepreList.copy(), canBeOptimized=False)
        i+=1
    return uniqueCoverings

def numOfConjugates(g, d,check=True):
    r"""
    Returns the cardinality of the conjugacy class of group element g in Sd.
    """
    gList=list(g)
    cycLengths=[]
    for cyc in gList:
        cycLengths.append(order(cyc))
    howOften=Counter(cycLengths)
    #print(howOften)
    #print(howOften[2])
    #print(2^howOften[2])
    #we start with contribution of ones
    #divisorFromOne=d-sum(cycLengths)
    if d == sum(cycLengths):
        divisorFromOne = 1
    else:
        divisorFromOne=d-sum(cycLengths)
    facFromFormula={i: factorial(howOften[i])*(i**howOften[i]) for i in howOften.keys()}
    #print(facFromFormula)
    divisor=divisorFromOne*prod(facFromFormula.values())
    return factorial(d)/divisor

# def deltaPullback(decClass, topGenus, ramification, d, sourceForm=False, check=True):
#     r"""
#     computes the Pullback of a decorated stratum class to Admhgndl where h is topGenus.
#     If source form is true, then we write decoration on cover to the source, else to the target.

#     INPUT:
#     -decClass: a decorated stretum class, so an element of the tautological ring of the moduli space of curves
#     -topGenus: h of Admhgndl
#     -ramification: a dictionary with markings as keys and ramification lists as values
#     -d: d of Admhgndl
    
#     EXAMPLES::

#     """
#     if check:
#         inGraph=decClass.gamma
#         if not isinstance(decClass, decstratum):
#             raise ValueError('decClass needs to be decorated stratumclass')
#         if not isinstance(inGraph, StableGraph):
#             raise TypeError('inGraph has to be a stable Graph')
#         if not isinstance(ramification, dict):
#             raise TypeError('ramification has to be a dictionary')
#         if not isinstance(d, (int, Integer)):
#             raise TypeError('degree has to be integer')
#         if not set(ramification.keys()) == set(elementUnion([inGraph.list_markings(i) for i in range(0, len(inGraph._genera))])):
#             raise ValueError('keys of ramification have to be the markings of inGraph')
#         if not isinstance(topGenus, (int, Integer)):
#             raise TypeError('genus of top curve has to be integer')
        
#         for i in ramification.keys():
#             if not isinstance(ramification[i],list):
#                 raise TypeError('all entrys of ramifications have to be lists')
#             if not all([isinstance(ramification[i][j], (int, Integer)) for j in list(range(0, len(ramification[i])))]):
#                 raise TypeError('all entrys of ramification have to be lists of integers')
#             if not sum(ramification[i]) == d:
#                 raise ValueError('ramifications have to sum up to d')

#     occuringCovers=covOverGraphMarkRam(decClass.gamma, ramification, d, connected=True, topGenus=topGenus, check=False, remove=True)

#     sumList=[]
#     for cov in occuringCovers:
#         corClass=decoratedTargetCoverStratumClass(cov, decClass)
#         if sourceForm:
#             sumList.append(corClass.correspDecSourceStratum())
#         else:
#             sumList.append(corClass)
#     return sumList

def cardOfRamAut(inList, check=True):
    r"""
    takes as input a tuple of numbers and returns the cardinality of the automorphism group of this tuple
    """
    if check:
        if not isinstance(inList,list):
            raise TypeError('inList has to be list')
        for i in inList:
            if not isinstance(i, (int, Integer)):
                raise TypeError('entries of inList must be integers')
    #dicEnt has as keys entries of inList and as value how often the appear
    dicEnt={}
    for i in inList:
        if i in dicEnt.keys():
            dicEnt[i]+=1
        else:
            dicEnt[i]=1

    facOfdicEnt=[factorial(j) for j in dicEnt.values()]
    return prod(facOfdicEnt)

def altConnectedHurwitz(g,d,profiles):
    r"""
    computes the alternative Hurwitz number which gives the degree of delta, takes same input as connected_hurwitz.
    This is classical Hurwitz number multiplied with the number auf automorphisms of the ramificatoin tuples.
    """
    #print('called with')
    #print(g)
    #print(d)
    #print(profiles)
    #input('enter to continue')
    sortProfiles=[sorted(pro, reverse=True) for pro in profiles]
    #print(sortProfiles)
    hurNumb=connected_hurwitz(g,d,sortProfiles)[0]
    autCard=[cardOfRamAut(i) for i in profiles] #list of cardinalities of automorphisms of entries of profiles
    #print('hurNumb is')
    #print(hurNumb*prod(autCard))
    return hurNumb*prod(autCard)

def pushpulltest(g,n,d,m,ram):
    r"""
    test for push-pull: takes all stable graphes parametrising boundary strata in Mgnbar up to m edges and computes the pushpull and checks if it is multipliation by degree.
    Returns a list of cases where it went wrong.

    TESTS::
        sage: from admcycles.hurwitz.admcover import *
        sage: pushpulltest(0,5,3,2,{1:[2,1],2:[2,1],3:[3],4:[3],5:[3]})[1] 
        []
        sage: pushpulltest(1,3,3,2,{1:[2,1],2:[2,1],3:[3]})[1]  
        []
        sage: pushpulltest(1,2,4,2,{1:[4],2:[1,1,1,1]})[1]
        []
        sage: pushpulltest(2,1,3,2,{1:[3]})[1] 
        []
    """

    R=TautologicalRing(g,n) #domain
    graphList=[]
    failedList=[]
    correctList=[]
    for i in range(0,m+1):
        graphList=graphList+admcycles.list_strata(g,len(ram),i)
    #print('number of possible graphs:')
    #print(len(graphList))
    h=int(RiemannHurwitz(g,list(ram.values()),d)) #topGenus by Riemann Hurwitz
    #print(h)
    #print(type(h))
    count=0 #counts in how many cases pushpull is correct
    hurNumb=altConnectedHurwitz(g,d,list(ram.values()))
    #print('hur numb computed')
    for gamma in graphList:
        #print(gamma)
        b=R(gamma)
        S=TautologicalAdmRing(h,R._g,R._n,d,ram)
        c=S.delta_pullback(b, check=False)
        e=c.delta_pushforward()
        if e==hurNumb*b:
            count+=1
            #print(c)
            #print('works')
            correctList.append(gamma)
            #input('press enter')
        else:
            #print(c)
            #print(e)
            #print(hurNumb*b)
            #print('doesnt work')
            failedList.append(gamma)
    #print('worked in ' + str(count) + ' out of ' + str(len(graphList)) + ' cases ')
    return((correctList,failedList))

def allrels(g,n,r):
    r"""
    lists all relations as Tautological classes in Mgnbar of degree r
    """
    R=TautologicalRing(g,n)
    gens=R.generators(r) #lists generators
    rels=FZreconstruct(g,n,r)
    outList=[]
    for i in range(rels.nrows()):
        curEl=0
        for j in range(rels.ncols()):
            curEl+=rels[i][j]*gens[j]
        outList.append(curEl)
    return outList

def phipulldeltapushtest(h,g,d,r,ram):
    r"""
    Takes all relations in Mhnbar of degree r, where n is number of marking of top curve. 
    Pulls back to these relations under phi to Admhgndram and pushs forward by delta and checks if this is zero.

    TESTS::
        (second example has non-triv autos)
        sage: from admcycles.hurwitz.admcover import *
        sage: phipulldeltapushtest(1,0,2,1,{1:[2],2:[2],3:[2],4:[2]})
        []
        sage: phipulldeltapushtest(1,0,3,1,{1:[2,1],2:[2,1],3:[3],4:[3]})
        []
        sage: phipulldeltapushtest(2,1,3,1,{1:[2,1],2:[2,1]})
        [] 
    """
    n=sum([len(r) for r in ram.values()])
    rels=allrels(h,n,r)
    #print(rels)
    #print(len(rels))
    #input('this are the relations')
    works=[]
    doesntwork=[]
    i=1
    for el in rels:
        #print('we consider relation ' + str(i) +  ' out of ' + str(len(rels)))
        i+=1
        #print('current element called in testfunction:')
        #print(el)
        S=TautologicalAdmRing(h,g,len(ram.keys()),d,ram)
        pulled=S.phi_pullback(el)
        #print('this is pulled relation')
        #print(pulled)
        #input('this was pulled relation')
        #input('this was phi-pullback computed, enter to continu')
        pushed=pulled.delta_pushforward()
        #print(pushed)
        #input('this was pushed element')
        if pushed == 0:
            #print(pulled)
            #input('works for this element, it was being pulled')

            works.append(el)
        else:
            input('this did not work')
            doesntwork.append(el)
    #print('works in ' + str(len(works))+ ' out of ' + str(len(rels)) + ' cases')
    return doesntwork




# G11 = StableGraph([0, 1, 2], [[1,2,3,6,7], [8,4],[9,5]], [(7,8),(6,9)])
# G12 = StableGraph([0, 1], [[1,2,4],[5,3]],[(4,5)])
# vertices1 = {0:0, 1:1, 2:1}
# halfedges1 = {1:1, 2:2, 3:2, 6:4, 7:4, 8:5, 4:3, 9:5, 5:3}
# ramification1 = {1:3, 2:2, 3:1, 4:1, 5:2, 6:2, 7:1, 8:1, 9:2}
# degree1 = {0:3, 1:1, 2:2}
# Cover1 = AdmissibleCoverGraph(G11,G12,vertices1, halfedges1, ramification1, degree1, 3)

# Gsmooth=StableGraph([1],[[1,2,3]],[])
# ramsmooth={1:[2,1], 2:[2,1], 3:[3]}


# GnonSeperating=StableGraph([0],[[1,2,3,4]],[(1,3)])
# GSeperating=StableGraph([1,1],[[1,2,3],[4,5,6,7]],[(3,4)])
# ramSeperating={1:[2,1],2:[3], 3:[2,1], 4:[2,1], 5:[2,1],6:[2,1], 7:[2,1]}

# G21=StableGraph([0,0,0], [[1,2,3,4,5],[6,8],[7,9]],[(4,6),(5,7)])
# G22=StableGraph([0,0],[[1,2,3],[4,5]],[(3,4)])

# vertices2 = {0:0, 1:1, 2:1}
# halfedges2={1:1,2:1,3:2,4:3,5:3,6:4,7:4,8:5,9:5}
# ramification2={1:2,2:1,3:3,4:2,5:1,6:2,7:1,8:2,9:1}
# degree2={0:3,1:2,2:1}
# Cover2=AdmissibleCoverGraph(G21,G22,vertices2,halfedges2,ramification2,degree2,3)

# glueTarget={4:5}
# gluedSource={6:8,7:9}

# G=glueInCover(Cover2, Cover2, gluedSource, glueTarget,0)

# G31=StableGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,2),(3,4)])
# firstTop=StableGraph([0,0],[[1,2,3],[4,5,6]],[])
# firstDown=StableGraph([0],[[1,2,3]],[])
# firstVertexMap={0:0,1:0}
# firstHalfedgeMap={1:1,2:2,3:3,4:1,5:2,6:3}
# firstRamification={1:1,2:1,3:1,4:2,5:2,6:2}
# firstDegree={0:1,1:2}
# firstGlobalDegree=3
# firstCover=AdmissibleCoverGraph(firstTop, firstDown, firstVertexMap, firstHalfedgeMap, firstRamification, firstDegree, firstGlobalDegree)
# secondTop=StableGraph([1],[[1,2,3,4,5,6]],[])
# secondDown=StableGraph([0],[[4,5,6,7]],[])
# secondVertexMap={0:0}
# secondHalfedgeMap={1:4,2:4,3:5,4:5,5:6,6:7}
# secondRamification={1:1,2:2,3:1,4:2,5:3,6:3}
# secondDegree={0:3}
# secondGlobalDegree=3
# secondCover=AdmissibleCoverGraph(secondTop, secondDown, secondVertexMap, secondHalfedgeMap, secondRamification, secondDegree, secondGlobalDegree)
# covList=[firstCover,secondCover]
# glu={(1,2):[(1,2),(4,5)],(3,4):[(3,1),(6,2)]}
# ramTest={1:[3],2:[3],3:[1,1,1],4:[1,1,1],5:[1,1,1],6:[1,1,1],7:[1,1,1]}
# ramNewTest={5:[1,1,1],6:[1,1,1],7:[1,1,1]}
# G41=StableGraph([0,0,0], [[1,2,3],[4,5,6,7],[8,9,10]],[(1,2),(3,4),(7,8)])
# ramLargeTest={1:[2,1],2:[2,1],3:[3],4:[3],5:[2,1],6:[3],7:[2,1],8:[2,1],9:[2,1],10:[3]}
# ramTesNew={5:[2,1],6:[3],9:[2,1],10:[3]}
# strangeCurRam={5: [2, 1], 6: [3], 9: [2, 1], 10: [3], 1: [2, 1], 2: [2, 1], 3: [3], 4: [3], 7: [2, 1], 8: [2, 1]}

# strangeGraph=StableGraph([2], [[4, 5, 6, 7]], [])
# strangeRamOne={4: [3], 5: [2, 1], 6: [3], 7: [2, 1]}
# strangeRamTwo={5: [2, 1], 6: [2,1], 4: [1,1,1], 7: [1,1, 1]}

# pullbackGraph1=StableGraph([0,0],[[1,2,3,4,9],[5,6,7,8,10]],[(9,10)])
# pullbackGraph2=StableGraph([1,0,0],[[1,2,3,4,9,10,11,13],[5,6,7,8,12,14,15],[9,12,16]],[(13,14),(15,16)])
# pullbackGraph3=StableGraph([1,0,0],[[1,4,6,7,9,11,15],[2,8,10,12,13],[3,5,14,16]],[(13,14),(15,16)])
# pullbackGraph4=StableGraph([2,1],[[1,3,5,6,7,8,9],[2,4,10]],[(9,10)])

# testGraphTarget=StableGraph([0], [[1,2]],[])
# testRam={1:[2,1], 2:[2,1]}

# missedSource=StableGraph([0,0],[[1,3],[2,4]], [])
# missedTarget=testGraphTarget
# missedVertexMap={0:0,1:0}
# #missedHalfedgeMap, ramification, degree, globalDegree

# newTestTarget=StableGraph([1,0],[[1,3,5,7,8,9],[2,4,6,10]], [(5,6),(7,8),(9,10)])
# newTestTarget2=StableGraph([0,0,0],[[1,3,5,7,9],[2,4,6,8,11],[10,12]], [(5,6),(7,8),(9,10),(11,12)])
# newnewRam={1:[2,1], 2:[2,1], 3:[2,1], 4:[2,1]}
# kappaTarget=StableGraph([0,0],[[1,2,5,6,7],[3,4,8]],[(5,6),(7,8)])

# G111=StableGraph([1,2],[[1,2,3,4,6],[5,7]],[(6,7)]) 
# structureGraph= StableGraph([0, 0, 0, 1], [[2, 4, 15], [1, 3, 13, 17], [6, 8, 10, 12, 18], [5, 7, 9, 11, 14, 16]], [(13, 14), (15, 16), (17, 18)])

# exampleDegenerateBase=StableGraph([2,2],[[1,3],[2,4]],[(3,4)])
# exampleSource1=StableGraph([2, 4, 2, 4], [[2, 7], [1, 5], [4, 8], [3, 6]], [(5, 6), (7, 8)])
# exampleVertexMap1={0: 0, 1: 0, 2: 1, 3: 1}
# exampleLegMap1={1: 1, 2: 1, 3: 2, 4: 2, 5: 3, 6: 4, 7: 3, 8: 4}
# exampleRam1={1: 2, 2: 1, 3: 2, 4: 1, 5: 2, 6: 2, 7: 1, 8: 1}
# exampleDegree1={0: 1, 1: 2, 2: 1, 3: 2}
# exampleCover1=AdmissibleCoverGraph(exampleSource1, exampleDegenerateBase, exampleVertexMap1, exampleLegMap1, exampleRam1, exampleDegree1, 3)


#exampleRam={1:[2,1],2:[2,1]}
#exampleCovers=covOverGraphMarkRam(exampleDegenerateBase, exampleRam, 3)

# ramLargeTest2={1:[2,1],2:[2,1],3:[3],4:[3],5:[2,1],6:[3],7:[2,1],8:[2,1],9:[2,1],10:[3]}
# testTarget2=StableGraph([0,0,0], [[1,2,3,11,13,14],[4,5,6,7,12,15],[8,9,10,16]],[(11,12),(13,14),(15,16)])

# testTarget1=StableGraph([0,0],[[4,5,6],[1,2,3]],[(3,4),(5,6)])
# ramLargeTest1={1:[2,1],2:[2,1]}

# A=StableGraph([2,1],[[1,2],[3]],[(2,3)])
# G=StableGraph([1,1,1],[[1,2],[3,4],[5]],[(2,3),(4,5)])

# hnram={1:[3], 2:[3], 3:[3], 4: [3], 5:[2,1], 6:[2,1]}
# hnram3={1:[3], 2:[3], 3:[3], 4: [2,1], 5:[2,1]}
# hnram2={1:[3,1], 2:[4], 3:[2,2], 4: [3,1], 5:[4], 6:[2,2]}

# testInGraph=StableGraph([0,0], [[1,2,3,7,8,9],[4,5,6,10]],[(7,8),(9,10)])

# kappaCover=covOverGraphMarkRam(kappaTarget,newnewRam,3,connected=True)[0]
# kappaPoly=kppoly([([[0,1],[2,1]],{1:2,2:1,7:2}),([[1,0],[0,2]],{2:2,3:1,8:2})],[2,ZZ(1)/3])
# strat=decstratum(kappaCover._source,poly=kappaPoly)
# targetStrat1=decstratum(kappaCover._target, poly=kappaPoly) 
# sourceStrat=decoratedSourceCoverStratumClass(kappaCover,strat)
# targetStrat=decoratedTargetCoverStratumClass(kappaCover,targetStrat1)
# kappaRam={1:[2,1], 2:[2,1], 3:[2,1], 4:[2,1]}

# cohomTarget=StableGraph([1,0],[[1,2,6],[3,4,5,7]],[(6,7)])
# cohomSource=StableGraph([3,1,0],[[1,2,3,10,12],[4,6,8,11],[5,7,9,13]],[(10,11),(12,13)])
# cohomVertexMap={0:0,1:1,2:1}
# cohomHalfedgeMap={1:1,2:2,3:2,4:3,5:3,6:4,7:4,8:5,9:5,10:6,11:7,12:6,13:7}
# cohomramification={1:3,2:2,3:1,4:2,5:1,6:2,7:1,8:2,9:1,10:2,11:2,12:1,13:1}
# cohomDegree={0:3,1:2,2:1}
# cohomGlobalDegree=3
# cohomCov=AdmissibleCoverGraph(cohomSource, cohomTarget, cohomVertexMap, cohomHalfedgeMap, cohomramification, cohomDegree, cohomGlobalDegree)


# rel=allrels(2,2,1)[6]
# relpull=rel.phi_pullback(1,2,2,{1:[2],2:[2]})
# relpush=relpull.delta_pushforward()
# downRels=allrels(1,2,1)

allOverMgn = allOverMhn2




#this works fine:
#R=TautologicalRing(0,5)
#gamma=StableGraph([0,0],[[1,2,3,6],[4,5,7]],[(6,7)])
#b=R(gamma,psi={1:1})  
#c=b.delta_pullback(1,2,{1:[2],2:[2],3:[2],4:[2],5:[1,1]})
#d=c.delta_pushforward()
#is multiplication with 1/2, same is Hurwitz number
#altConnectedHurwitz(0,2,[[2],[2],[2],[2],[1,1]])

#works as well:
#R=TautologicalRing(1,3)
#gamma=StableGraph([0,0],[[1,2,4,6],[3,5,7]],[(4,5),(6,7)])
#b=R(gamma,psi={1:1}) 
#c=b.delta_pullback(2,2,{1:[2],2:[1,1],3:[2]})
#d=c.delta_pushforward()
#is multiplication with 1/2, same is Hurwitz number
#altConnectedHurwitz(1,2,[[2],[2],[1,1]])

#test for phi_pullback
#R=TautologicalRing(1,6) 
#A=StableGraph([0,0],[[1,2,3,7,9],[4,5,6,8,10]],[(7,8),(9,10)])   
#b=R(A,psi={8:1})
#c=b.phi_pullback(0,4,3,{1:[2,1],2:[3],3:[2,1],4:[3]})

#these work
#a=phipulldeltapushtest(1,0,2,1,{1:[2],2:[2],3:[2],4:[2]})   
#a=phipulldeltapushtest(0,0,4,1,{1:[2,1,1],2:[2,1,1],3:[3,1],4:[3,1]}) 
#a=phipulldeltapushtest(0,0,4,1,{1:[2,1,1],2:[2,1,1],3:[3,1],4:[3,1]}) 

#this even has non-trivial coefficients from the automorphisms
#a=phipulldeltapushtest(1,0,3,1,{1:[2,1],2:[2,1],3:[3],4:[3]})
#b=phipulldeltapushtest(3,2,2,2,{})          
#b=phipulldeltapushtest(1,1,3,1,{1:[1,1,1],2:[1,1,1]})      
#a=phipulldeltapushtest(1,0,2,2,{1:[2],2:[2],3:[2],4:[2]})  
#b=phipulldeltapushtest(2,1,3,1,{1:[2,1],2:[2,1],3:[1,1,1],4:[1,1,1]})   
#b=phipulldeltapushtest(2,1,3,1,{1:[2,1],2:[2,1]})
#b=phipulldeltapushtest(4,2,3,2,{})
#b=phipulldeltapushtest(5,2,3,2,{1:[3]})                                                                                                                               

#too big:
#a=phipulldeltapushtest(1,0,3,2,{1:[2,1],2:[2,1],3:[3],4:[3]})
        # sage: phipulldeltapushtest(1,1,3,1,{1:[1,1,1],2:[1,1,1]})
        # []   
        # sage: phipulldeltapushtest(1,0,2,2,{1:[2],2:[2],3:[2],4:[2]})
        # []
        # sage: phipulldeltapushtest(2,1,3,1,{1:[2,1],2:[2,1],3:[1,1,1],4:[1,1,1]})
        # []
        # sage: phipulldeltapushtest(2,1,3,1,{1:[2,1],2:[2,1]})
        # []
        # sage: phipulldeltapushtest(4,2,3,2,{})
        # []
        # sage: phipulldeltapushtest(5,2,3,2,{1:[3]})
        # []

        #         #this even has non-trivial coefficients from the automorphisms
        # sage: phipulldeltapushtest(1,0,3,1,{1:[2,1],2:[2,1],3:[3],4:[3]})
        # []
        # sage: phipulldeltapushtest(3,2,2,2,{})
        # [] 
       #         sage: phipulldeltapushtest(0,0,4,1,{1:[2,1,1],2:[2,1,1],3:[3,1],4:[3,1]}) 
        #[]   