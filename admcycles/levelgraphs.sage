#!  /usr/local/bin/sage

from admcycles import *
from copy import deepcopy

class LevelGraph(stgraph):
    r"""
    Create a (stable) level graph.

    Extends admcycles stgraph to represent a level graph as a stdgraph,
    i.e. a list of genera, a list of legs and a list of edges, plus a list of
    poleorders for each leg and a list of levels for each vertex.

    Note that the class will warn if the data is not admissible, i.e. if the
    graph is not stable or the pole orders at separating nodes across levels do
    not add up to -2 or -1 on the same level.

    TODO : Implement check for grc and residues in general...

    INPUT:

    genera : list
        List of genera of the vertices of length m.
    legs : list
        List of length m, where ith entry is list of legs attached to vertex i.
        By convention, legs are unique positive integers.
    edges : list
        List of edges of the graph. Each edge is a 2-tuple of legs.
    poleorders : list
        List of order of the zero (+) or pole (-) at each leg. The ith element
        of the list corresponds to the order at the leg with the marking i+1
        (because lists start at 0 and the legs are positive integers).
    levels : list
        List of length m, where the ith entry corresponds to the level of
        vertex i.
        By convention, top level is 0 and levels go down by 1, in particular
        they are NEGATIVE numbers!

    EXAMPLES:

    Creating a level graph with three components on different levels of genus 1,
    3 and 0. The bottom level has a horizontal node.

    sage: G = LevelGraph([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[2,-2,0,6,-2,0,-1,-1,0],[0,-1,-2]); G
    [1, 3, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9]] [(2, 3), (5, 6), (7, 8)] [2, -2, 0, 6, -2, 0, -1, -1, 0] [0, -1, -2]

    We get a warning if the pole orders don't add up on each component:

    sage: G = LevelGraph([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[0,-2,0,10,-2,0,-1,-1,0],[0,-1,-2]); G
    Warning: Component 0 orders add up to -2 but component is of genus 1
    Warning: Illegal orders!
    [1, 3, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9]] [(2, 3), (5, 6), (7, 8)] [0, -2, 0, 10, -2, 0, -1, -1, 0] [0, -1, -2]

    We get a warning if the graph has non-stable components:

    sage: G = LevelGraph([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[2,-2,0,6,-2,0,-1,-1,0,-2],[0,-1,-2,-3]); G
    Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
    Warning: Graph not stable!
    [1, 3, 0, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]] [(2, 3), (5, 6), (7, 8), (9, 10)] [2, -2, 0, 6, -2, 0, -1, -1, 0, -2] [0, -1, -2, -3]
    """
    def __init__(self,genera,legs,edges,poleorders,levels):
        stgraph.__init__(self,genera,legs,edges)
        self.poleorders = poleorders
        # we sort the pole orders into a dictionary of the form
        # leg marking : pole order
        self.orderdict = self.gen_orderdict()
        self.levels = levels # what is the best way to encode them??
        # maxlevel is named a bit misleading, as it is the LOWEST level
        # (the max of the absolute values...)
        self.maxlevel = max([abs(l) for l in self.levels])
        self.k = 1 # in case we want to implement k-differentials
        self.checkadmissible()

    def __repr__(self):
        return (repr(self.genera)+ ' ' + repr(self.legs) + ' '
                + repr(self.edges) + ' ' + repr(self.poleorders) + ' '
                + repr(self.levels))

    ##########################################################
    #### Interface:
    ####   --- provide a series of methods that translate various data
    ####   (maybe this can be optimised by smart caching later...)
    #### up to now, we have:
    ####    * levelofvertex :
    ####            INPUT : index of genera
    ####            returns : level number (negative)
    ####    * levelofleg :
    ####            INPUT : leg label (given as positive integer)
    ####            returns : level number (negative)
    ####    * orderofleg :
    ####            INPUT : leg label (given as positive integer)
    ####            returns : poleorder (integer)
    ####    * ordersonvertex :
    ####            INPUT : index of genera
    ####            returns : list of poleorders (integers)
    ####    * verticesonlevel :
    ####            INPUT : level number (negative)
    ####            returns : list of indices of genera
    ####    * edgesatvertex :
    ####            INPUT : index of genera
    ####            returns : list of edges
    ####    * legsatvertex :
    ####            INPUT : index of genera
    ####            returns : list of legs
    ####    * genus :
    ####            INPUT : index of genera
    ####            returns : genus
    ####    * edgesatlevel :
    ####            INPUT : level number (negative)
    ####            returns : list of edges going up from that level (or horizontal)
    ####    * horizontaledgesatlevel :
    ####            INPUT : level number (negative)
    ####            returns : list of horizontal edges
    #########################################################
    def levelofvertex(self,v):
        return self.levels[v]
    def levelofleg(self,leg):
        return self.levelofvertex(self.vertex(leg))
    def orderatleg(self,leg):
        return self.orderdict[leg]
    def ordersonvertex(self,v):
        return [self.orderatleg(leg) for leg in self.legs[v]]
    def verticesonlevel(self,level):
        return [v for v in range(self.numvert()) if self.levelofvertex(v) == level]
    def edgesatvertex(self,v):
        return [e for e in self.edges if self.vertex(e[0]) == v]
    def legsatvertex(self,v):
        return self.legs[v]
    def genus(self,v):
        return self.genera[v]
    def edgesatlevel(self,level):
        return [e for e in self.edges if self.levelofleg(e[1]) == level]
    def horizontaledgesatlevel(self,level):
        return [e for e in self.edgesatlevel(level) if self.is_horizontal(e)]
    #########################################################
    #### end interface
    #########################################################

    #########################################################
    #### Checks
    #########################################################
    def checkadmissible(self):
        """
        Run all kinds of checks on the level graph. Currently:
         * Check if orders on each komponent add up to k*(2g-2)
         * Check if graph is stable
         * Check if orders at edges sum to -2
         * Check if orders respect level crossing
        """
        admissible = True
        if not self.checkorders():
            print "Warning: Illegal orders!"
            admissible = False
        if not self.isstable():
            print "Warning: Graph not stable!"
            admissible = False
        if not self.checkedgeorders():
            print "Warning: Illegal orders at a node!"
            admissible = False
        return admissible

    def checkorders(self):
        """
        Check if the orders add up to k*(2g-2) on each component.
        """
        for v in range(self.numvert()):
            g = self.genus(v)
            if sum(self.ordersonvertex(v)) != self.k*(2*g-2):
                print ("Warning: Component " + repr(v) + " orders add up to " +
                        repr(sum(self.ordersonvertex(v))) +
                        " but component is of genus " + repr(g))
                return False
        return True

    def isstable(self):
        """
        Check if graph is stable.
        """
        for v in range(self.numvert()):
            if 3*self.genus(v) - 3 + len(self.legsatvertex(v)) < 0:
                print("Warning: Component " + repr(v) + " is not stable: g = "
                        + repr(self.genus(v)) + " but only "
                        + repr(len(self.legsatvertex(v))) + " leg(s)!")
                return False
        return True

    def checkedgeorders(self):
        """
        Check that the orders at nodes (i.e. edges) sum to -1 and that lower
        level has lower order.
        """
        for e in self.edges:
            orders = self.orderatleg(e[0]) + self.orderatleg(e[1])
            if orders != -2:
                print ("Warning: Orders at edge " + repr(e) + " add up to " +
                        repr(orders) + " instead of -2!")
                return False
            # if the pole order at e[0] is > the poleorder at e[1], e[0] should be on a higher level than e[1]
            if self.orderatleg(e[0]) > self.orderatleg(e[1]) and self.levelofleg(e[0]) <= self.levelofleg(e[1]):
                print ("Warning: Orders at edge " + repr(e) +
                        " do not respect level crossing!")
                return False
            # dual check
            if self.orderatleg(e[1]) > self.orderatleg(e[0]) and self.levelofleg(e[1]) <= self.levelofleg(e[0]):
                print ("Warning: Orders at edge " + repr(e) +
                        " do not respect level crossing!")
                return False
        return True

    #################################################################
    ### End checks
    #################################################################

    def is_horizontal(self,e):
        """
        Check if edge e is a horizontal edge.
        """
        if not (e in self.edges):
            print ("Warning: " + repr(e) + " is not an edge of this graph!")
            return False
        if self.levelofleg(e[0]) == self.levelofleg(e[1]):
            return True
        else:
            return False

    def gen_orderdict(self):
        """
        Generate the dictionary leg label : pole order.
        To do this, we bring the legs in order and match them up with the
        (original) list of pole orders.
        """
        sortedlegs = sorted(flatten(self.legs))
        if len(sortedlegs) != len(self.poleorders):
            raise ValueError("Numbers of legs and pole orders do not agree!"+
                    " Legs: " + repr(len(sortedlegs)) + " Pole orders: " + repr(len(self.poleorders)))
        return { sortedlegs[i] : self.poleorders[i] for i in range(len(sortedlegs)) }

    # overloaded from admcycles
    def tidy_up(self):
        """
        Make sure everything is in order, in particular:
        * edges respect markings
        * maxleg is fine
        * maxlevel is fine
        * orderdict is fine
        """
        for e in self.edges:
            if e[0] > e[1]:
                e = (e[1],e[0])
        self.maxleg = max([max(j+[0]) for j in self.legs])
        self.maxlevel = max([abs(l) for l in self.levels])
        self.orderdict = self.gen_orderdict()

    def squishhorizontal(self,e):
        """
        Squish the horizontal edge e and return the new graph.
        """
        if not self.is_horizontal(e):
            print ("Warning: " + repr(e) + " is not a horizontal edge -- Not contracting.")
            return self

        v = self.vertex(e[0])
        w = self.vertex(e[1])
        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        if v == w:
            # --horizontal loop getting contracted---
            # add genus to node:
            newgenera[v] += 1
        else:
            # --horizontal edge getting contracted---
            # transfer genus and legs from w to v:
            newgenera[v] += newgenera[w]
            newlegs[v] += newlegs[w]
            # remove all traces of w
            newgenera.pop(w)
            newlegs.pop(w)
            newlevels.pop(w)
        # remove edge:
        newedges.remove(e)
        # remove legs
        newlegs[v].remove(e[0])
        newlegs[v].remove(e[1])
        # remove poleorders
        # not too happy with this yet :/
        sortedlegs = sorted(self.orderdict)
        newpoleorders.pop(sortedlegs.index(e[1]))
        newpoleorders.pop(sortedlegs.index(e[0]))

        return LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels)
