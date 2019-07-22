#!  /usr/local/bin/sage

from admcycles import *
from copy import deepcopy
import time

# graphics:
from sage.repl.rich_output.pretty_print import show
from sage.plot.polygon import polygon2d
from sage.plot.text import text
from sage.plot.bezier_path import bezier_path
from sage.plot.line import line
from sage.plot.circle import circle

class LevelGraph(stgraph):
    r"""
    Create a (stable) level graph.

    Extends admcycles stgraph to represent a level graph as a stdgraph,
    i.e. a list of genera, a list of legs and a list of edges, plus a list of
    poleorders for each leg and a list of levels for each vertex.

    Note that the class will warn if the data is not admissible, i.e. if the
    graph is not stable or the pole orders at separating nodes across levels do
    not add up to -2 or -1 on the same level.

    NOTE: In practice, you probably don't want to call this class directly
    but use the class Stratum to generate LevelGraphs automatically.

    INPUT:

    genera : list
        List of genera of the vertices of length m.
    legs : list
        List of length m, where ith entry is list of legs attached to vertex i.
        By convention, legs are unique positive integers.
    edges : list
        List of edges of the graph. Each edge is a 2-tuple of legs.
    poleorders : dictionary
        Dictionary of the form leg number : poleorder
    levels : list
        List of length m, where the ith entry corresponds to the level of
        vertex i.
        By convention, top level is 0 and levels go down by 1, in particular
        they are NEGATIVE numbers!
    quiet : optional boolean (default = False)
        Suppresses most error messages.

    ALTERNATIVELY, the pole orders can be supplied as a list by calling
    LevelGraph.fromPOlist:
    poleorders : list
        List of order of the zero (+) or pole (-) at each leg. The ith element
        of the list corresponds to the order at the leg with the marking i+1
        (because lists start at 0 and the legs are positive integers).

    EXAMPLES:

    Creating a level graph with three components on different levels of genus 1,
    3 and 0. The bottom level has a horizontal node.

    sage: G = LevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[2,-2,0,6,-2,0,-1,-1,0],[-2,-1,0]); G
    [1, 3, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9]] [(2, 3), (5, 6), (7, 8)] {1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0} [-2, -1, 0]

    We get a warning if the pole orders don't add up on each component:

    sage: G = LevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[0,-2,0,10,-2,0,-1,-1,0],[-2,-1,0]); G
    Warning: Component 0 orders add up to -2 but component is of genus 1
    Warning: Illegal orders!
    [1, 3, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9]] [(2, 3), (5, 6), (7, 8)] {1: 0, 2: -2, 3: 0, 4: 10, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0} [-2, -1, 0]

    We get a warning if the graph has non-stable components:

    sage: G = LevelGraph.fromPOlist([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[2,-2,0,6,-2,0,-1,-1,0,-2],[-3,-2,0,-1]); G
    Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
    Warning: Graph not stable!
    [1, 3, 0, 0] [[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]] [(2, 3), (5, 6), (7, 8), (9, 10)] {1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0, 10: -2} [-3, -2, 0, -1]
    """
    def __init__(self,genera,legs,edges,poleorders,levels,quiet=False):
        stgraph.__init__(self,genera,legs,edges)
        self.poleorders = poleorders
        self.levels = levels
        self.k = 1 # in case we want to implement k-differentials
        self._parent_stratum = None
        self.tidy_up() # initiate some things and make sure all is in order
        self.checkadmissible(quiet)

    @classmethod
    def fromPOlist(cls,genera,legs,edges,poleordersaslist,levels,quiet=False):
        """
        This gives a LevelGraph where the poleorders are given as a list, not
        directly as a dictionary.
        """
        # translate poleorder list to dictionary:
        sortedlegs = sorted(flatten(legs))
        if len(sortedlegs) != len(poleordersaslist):
             raise ValueError("Numbers of legs and pole orders do not agree!"+
                            " Legs: " + repr(len(sortedlegs)) +
                            " Pole orders: " + repr(len(poleordersaslist)))
        poleorderdict = { sortedlegs[i] : poleordersaslist[i] for i in range(len(sortedlegs)) }
        return cls(genera,legs,edges,poleorderdict,levels,quiet)

    @classmethod
    def insideStratum(cls,genera,legs,edges,poleorders,levels,quiet=False,stratum=None):
        G = cls(genera,legs,edges,poleorders,levels,False)
        G._parent_stratum = stratum
        return G

    def adopt(self,stratum):
        self._parent_stratum = stratum

    def __repr__(self):
        return "LevelGraph("+self.input_as_string()+")"
    def __str__(self):
        return ("LevelGraph " + repr(self.genera)+ ' ' + repr(self.legs) + ' '
                + repr(self.edges) + ' ' + repr(self.poleorders) + ' '
                + repr(self.levels))
    def input_as_string(self):
        """
        return a string that can be given as argument to __init__ to give self
        """
        return (repr(self.genera)+ ',' + repr(self.legs) + ','
                + repr(self.edges) + ',' + repr(self.poleorders) + ','
                + repr(self.levels)+',True')
    def __eq__(self,other):
        if not isinstance(other,LevelGraph):
            return False
        return (self.genera==other.genera) and (self.levels == other.levels) and (self.legs == other.legs) and (self.edges==other.edges) and (self.poleorders == other.poleorders)

    ##########################################################
    #### Interface:
    ####   --- provide a series of methods that translate various data
    ####   (maybe this can be optimised by smart caching later, so only
    ####    these should be used...)
    #### up to now, we have:
    ####    * vertex : (overloaded from admcycles)
    ####            INPUT : leg
    ####            returns : vertex of leg (index of genera)
    ####    * vertex_list :
    ####            returns : list of vertices (index of genera)
    ####    * edges_list :
    ####            returns : list of edges
    ####    * prongs_list :
    ####            returns : list of tuples (edge,prong)
    ####    * levelofvertex :
    ####            INPUT : index of genera
    ####            returns : level number (negative)
    ####    * levelofleg :
    ####            INPUT : leg label (given as positive integer)
    ####            returns : level number (negative)
    ####    * orderatleg :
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
    ####    * simplepolesatvertex :
    ####            INPUT : index of genera
    ####            returns : list of legs with pole order -1
    ####    * genus :
    ####            INPUT : index of genera
    ####            returns : genus
    ####    * codim :
    ####            returns : codimension
    ####    * edgesatlevel :
    ####            INPUT : level number (negative)
    ####            returns : list of edges with at least one node at that level (or horizontal)
    ####    * horizontaledgesatlevel :
    ####            INPUT : level number (negative)
    ####            returns : list of horizontal edges
    ####    * prong :
    ####            INPUT : edge
    ####            returns : prong order at edge
    ####    * nextlowerlevel :
    ####            INPUT : level number
    ####            returns : level number of next lower level
    ####    * lowest_level :
    ####            returns : level number of lowest level
    ####    * lowest_vertex :
    ####            returns : (a) vertex on lowest level
    ####    * renameleg :
    ####            INPUT : oldlegnumber, newlegnumber
    ####            returns : boolean success
    ####    * is_horizontal :
    ####            INPUT : edge (or none for whole graph)
    ####            returns : boolean success
    ####    * has_loop :
    ####            INPUT : vertex
    ####            returns : boolean success
    ####    * renumbervertex :
    ####            INPUT : oldvertexindex, newvertexindex
    ####            returns : boolean success
    ####    * newleg :
    ####            INPUT : vertex, pole order
    ####            returns : number of new leg (~ maxleg + 1)
    ####    * edgesgoingupfromlevel :
    ####            INPUT : level
    ####            returns : list of edges with e[1] on level
    ####    * verticesabove :
    ####            INPUT : level
    ####            returns : list of vertices with level > l
    ####    * edgesabove :
    ####            INPUT : level
    ####            returns : list of edges with level of each vertex > l
    ####    * crosseslevel :
    ####            INPUT : edge, level
    ####            returns : boolean
    ####    * edgesgoingpastlevel :
    ####            INPUT : level
    ####            returns : list of edges with start level > l and
    ####                      end level < l
    ####    * pointtype :
    ####            INPUT : order (integer)
    ####            returns : pole/marked point/zero (string)
    ####    * automorphisms :
    ####            returns : list of automorphisms of self
    ####    * is_meromorphic :
    ####            returns : boolean (check for pole among marked points)
    ####    * highestorderpole :
    ####            INPUT : vertex
    ####            returns : leg name (at v) or -1 if none found
    #########################################################
    def vertex(self,leg):
        return self.legdict[leg]
    def vertex_list(self):
        return list(range(len(self.genera)))
    def edges_list(self):
        return self.edges
    def prongs_list(self):
        return [(e,p) for e,p in self.prongs.items()]
    def levelofvertex(self,v):
        return self.levels[v]
    def levelofleg(self,leg):
        return self.levelofvertex(self.vertex(leg))
    def orderatleg(self,leg):
        return self.poleorders[leg]
    def ordersonvertex(self,v):
        return [self.orderatleg(leg) for leg in self.legsatvertex(v)]
    def verticesonlevel(self,level):
        return [v for v in range(self.numvert()) if self.levelofvertex(v) == level]
    def edgesatvertex(self,v):
        return [e for e in self.edges if self.vertex(e[0]) == v or
                                        self.vertex(e[1]) == v]
    def legsatvertex(self,v):
        return self.legs[v]
    def is_halfedge(self,leg):
        """
        Check if leg has an edge attached to it.
        """
        for e in self.edges:
            if e[0] == leg or e[1] == leg:
                return True
        return False
    def simplepolesatvertex(self,v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) == -1]
    def genus(self,v=None):
        """
        Return the genus of vertex v.
        If v==None, return genus of the complete LevelGraph.
        """
        if v == None:
            return self.g() # from admcycles
        else:
            return self.genera[v]
    def numberoflevels(self):
        return len(set(self.levels))
    def codim(self):
        """
        Return the codim = No. of levels of self + horizontal edges.
        """
        return (self.numberoflevels() - 1
                    + len([e for e in self.edges if self.is_horizontal(e)]))
    def edgesatlevel(self,level):
        """
        Return list of edges with at least one node at level.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) == level or
                                        self.levelofleg(e[1]) == level]
    def horizontaledgesatlevel(self,level):
        return [e for e in self.edgesatlevel(level) if self.is_horizontal(e)]
    def prong(self,e):
        """
        The prong order is the pole order of the higher-level pole +1
        """
        if self.levelofleg(e[0]) > self.levelofleg(e[1]):
            return self.orderatleg(e[0]) + 1
        else:
            return self.orderatleg(e[1]) + 1
    def nextlowerlevel(self,l):
        """
        Return the next lower level number or  False if no legal level
        (e.g. lowest level) is given as input.

        Point of discussion: Is it better to tidy up the level numbers
        to be directly ascending or not?

        Pro tidy: * this becomes obsolete ;)
                  * easier to check isomorphisms?
        Con tidy: * we "see" where we came from
                  * easier to undo/glue back in after cutting
        """
        try:
            llindex = self.sortedlevels.index(l) - 1
        except ValueError:
            return False
        if llindex == -1:
            return False
        else:
            return self.sortedlevels[llindex]
    def internal_level_number(self,i):
        """
        Return the internal i-th level, e.g.

        self.levels = [0,-2,-5,-3]

        then

        internal_level_number(0) is 0
        internal_level_number(1) is -2
        internal_level_number(2) is -3
        internal_level_number(3) is -4

        Returns None if the level does not exist.
        """
        reference_levels = list(reversed(sorted(list(set(self.levels)))))
        i = abs(i)
        if i >= len(reference_levels):
            return None
        else:
            return reference_levels[i]
    def level_number(self,l):
        """
        Return the relative level number (positive!) of l, e.g.

        self.levels = [0,-2,-5,-3]

        then

        level_number(0) is 0
        level_number(-2) is 1
        level_number(-3) is 2
        level_number(-5) is 3

        Returns None if the level does not exist.
        """
        reference_levels = list(reversed(sorted(list(set(self.levels)))))
        try:
            return reference_levels.index(l)
        except ValueError:
            return None
    def is_long(self,e):
        """
        Check if edge e is long, i.e. passes through more than one level.
        """
        return abs(self.level_number(self.levelofleg(e[0])) - self.level_number(self.levelofleg(e[1]))) > 1
    def has_long_edge(self):
        for e in self.edges:
            if self.is_long(e):
                return True
        return False
    def lowest_level(self):
        return self.sortedlevels[0]
    def lowest_vertex(self):
        """
        Return (a) vertex on lowest level.
        """
        return self.verticesonlevel(self.lowest_level())[0]
    def renameleg(self,l,lnew):
        """
        Replace leg l by lnew.
        Note that this affects the names of edges and poleorders.

        Todo: Maybe this is better/more effective with a dictionary as in
        admcycles? (But then checking is more subtle...)
        """
        if lnew in self.leglist:
            print "Error: leg", lnew, "is already a leg: ", self.legs
            print "No replacement made!"
            return False
        elif l not in self.leglist:
            print "Error: leg", l, "not a leg: ", self.legs
            print "No replacement made!"
            return False
        else:
            v = self.vertex(l)
            i = self.legs[v].index(l)
            self.legs[v][i] = lnew
            # check edges:
            for i, e in enumerate(self.edges):
                # note that start and end edge must be distinct!
                if e[0] == l:
                    self.edges[i] = (lnew,e[1])
                elif e[1] == l:
                    self.edges[i] = (e[0],lnew)
            # "move" poleorder
            self.poleorders[lnew] = self.poleorders[l]
            del self.poleorders[l]
            # clean up
            self.tidy_up()
            return True
    def is_horizontal(self,e=None):
        """
        Check if edge e is a horizontal edge or if self has a horizontal edge.
        """
        if e == None:
            for e in self.edges:
                if self.is_horizontal(e):
                    return True
            return False
        if not (e in self.edges):
            print ("Warning: " + repr(e) + " is not an edge of this graph!")
            return False
        if self.levelofleg(e[0]) == self.levelofleg(e[1]):
            return True
        else:
            return False
    def has_loop(self,v):
        """
        Check if vertex v has a loop.
        """
        for e in self.edgesatvertex(v):
            if self.vertex(e[0]) == self.vertex(e[1]):
                return True
        return False
    def renumbervertex(self,i,j):
        """
        Switch vertices at place i and j.
        Note that this afffects the numbering of levels and legs.
        """
        # if i not in range(len(self.genera)):
        #     print "Error: no vertex", i, "Vertices:", self.genera
        #     print "No replacement made!"
        #     return False
        # elif j not in range(len(self.genera)):
        #     print "Error: no vertex", j, "Vertices:", self.genera
        #     print "No replacement made!"
        #     return False
        # else:
        # vertices
        temp = self.genera[i]
        self.genera[i] = self.genera[j]
        self.genera[j] = temp
        # legs
        temp = self.legs[i]
        self.legs[i] = self.legs[j]
        self.legs[j] = temp
        # levels
        temp = self.levels[i]
        self.levels[i] = self.levels[j]
        self.levels[j] = temp
        return True
    def newleg(self,v,p):
        """
        Add a new leg with pole order p at vertex v.
        Returns number of new leg (essentially maxleg + 1).
        """
        leg = self.maxleg + 1
        self.legs[v] += [leg]
        self.poleorders[leg] = p
        self.tidy_up()
        return leg
    def edgesgoingupfromlevel(self,l):
        """
        Return the edges going up from level l.

        This uses that e[0] is not on a lower level than e[1]!
        (ensured by tidy_up??)
        """
        return [e for e in self.edges if self.levelofleg(e[1])==l and
                                        not self.is_horizontal(e)]
    def verticesabove(self,l):
        """
        Return list of all vertices above level l.
        """
        return [v for v in range(len(self.genera)) if self.levelofvertex(v) > l]
    def edgesabove(self,l):
        """
        Return a list of all edges above level l, i.e. start and end vertex
        have level > l.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) > l
                                        and self.levelofleg(e[1]) > l]
    def crosseslevel(self,e,l):
        """
        Check if e crosses level l (i.e. starts > l and ends <= l)
        """
        return self.levelofleg(e[0]) > l and self.levelofleg(e[1]) <= l
    def edgesgoingpastlevel(self,l):
        """
        Return list of edges that go from above level l to below level l.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) > l
                                        and self.levelofleg(e[1]) < l]
    def pointtype(self,order):
        if order < 0:
            return "pole"
        elif order == 0:
            return "marked point"
        else:
            return "zero"
    def automorphisms(self):
        """
        Return list of automorphisms of self.

        Todo: not really sure which ones these are exactly ;) Discuss...
        """
        (success,auto) = self.is_isomorphic(self,adddata=True)
        return auto
    def is_meromorphic(self):
        """
        Returns True iff at least one of the MARKED POINTS is a pole.
        """
        if len([l for l in self.list_markings() if self.orderatleg(l) < 0]) > 0:
            return True
        else:
            return False
    def highestorderpole(self,v):
        """
        Returns the leg with the highest order free pole at v, -1 if no poles found.
        """
        minorder = 0
        leg = -1
        for l in self.list_markings(v):
            if self.orderatleg(l) < minorder:
                minorder = self.orderatleg(l)
                leg = l
        return leg
    #########################################################
    #### end interface
    #########################################################

    #########################################################
    #### Checks
    #########################################################
    def checkadmissible(self,quiet=False):
        """
        Run all kinds of checks on the level graph. Currently:
         * Check if orders on each komponent add up to k*(2g-2)
         * Check if graph is stable
         * Check if orders at edges sum to -2
         * Check if orders respect level crossing
        """
        admissible = True
        if not self.checkorders(quiet):
            if not quiet:
                print "Warning: Illegal orders!"
            admissible = False
        if not self.is_stable(quiet):
            if not quiet:
                print "Warning: Graph not stable!"
            admissible = False
        if not self.checkedgeorders(quiet):
            if not quiet:
                print "Warning: Illegal orders at a node!"
            admissible = False
        return admissible

    def checkorders(self,quiet=False):
        """
        Check if the orders add up to k*(2g-2) on each component.
        """
        for v, g in enumerate(self.genera):
            if sum(self.ordersonvertex(v)) != self.k*(2*g-2):
                if not quiet:
                    print ("Warning: Component " + repr(v) + " orders add up to " +
                        repr(sum(self.ordersonvertex(v))) +
                        " but component is of genus " + repr(g))
                return False
        return True

    def is_stable(self,quiet=False):
        """
        Check if graph is stable.
        """
        # total graph:
        e = 2*self.genus() - 2 + len(self.leglist)
        if e < 0:
            if not quiet:
                print ("Warning: Total graph not stable! 2g-2+n = " + repr(e))
            return False

        # components:
        for v in range(self.numvert()):
            if 3*self.genus(v) - 3 + len(self.legsatvertex(v)) < 0:
                if not quiet:
                    print("Warning: Component " + repr(v) + " is not stable: g = "
                        + repr(self.genus(v)) + " but only "
                        + repr(len(self.legsatvertex(v))) + " leg(s)!")
                return False
        return True

    def checkedgeorders(self,quiet=False):
        """
        Check that the orders at nodes (i.e. edges) sum to -1 and that lower
        level has lower order.
        """
        for e in self.edges:
            orders = self.orderatleg(e[0]) + self.orderatleg(e[1])
            if orders != -2:
                if not quiet:
                    print ("Warning: Orders at edge " + repr(e) + " add up to " +
                        repr(orders) + " instead of -2!")
                return False
            # iff the pole order at e[0] is > the poleorder at e[1], e[0] should be on a higher level than e[1]
            if (sign(self.orderatleg(e[0]) - self.orderatleg(e[1]))
                    != sign(self.levelofleg(e[0]) - self.levelofleg(e[1]))):
                if not quiet:
                    print ("Warning: Orders at edge " + repr(e) +
                        " do not respect level crossing!")
                    print "Poleorders are", (self.orderatleg(e[0]),self.orderatleg(e[1])), "but levels are",  (self.levelofleg(e[0]),self.levelofleg(e[1]))
                return False
        return True

    #################################################################
    ### End checks
    #################################################################

    #################################################################
    ### Cleanup functions
    #################################################################
    def _clean_poleorders(self):
        """
        Remove any poleorders that don't belong to legs.
        """
        if len(self.leglist) != len(self.poleorders):
            raise ValueError("Numbers of legs and pole orders do not agree!"+
                    " Legs: " + repr(len(self.leglist)) +
                    " Pole orders: " + repr(len(self.poleorders)))
        for l in self.poleorders:
            if not l in self.leglist:
                del self.poleorders[l]

    def _gen_prongs(self):
        """
        Generate the dictionary edge : prong order.
        The prong order is the pole order of the higher-level pole +1
        """
        return { e : self.prong(e) for e in self.edges }

    def _sort_levels(self):
        """
        Make sure levels are 0,-1,-2,...
        """
        sorted_levels = list(reversed(sorted(self.levels)))
        set_levels = set(self.levels)
        if sorted_levels == self.levels:
            if set_levels == set(range(-self.maxlevel,1)):
                return True
            # rename
            ordered_levels = list(reversed(sorted(list(set_levels))))
            levelmap = { ordered_levels[i]:-i for i in range(len(set_levels)) }
            self.levels = [levelmap[l] for l in self.levels]
            return True
        else:
            # reorder
            for i in range(1,len(self.levels)):
                j = i
                while j > 0 and self.levels[j] > self.levels[j-1]:
                    self.renumbervertex(j,j-1)
                    j -= 1
            return self._sort_levels()

    # overloaded from admcycles
    def tidy_up(self):
        """
        Make sure everything is in order, in particular:
        * sortedlevels is fine
        * leglist is fine
        * legdict is fine
        * maxleg is fine
        * maxlevel is fine
        * prongs are fine
        * edges respect level structure
        * only poleorders for legs that exist
        * underlying graph is fine
        """
        self.sortedlevels = sorted(self.levels)
        # legs is a nested list:
        self.leglist = flatten(self.legs)
        # legs as dictionary
        self.legdict = { l:v for v in range(len(self.genera))
                             for l in self.legs[v] }
        self.maxleg = max([max(j+[0]) for j in self.legs])
        # maxlevel is named a bit misleading, as it is the LOWEST level
        # (the max of the absolute values...)
        self.maxlevel = max([abs(l) for l in self.levels])
        # the prong orders are stored in a dictionary edge : prong order
        self.prongs = self._gen_prongs()
        # make sure that e[0] is not of lower level than e[1]
        for i, e in enumerate(self.edges):
            if self.levelofleg(e[0]) < self.levelofleg(e[1]):
                self.edges[i] = (e[1],e[0])
        self._clean_poleorders()
        # construct the "underlying graph" (as a sage graph)
        # the edges are labeled by their "real" name
        self.underlying_graph = Graph([self.genera,
                    [(self.vertex(e[0]),self.vertex(e[1]),e)
                                        for e in self.edges]],
                    format='vertices_and_edges', loops=True, multiedges=True)

    #################################################################
    #### Extract a subgraph
    #################################################################
    def extract(self,vertices,edges):
        """
        Extract the subgraph of self (as a LevelGraph) consisting of vertices
        (as list of indices) and edges (as list of edges).

        Returns the levelgraph consisting of vertices, edges and all legs on
        vertices (of self) with their original poleorders and the original
        level structure.

        TODO: add checks?
        """
        newvertices = deepcopy([self.genera[i] for i in vertices])
        newlegs = deepcopy([self.legs[i] for i in vertices])
        newedges = deepcopy(edges)
        newpoleorders = deepcopy({l : self.orderatleg(l)
                                    for l in flatten(newlegs)})
        newlevels = deepcopy([self.levels[i] for i in vertices])
        return LevelGraph(newvertices,newlegs,newedges,newpoleorders,newlevels)

    def levelGraph_from_subgraph(self,G):
        """
        Returns the LevelGraph associated to a subgraph of underlying_graph
        (with the level structure induced by self)
        """
        return self.extract(G.vertices(),G.edge_labels())

    def stratum_from_level(self,l):
        """
        Return the LevelStratum at (relative) level l.
        """
        if self.is_horizontal():
            print "Error: Cannot extract levels of a graph with horizontal edges!"
            return None
        internal_l = self.internal_level_number(l)
        vv = self.verticesonlevel(internal_l)
        legs_on_level = []
        sigs = []
        res_cond = []
        leg_dict = {}
        # stackiness = self.orbifoldorder() # this can slow things down, maybe remove?
        ee = self.edgesgoingupfromlevel(internal_l)
        G = self.underlying_graph.subgraph(self.verticesabove(internal_l))
        conn_comp = G.connected_components_subgraphs()
        for i,v in enumerate(vv):
            legs_on_level += [deepcopy(self.legsatvertex(v))]
            leg_dict.update([(n,(i,j)) for j,n in enumerate(self.legsatvertex(v))])
            sig_v = tuple(self.orderatleg(leg) for leg in legs_on_level[-1])
            sigs += [sig_v]
        # sort poles on level by attached connected component
        for c in conn_comp:
            # if there is a free pole in c, we ignore this component
            if self._redeemed_by_merom_in_comp(c):
                continue
            res_cond_c = []
            for e in ee:
                if self.vertex(e[0]) in c:
                    # res_cond contains tuples (i,j) where i is the index of the component and j the index of the pole in sig_i
                    i = vv.index(self.vertex(e[1]))
                    res_cond_c += [(i,legs_on_level[i].index(e[1]))]
            if res_cond_c != []:
                res_cond += [res_cond_c]
        return LevelStratum(sigs,res_cond,leg_dict)

    #################################################################
    #### Check Residue condition (via inconvenient vertices/edges)
    #################################################################

    def connectedcompabovelevel(self,l,adddata=False):
        """
        Return the number of connected components of self above level l.
        Setting adddata=True returns a list [G,ee,ee'] where:
        * G is a list of the connected components as a list of LevelGraphs
        * ee is the edges going up from level l
        * ee' is the edges going by level l (without stopping)
        """
        ee = self.edgesgoingupfromlevel(l)
        # total graph is connected, so if there is only one edge going up,
        # we are done!
        if len(ee) == 1:
            if not adddata:
                return 1
            else:
                return ([self.extract(self.verticesabove(l),self.edgesabove(l))],
                        ee,self.edgesgoingpastlevel(l))
        # construct the associated subgraph of underlying_graph
        G = self.underlying_graph.subgraph(self.verticesabove(l))
        if not adddata:
            return G.connected_components_number()
        else:
            # reconstruct LevelGraphs from connected components of G:
            conn_comp = []
            # note that connected_components gives a list of the vertices of
            # each connected components
            for c in G.connected_components_subgraphs():
                conn_comp += [self.levelGraph_from_subgraph(c)]
            return (conn_comp,ee,self.edgesgoingpastlevel(l))

    def is_inconvenient_vertex(self,v):
        """
        Check if vertex is inconvenient, i.e.
        * g = 0
        * no simple poles
        * there exists a pole order m_i such that m_i > sum(m_j)-p-1
        Return boolean
        """
        # inconvenient vertices are of genus 0 and have no simple poles.
        if self.genus(v) > 0 or len(self.simplepolesatvertex(v)) > 0:
            return False
        # check inequality
        ll = self.legsatvertex(v)
        poles = [l for l in ll if self.orderatleg(l) < 0]
        polesum = sum([-self.orderatleg(l) for l in poles])
        p = len(poles)
        for l in ll:
            if self.orderatleg(l) > polesum - p - 1:
                return True
        return False

    def _redeemed_by_merom_in_comp(self,G):
        """
        Check if there is a pole in the subgraph G (intended to be a connected component above a vertex).

        Returns boolean (True = exists a pole)
        """
        for w in G.vertices():
            for l in self.list_markings(w):
                if self.orderatleg(l) < 0:
                    return True
        return False

    def is_illegal_vertex(self,v):
        """
        Check if vertex is inconvenient and is not redeemed, i.e.
        * v is inconvenient
        * there are no two seperate edges to the same connected component above (i.e. loop above)
        * if meromorphic: v is not connected to higher level marked poles
        Return boolean
        """
        if not self.is_inconvenient_vertex(v):
            return False
        l = self.levelofvertex(v)
        # edges not going down from v:
        ee = [e for e in self.edgesatvertex(v) if self.levelofleg(e[0]) >= l
                                                and self.levelofleg(e[1]) >= l]
        # in the holomorphic case, legal inconvenient vertices need at least two edges not going down
        if len(ee) < 1 and not self.is_meromorphic():
            return True
        # check if v has two edges into one connected component that don't lie below v,
        # i.e. if v can be redeemed:
        abovegraph = self.underlying_graph.subgraph(self.verticesabove(l-1))
        cc = self.underlying_graph.subgraph([w
                for w in abovegraph.connected_component_containing_vertex(v)
                        if self.levelofvertex(w) >= l])
        cc.delete_vertex(v)
        conn_comp = cc.connected_components_subgraphs()
        freepoles = 0
        for G in conn_comp:
            # edges from v to G:
            eeG = [e for e in ee if (self.vertex(e[0]) in G.vertices())
                            or (self.vertex(e[1]) in G.vertices())]
            if len(eeG) > 1:
                # redeemed :-)
                return False
            # in the meromorphic case, we also check if a "free" pole exists in a connected component above v
            if self.is_meromorphic() and self._redeemed_by_merom_in_comp(G):
                freepoles += 1
        if freepoles >= 2:
            # redeemed :-)
            return False
        return True

    def is_illegal_edge(self,e):
        """
        Check if edge is illegal, i.e. if
        * e is horizontal (not loop) and
        * there no simple loop over e
        * there is no "free" pole over each end point
        Return boolean
        """
        if not self.is_horizontal(e) or (e[0] == e[1]):
            return False
        # check if there is a simple loop above e, i.e. if the subgraph
        # above e is still connected after e is removed (e is not a bridge)
        l = self.levelofleg(e[0])
        # note that verticesabove checks for >l
        abovegraph = self.underlying_graph.subgraph(self.verticesabove(l-1))
        # edges are encoded by (self.vertex(e[0]),self.vertex(e[1]),e) in
        # underlying_graph!
        cut = abovegraph.is_cut_edge((self.vertex(e[0]),self.vertex(e[1]),e))
        # True = e is a cut-edge, i.e. connected components increase when removing e, i.e. no loop above, i.e. illegal unless also meromorphic
        # False = graph has a loop, i.e. not illegal
        if not cut:
            return False
        else:
            if self.is_meromorphic():
                # if there are "free" poles above the endpoints, we are still fine
                abovegraph.delete_edge((self.vertex(e[0]),self.vertex(e[1]),e))
                polesfound = 0
                for l in e:
                    v = self.vertex(l)
                    G = abovegraph.connected_component_containing_vertex(v)
                    if self._redeemed_by_merom_in_comp(abovegraph.subgraph(G)):
                        polesfound += 1
                if polesfound == 2:
                    # we are fine
                    return False
        # no redemption :/
        return True

    def is_legal(self,quiet=False):
        """
        Check if self has illegal vertices or edges.
        Return boolean
        """
        for v in range(len(self.genera)):
            if self.is_illegal_vertex(v):
                if not quiet:
                    print "Vertex", v, "is illegal!"
                return False
        for e in self.edges:
            if self.is_illegal_edge(e):
                if not quiet:
                    print "Edge", e, "is illegal!"
                return False
        return True

    #################################################################
    #### Squishing ---- i.e. going up
    #################################################################

    def squish_horizontal(self,e,adddata=False):
        """
        Squish the horizontal edge e and return the new graph.
        If adddata=True is specified, we additionally return the level graph
        that was removed together with the data needed to glue it back in,
        i.e. such that composition with split_horizontal is the identity.

        More precisely: return a tuple (G,(v,dl,lg,loop)) consisting of
         * the contracted LevelGraph G
         * the "remaining" vertex v
         * a dictionary dl remembering how the legs were split between the
            original vertices
         * a list lg consisting of the genera of the original vertices
         * a boolean loop
        """
        # make sure v <= w
        [v,w] = sorted([self.vertex(e[0]),self.vertex(e[1])])

        # generate extra data
        if adddata:
            if v == w:
                loop = True
                lg = [self.genus(v)]
            else:
                loop = False
                lg = [self.genus(v),self.genus(w)]
            dl = dict([(l,0) for l in self.legsatvertex(v)] +
                      [(l,1) for l in self.legsatvertex(w)])
            del dl[e[0]]
            del dl[e[1]]
            extradata = (v,dl,lg,loop)

        if not self.is_horizontal(e):
            print ("Warning: " + repr(e) + " is not a horizontal edge -- Not contracting.")
            if adddata:
                return (self,extradata)
            else:
                return self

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
        del newpoleorders[e[1]]
        del newpoleorders[e[0]]

        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,True)

        if adddata:
            return (returngraph,extradata)
        else:
            return returngraph

    def squish_vertical(self,l,adddata=False,quiet=False):
        """
        Squish the level l (and the next lower level!) and return the new graph.
        If addata=True is specified, we additionally return a boolean that tells us if a level was squished and the legs that no longer exist.

        More precisely, adddata=True returns a tuple (G,boolean,legs) where
        * G is the (possibly non-contracted) graph and
        * boolean tells us if a level was squished
        * legs is the (possibly empty) list of legs that don't exist anymore

        Implementation:
        At the moment, we remember all the edges (ee) that connect level l to
        level l-1. We then create a new LevelGraph with the same data as self,
        the only difference being that all vertices of level l-1 have now been
        assigned level l. We then remmove all (now horizontal!) edges in ee.

        In particular, all points and edges retain their numbering (only the level might have changed).

        WARNING: Level l-1 does not exist anymore afterwards!!!

        Downside: At the moment we get a warning for each edge in ee, as these
        don't have legal pole orders for being horizontal (so checkedgeorders
        complains each time the constructor is called :/).
        """
        if l == None:
            return self
        ll = self.nextlowerlevel(l)
        if ll == False:
            if not quiet:
                print ("Warning: Illegal level to contract: " + repr(l))
            if adddata:
                return (self,False)
            else:
                return self

        if not quiet:
            print "Squishing levels", l, "and", ll

        vv = self.verticesonlevel(ll)
        # edges that go to next lower level, i.e. will be contracted
        ee = [e for e in self.edgesatlevel(l) if self.levelofleg(e[1]) == ll
                                                and not self.is_horizontal(e)]

        if not quiet:
            print "Contracting edges", ee

        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)

        # raise level
        for v in vv:
            newlevels[v] = l
        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,True)
        # contract edges that are now horizontal:
        for e in ee:
            returngraph = returngraph.squish_horizontal(e)

        if adddata:
            return (returngraph,True,flatten(ee))
        else:
            return returngraph

    def delta(self,k,quiet=False):
        """
        Squish all levels except for the k-th.

        Note that delta(1) contracts everything except top-level and that the argument is interpreted via internal_level_number

        WARNING: Currently giving an out of range level (e.g. 0 or >= maxlevel) squishes the entire graph!!!

        Return the corresponding divisor.
        """
        l = self.internal_level_number(k)
        G = deepcopy(self)
        if self.is_horizontal():
            print "Error: Cannot delta a graph with horizontal edges!"
            return G
        # recursive squishing forces us to go backwards, as the lower squished
        # level is always removed.
        for i in reversed(range(self.numberoflevels()-1)):
            # unfortunately delta and squish use slightly incompatible level
            # numbering, as the "illegal" squish here is k-1
            if abs(k)-1 == i:
                continue
            if not quiet:
                print "Squishing level", i
            # note that it is important that internal_level_number of
            # self and not G is called in the argument, as the relative
            # numbering of levels in G changes, but the internal names don't
            G = G.squish_vertical(self.internal_level_number(i),quiet=quiet)
        G.adopt(self._parent_stratum)
        return G

    #################################################################
    #### end Squishing
    #################################################################

    #################################################################
    #### Normal bundles
    #################################################################
    def normal_bundle_degree(self,e):
        """
        Calculate the degree of the normal bundle of a divisor using the edge e (the result should be independent of e!)

        Note that this only works if self is inside a stratum!
        """
        if not self.codim() == 1:
            print "Error:", self, "is not a divisor!"
            return False
        if self._parent_stratum == None:
            print "Error: No parent stratum!"
            return False
        # THIS IS SUPER PRIMITIVE AND SLOW, IT SHOULD BE SERIOUSLY RETHOUGHT!!!
        gg1 = [] # delta(1) should be applied
        gg2 = [] # delta(2) should be applied
        ll = [] # collection of lcm's
        for g in self._parent_stratum.nh_graphs()[2]:
            if not g.has_long_edge():
                continue
            if self.became_long(e,g,1,True):
                gg1 += [g]
                D = g.delta(2,True)
                ll += [lcm([l for ee,l in D.prongs_list()])]
            elif self.became_long(e,g,2,True):
                gg2 += [g]
                D = g.delta(1,True)
                ll += [lcm([l for ee,l in D.prongs_list()])]
        return ll

    def became_long(self,e,g,i,quiet=False):
        """
        Check if edge e became long in graph g, where delta(i) of g is isomorphic to self.
        """
        D = g.delta(i,True)
        check, isoms = self.is_isomorphic(D,True)
        if not check:
            if not quiet:
                print "Error: delta(%s) of" % i, g, "should be isomorphic to", self, "but isn't!"
            return False
        for phi in isoms:
            # phi consists of [vertex dictionary, leg dictionary, level dictionary]
            if g.is_long((phi[1][e[0]],phi[1][e[1]])):
                return True
        return False


    #################################################################
    #### Isomorphisms
    #################################################################
    def invariant(self): # overloaded from admcycles
        """
        Compute a bunch of invariants (as a quick check for not isommorphic).
        Up to now we have:
        * sorted list of genera (by level)
        * number of edges
        * number of levels
        * names and pole orders of marked points
        * sorted list of pole orders
        """
        return ([sorted(self.verticesonlevel(l)) for l in self.levels],
                len(self.edges),
                self.codim(),
                [(l,self.orderatleg(l)) for l in sorted(self.list_markings())],
                sorted([self.orderatleg(l) for l in self.leglist]))

    def _genisom_preserves_levels(self,other,dV):
        """
        Check if a "vertex isomorphism" preserves the (relative) level structure
        """
        return all([self.sortedlevels.index(self.levelofvertex(sv))
                    == other.sortedlevels.index(other.levelofvertex(ov))
                        for sv,ov in dV.items()])

    def _legisom_preserves_poleorders(self,other,dL):
        """
        Check if a "leg isomorphism" preserves pole orders.
        """
        return all([self.orderatleg(sl)==other.orderatleg(ol)
                    for sl,ol in dL.items()])

    def _leveliso(self,other,dV):
        """
        Give a dictionary translating the levels of self to other in accordance
        with the dictionary of vertices dV.
        """
        return {l : other.levelofvertex(dV[self.verticesonlevel(l)[0]])
                    for l in self.levels}

    def is_isomorphic(self,other,adddata=False):
        """
        Check if self is isomorphic to other.
        Return boolean + list of isomorphisms if adddata=True.

        Note that our isomorphisms are stgraph isomorphisms plus a dictionary
        translating the level structure of self into that of other.

        At the moment we use admcycles.GraphIsom and check which of these
        preserve the LevelGraph structure (using the above invariants, though!)
        Probably it would be much faster to reimplement this for LevelGraphs
        as it seems quite redundant as is...
        """
        isoms = admcycles.GraphIsom(self,other)
        # check if the stable graph isomorphisms preserve level structure
        # GraphIsoms consist of a tuple (dV,dL), where dV is a dictionary
        # translating the vertices and dL is one for the legs.
        levelisoms = [[dV,dL,self._leveliso(other,dV)] for [dV,dL] in isoms
                            if self._genisom_preserves_levels(other,dV)
                            and self._legisom_preserves_poleorders(other,dL)]
        if adddata:
            return (levelisoms != [], levelisoms)
        else:
            return (levelisoms != [])

    #################################################################
    #### Twist groups
    #################################################################
    def twist_group(self,quiet=True):
        """
        Calculate twist group (well, not really, because we actually return the index, which seems to be what we want...)
        """
        # horizontal edges => trivial twist group :-)
        if self.is_horizontal():
            return 1
        N = len(self.edges)
        M = ZZ^N
        # kernel of projections to Z/prong Z
        K = M.submodule([M.basis()[i]*self.prong(e)
                            for i,e in enumerate(self.edges)])
        if not quiet:
            print "kernel:", K
        # submodule generated by edges crossing level i
        t_basis = [sum([M.basis()[i] for i,e in enumerate(self.edges)
                        if self.crosseslevel(e,self.internal_level_number(l))])
                                for l in range(1,self.numberoflevels())]
        E = M.submodule(t_basis)
        if not quiet:
            print "t-module:", E
        # simple twist group: lcm of delta(l) edge prongs*t_i
        deltas = [self.delta(l,True) for l in range(1,self.numberoflevels())]
        if not quiet:
            print "deltas:", deltas
        ll = [lcm([d.prong(e) for e in d.edges]) for d in deltas]
        if not quiet:
            print "lcms:", ll
        st_basis = [sum([ll[l-1] * M.basis()[i] for i,e in enumerate(self.edges)
                        if self.crosseslevel(e,self.internal_level_number(l))])
                                for l in range(1,self.numberoflevels())]
        S = M.submodule(st_basis)
        if not quiet:
            print "simple twist group:"
            print S
            print "Intersection:"
            print K.intersection(E)
        return S.index_in(K.intersection(E))

    def orbifoldorder(self):
        return self.twist_group()*len(self.automorphisms())
    #################################################################
    #### Degenerations ---- i.e. going down
    #################################################################
    #################################################################
    #### The idea is that we explicitly do all 1-dim degenerations
    #### (and only those!)
    #################################################################

    def add_loop(self,v,quiet=False):
        """
        Add a (horizontal) loop at vertex v.
        """
        if self.genus(v) == 0:
            if not quiet:
                print "Error! Can't add a loop to a genus 0 component."
            return self
        returngraph = deepcopy(self)
        # create new legs
        #### How many choices for this are there??
        #### This should tell us the multiplicities...
        startleg = returngraph.newleg(v,-1)
        endleg = returngraph.newleg(v,-1)
        # add edge
        returngraph.edges.append((startleg,endleg))
        # reduce genus
        returngraph.genera[v] -= 1
        # clean up
        returngraph.tidy_up()
        return returngraph

    def split_horizontal(self,v,dl,lg=[0,0],adddata=False,quiet=False):
        """
        Split the node v horizontally.
        If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g.
        dl should be a dictionary {leg:component} where the component is
        0 for the left vertex and 1 for the right vertex for all the legs at v.

        Returns the new graph or a copy of self if there was a problem.

        If adddata = True, we return a tuple (G,bool) where G is the above
        graph and bool is a boolean success.
        """
        # check input:
        if sum(lg) != self.genus(v):
            if not quiet:
                print "Illegal splitting of genus!", lg, self.genus(v)
            if adddata:
                return (deepcopy(self),False)
            else:
                return deepcopy(self)
        # this is potentially long and not really necessary...
        if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
                    not all(dl[k] in [0,1] for k in dl)):
            if not quiet:
                print "Illegal dictionary of legs:", dl
            if adddata:
                return (deepcopy(self),False)
            else:
                return deepcopy(self)
        # check if dl gives legitimate pole orders (we add a -1 at each node)
        if ((sum([self.orderatleg(k) for k in dl if dl[k]==0]) - 1
                    != self.k*(2*lg[0]-2)) or
                (sum([self.orderatleg(k) for k in dl if dl[k]==1]) - 1
                    != self.k*(2*lg[1]-2))):
            if not quiet:
                print "Dictionary of legs", dl, "gives illegal poleorders!"
            if adddata:
                return (deepcopy(self),False)
            else:
                return deepcopy(self)

        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        # new node and level
        newgenera.append(lg[1])
        newlevels.append(self.levelofvertex(v))
        # adjust genus
        newgenera[v] = lg[0]
        # split legs
        newlegs[v] = [l for l in dl if dl[l] == 0]
        newlegs.append([l for l in dl if dl[l] == 1])
        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
        # add horizontal edge
        e0 = returngraph.newleg(v,-1)
        e1 = returngraph.newleg(-1,-1) # last entry
        returngraph.edges.append((e0,e1))
        returngraph.tidy_up()
        # check if this was legal!
        if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
            if adddata:
                return (returngraph,True)
            else:
                return returngraph
        else:
            if not quiet:
                print "Illegal split attempted!"
            if adddata:
                return (deepcopy(self),False)
            else:
                return deepcopy(self)

    def split_vertical(self,v,dl,lp=[0,-2],lg=[0,0],adddata=False,quiet=False):
        """
        Split the node v vertically (with one edge!).
        If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g.
        lp should be a list of poleorders for the new edge.
        dl should be a dictionary {leg:component} where the component is
        0 for the top vertex and 1 for the bottom vertex for all the legs at v.

        Returns the new graph or None if there was a problem.

        If adddata = True, we return a tuple (G,e) where G is the above
        graph and e is the edge that was inserted.
        """
        # check input:
        if sum(lg) != self.genus(v):
            if not quiet:
                print "Illegal splitting of genus!", lg, self.genus(v)
            if adddata:
                return (None,())
            else:
                return None
        # this is potentially long and not really necessary...
        if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
                    not all(dl[k] in [0,1] for k in dl)):
            if not quiet:
                print "Illegal dictionary of legs:", dl
            if adddata:
                return (None,())
            else:
                return None
        # check if dl gives legitimate pole orders on each new vertex
        if sum(lp) != -2 or (
                (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0]
                    != self.k*(2*lg[0]-2)) or
                (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[1]
                    != self.k*(2*lg[1]-2))
                ):
            if not quiet:
                print "Illegal poleorders for new edge:", lp
                print "Top: ", sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0]
                print "Bottom: ", sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[1]
            if adddata:
                return (None,())
            else:
                return None
        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        # new node and adjust genus:
        newgenera[v] = lg[0]
        newgenera.append(lg[1])
        # split legs
        newlegs[v] = [l for l in dl if dl[l] == 0]
        newlegs.append([l for l in dl if dl[l] == 1])
        # adjust levels: insert new level below current and move all
        # lower levels down by 1
        l = self.levelofvertex(v)
        for i,lev in enumerate(newlevels):
            if lev < l:
                newlevels[i] -= 1
        newlevels.append(l-1)

        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
        # add vertical edge
        e0 = returngraph.newleg(v,lp[0])
        e1 = returngraph.newleg(-1,lp[1]) # last entry
        returngraph.edges.append((e0,e1))
        returngraph.tidy_up()
        # check if this was legal!
        if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
            if adddata:
                return (returngraph,(e0,e1))
            else:
                return returngraph
        else:
            if not quiet:
                print "Illegal split attempted!"
            if adddata:
                return (None,())
            else:
                return None

    def split_banana(self,v,dl,lp=[[0,-2],[0,-2]],lg=[0,0],adddata=False, quiet=False):
        """
        Split the node v as a vertical banana (with two edges!).
        If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g-1.
        lp should be a list of poleorders for the new edges.
        dl should be a dictionary {leg:component} where the component is
        0 for the top vertex and 1 for the bottom vertex for all the legs at v.

        Note: This does not give a triangle (for the 1-dim case), that's a cherry splitting...

        Returns the new graph or None if there was a problem.

        If adddata = True, we return a tuple (G,bool) where G is the above
        graph and bool is a boolean success.
        """
        # check input:
        if sum(lg) != self.genus(v)-1:
            if not quiet:
                print "Illegal splitting of genus!", lg, self.genus(v)
            if adddata:
                return (None,False)
            else:
                return None
        # this is potentially long and not really necessary...
        if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
                    not all(dl[k] in [0,1] for k in dl)):
            if not quiet:
                print "Illegal dictionary of legs:", dl
            if adddata:
                return (None,False)
            else:
                return None
        # check if dl gives legitimate pole orders (after split)
        if sum(lp[0]) != -2 or sum(lp[1]) != -2 or (
                (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0]
                    != self.k*(2*lg[0]-2)) or
                (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1] + lp[1][1]
                    != self.k*(2*lg[1]-2))
                ):
            if not quiet:
                print "Illegal poleorders for new edges:", lp
            if adddata:
                return (None,False)
            else:
                return None
        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        # new node and adjust genus:
        newgenera[v] = lg[0]
        newgenera.append(lg[1])
        # split legs
        newlegs[v] = [l for l in dl if dl[l] == 0]
        newlegs.append([l for l in dl if dl[l] == 1])
        # adjust levels: insert new level below current and move all
        # lower levels down by 1
        l = self.levelofvertex(v)
        for i,lev in enumerate(newlevels):
            if lev < l:
                newlevels[i] -= 1
        newlevels.append(l-1)

        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
        # add vertical edges
        e0 = returngraph.newleg(v,lp[0][0])
        e1 = returngraph.newleg(-1,lp[0][1]) # last entry
        returngraph.edges.append((e0,e1))
        e0 = returngraph.newleg(v,lp[1][0])
        e1 = returngraph.newleg(-1,lp[1][1]) # last entry
        returngraph.edges.append((e0,e1))
        returngraph.tidy_up()
        # check if this was legal!
        if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
            if adddata:
                return (returngraph,True)
            else:
                return returngraph
        else:
            if not quiet:
                print "Illegal split attempted!"
            if adddata:
                return (None,False)
            else:
                return None

    def split_cherry(self,v,dl,lp=[[0,-2],[0,-2]],lg=[0,0,0],adddata=False, quiet=False):
        """
        Split the node v as a cherry (inserting two edges and two  vertices!).
        If genus(v)=g > 0, lg should be a (legal) list [g_1,g_2,g_3], where g_1 is the genus of the higher vertex and g_2,g_3 are the two on lower level.
        lp should be a list of poleorders for the new edges.
        dl should be a dictionary {leg:component} where the component is
        0 for the top vertex and 1 or 2 for the corresponding bottom vertex for all the legs at v.

        Note: This can result in a triangle if v has a loop!

        Returns the new graph or None if there was a problem.

        If adddata = True, we return a tuple (G,bool) where G is the above
        graph and bool is a boolean success.
        """
        # check input:
        if sum(lg) != self.genus(v):
            if not quiet:
                print "Illegal splitting of genus!", lg, self.genus(v)
            if adddata:
                return (None,False)
            else:
                return None
        # this is potentially long and not really necessary...
        if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
                    not all(dl[k] in [0,1,2] for k in dl)):
            if not quiet:
                print "Illegal dictionary of legs:", dl
            if adddata:
                return (None,False)
            else:
                return None
        # check if dl gives legitimate pole orders (after split)
        if sum(lp[0]) != -2 or sum(lp[1]) != -2 or (
                (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0]
                    != self.k*(2*lg[0]-2)) or
                (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1]
                    != self.k*(2*lg[1]-2)) or
                (sum([self.orderatleg(k) for k in dl if dl[k]==2]) + lp[1][1]
                    != self.k*(2*lg[2]-2))
                ):
            if not quiet:
                print "Illegal poleorders for new edges:", lp
                print "Top:", sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0]
                print "Bottom left:", sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1]
                print "Bottom right:", sum([self.orderatleg(k) for k in dl if dl[k]==2]) + lp[1][1]
            if adddata:
                return (None,False)
            else:
                return None
        newgenera = deepcopy(self.genera)
        newlegs = deepcopy(self.legs)
        newedges = deepcopy(self.edges)
        newpoleorders = deepcopy(self.poleorders)
        newlevels = deepcopy(self.levels)
        # new nodes and adjust genus:
        newgenera[v] = lg[0]
        newgenera.append(lg[1])
        newgenera.append(lg[2])
        # split legs
        newlegs[v] = [l for l in dl if dl[l] == 0]
        newlegs.append([l for l in dl if dl[l] == 1])
        newlegs.append([l for l in dl if dl[l] == 2])
        # adjust levels: insert new level below current and move all
        # lower levels down by 1
        l = self.levelofvertex(v)
        for i,lev in enumerate(newlevels):
            if lev < l:
                newlevels[i] -= 1
        newlevels.append(l-1)
        newlevels.append(l-1)

        returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
        # add vertical edges
        e0 = returngraph.newleg(v,lp[0][0])
        e1 = returngraph.newleg(-2,lp[0][1]) # second to last entry
        if not quiet:
            print "Adding edge", (e0,e1)
        returngraph.edges.append((e0,e1))
        e0 = returngraph.newleg(v,lp[1][0])
        e1 = returngraph.newleg(-1,lp[1][1]) # last entry
        if not quiet:
            print "Adding edge", (e0,e1)
        returngraph.edges.append((e0,e1))
        returngraph.tidy_up()
        # check if this was legal!
        if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
            if adddata:
                return (returngraph,True)
            else:
                return returngraph
        else:
            if not quiet:
                print "Illegal split attempted!"
            if adddata:
                return (None,False)
            else:
                return None

    #################################################################
    #### Plotting
    #################################################################
    def plot_obj(self): # overloaded from admcycles
        """
        Return a sage graphics object generated from a sage graph.

        TODO: Some things that are still ugly:
        * No legs!!
        * currently the vertices have labels (index,genus)
        * loops are vertical not horizontal
        """
        # Create the underlying graph with edge label prong order.
        G = Graph([self.genera,
                    [(self.vertex(e[0]),self.vertex(e[1]),self.prong(e))
                                        for e in self.edges]],
                    format='vertices_and_edges', loops=True, multiedges=True)
        # unfortunately, sage insists of displaying the vertex name (index)
        # and not only the label (genus), so we display both...
        G.relabel(list(enumerate(self.genera)))
        h={l:[(v,self.genus(v)) for v in self.verticesonlevel(l)]
                                for l in self.levels}
        # at the moment we just display a list of legs and orders at the bottom
        legtext = "Marked points: "
        for l in sorted(set(self.levels)):
            points_at_level = [leg for leg in self.list_markings()
                                        if self.levelofleg(leg) == l]
            if points_at_level == []:
                continue
            legtext += "\nAt level %s: "%l
            for leg in points_at_level:
                legtext += "\n" + self.pointtype(leg)
                legtext += " of order " + repr(self.orderatleg(leg))
        print legtext
        return G.plot(edge_labels=True, vertex_size=1000,
                    heights=h, layout='ranked') + text(legtext,(0,-0.1),
                    vertical_alignment='top',axis_coords=True,axes=False)

    def myplot(self):
        G = deepcopy(self)
        G._sort_levels()
        p = (0,0)
        r = 0.0001
        pl = circle(p,r,edgecolor='black') + text('1', p, fontsize=24) + circle((0,-1),r,fill=True)
        return pl.show(axes=False,figsize=[2,2])

#################################################################
#################################################################
#################################################################
#################################################################
#################################################################
#### Some random module methods
#################################################################
#################################################################
#################################################################
#################################################################
#################################################################
def _dL_list_simple_bin(legs):
    """
    Generate possible binary leg dictionaries for a single vertical split,
    i.e. maps legs -> {0,1} so that at least two are mapped to 0 and two to 1
    """
    # not sure, if this is the most elegant/efficient way,
    # but we zip the legs with binary numbers.
    n = len(legs)
    dL_list = []
    # Note that there need to be at least 2 zeros and
    # at least 2 1s, i.e. i should not be a power of 2
    # (only one 1) or 2^n-1-a power of 2 (only one 0)
    illegal = sorted([2^k for k in range(n)] + [0,2^n-1] +
                     [2^n-1-2^k for k in range(n)])
    for i in range(2^n):
        if i in illegal:
            continue
        dL_list.append(dict(zip(legs,_bary_iter(i,n,2))))
    return dL_list

# maybe it's worthwhile to cythonise this for speedup?
def _dL_legal_splits(genera,legorders,numedges):
    """
    Generate all legal splits of legorders between two vertices of genera with numedges between them.

    TODO!!
    """
    if len(genera) != 2:
        raise RuntimeError("Only two vertices accepted!")
    n = len(legorders)
    dL_list = []
    for i in range(2^n):
        pass

def _dL_list_loop_bin(legs):
    """
    Generate possible binary leg dictionaries for a single vertical split,
    i.e. maps legs -> {0,1} so that at least two are mapped to 0 and two to 1
    """
    # not sure, if this is the most elegant/efficient way,
    # but we zip the legs with binary numbers.
    n = len(legs)
    dL_list = []
    # only restriction here is that 1 point must be on top and 1 on bottom
    # i.e. only 0 and 2^n-1 are illegal
    illegal = [0,2^n-1]
    for i in range(2^n):
        if i in illegal:
            continue
        dL_list.append(dict(zip(legs,_bary_iter(i,n,2))))
    return dL_list

def _dL_list_tri(legs):
    """
    Generate possible cherry leg dictionaries, i.e. maps legs -> {0,1,2}
    so that at least one leg is mapped to 0 and at least two each are
    mapped to 1 and 2.
    """
    # not sure, if this is the most elegant/efficient way,
    # but we zip the legs with tertiary numbers.
    n = len(legs)
    dL_list = []
    # Note that there need to be at least 1 zero and
    # at least 2 1s and 2s
    # this is quite brute force for now, maybe we can improve it later?
    for i in range(3^n):
        cand = list(_bary_iter(i,n,3))
        zeros = 0
        ones = 0
        twos = 0
        legal = False
        for x in cand:
            if x == 0:
                zeros += 1
            elif x == 1:
                ones += 1
            elif x == 2:
                twos += 1
            if zeros >= 1 and ones >= 2 and twos >= 2:
                legal = True
                break
        if legal:
            dL_list.append(dict(zip(legs,cand)))
    return dL_list

def _bary_iter(n,m,b):
    """
    Yield n as a reverse m-digit binary (filling up with 0s)
    """
    x = n
    for i in range(m):
        d = x%b
        if x > 0:
            yield  d
        else:
            yield 0
        x = (x-d)/b

def _graph_word(n):
    if n == 1:
        return "graph"
    else:
        return "graphs"

def strip_comments(file):
    """
    Iterate lines from file, stripping and removing comments.
    """
    for line in file:
        if line[0] == '#':
            continue
        yield line.strip()

def one_zero(b):
    """
    Return 1 if b==True, else 0.
    """
    if b:
        return 1
    else:
        return 0

#################################################################
#################################################################
#################################################################
#################################################################
#################################################################
#### Class Stratum
#################################################################
#################################################################
#################################################################
#################################################################
## this should go in an extra file, but then LevelGraph should
## be a proper module and not just a sage script...
#################################################################
class Stratum(SageObject):
    """
    Strata of meromorphic differentials
    (used for calculating LevelGraphs in the boundary).

    By default, we call find_all() to (try to) calculate all boundary graphs.

    All found graphs are written to the file sig-date.txt

    ALTERNATIVELY: use Stratum.from_file(filename) to read the stratum from
    a (previously generated) file.

    INPUT:

    sig : tuple
        tuple of zero and pole orders (entries may be 0)
    bare : boolean = False
        set to True to initialise without calculating any LevelGraphs
    """
    def __init__(self,sig,bare=False,is_from_file=False):
        if type(sig) != tuple:
            raise ValueError("Please provide a tuple as signature!")
        self._sig = sig
        self._bare = bare
        self._is_from_file = is_from_file
        self._g = (sum(sig) + 2)/2
        if self._g not in ZZ:
            raise ValueError("Error! Illegal signature: Genus not an integer")
        # MMW notation
        self._r = len(self.zeros())
        self._s = len(self.marked_points())
        self._p = len(self.poles())
        self._n = len(self._sig)
        if self._n != self._r + self._s + self._p:
            raise ValueError("Aargh!!")
        # list of boundary components as nested list by codimension
        self._graphs = [[] for i in range(self.dim()+1)]
        print self
        if not bare:
            self.find_all()

    @classmethod
    def from_file(cls,filename):
        with open(filename) as file:
            print "Reading from file", filename, "..."
            # first line is stratum
            stratstring = next(strip_comments(file))
            X = cls(eval(stratstring),bare=True,is_from_file=True)
            istr = next(strip_comments(file))
            if not istr.isdigit():
                raise RuntimeError("Error: File", filename, "corrupted!")
            i = int(istr)
            for line in strip_comments(file):
                if line[0] == '[':
                    X._graphs[i] += [LevelGraph.insideStratum(*eval(line),stratum=X)]
                elif line.isdigit():
                    i = int(line)
                else:
                    raise RuntimeError("Error: File", filename, "corrupted!")
        print "Succesfully read", X, "from", filename
        X._print_graphs()
        return X

    def _adopt_all(self):
        """
        Adopt graph_list()
        """
        for graphs in self.graph_list():
            for g in graphs:
                g.adopt(self)

    def __repr__(self):
        return "Stratum(sig=%r,bare=%r,is_from_file=%r)" % (self._sig,self._bare,self._is_from_file)
    def __str__(self):
        return "Projective stratum of signature " + repr(self._sig)
    def __eq__(self,other):
        if not isinstance(other,Stratum):
            return False
        return self._sig == other._sig

    ##########################################################
    #### Interface:
    ####   --- provide a series of methods that translate various data
    ####   (maybe this can be optimised by smart caching later, so only
    ####    these should be used...)
    #### up to now, we have:
    ####    * genus :
    ####        returns: genus
    ####    * signature :
    ####        returns: signature (as tuple)
    ####    * poles :
    ####        returns: poleorders (as list)
    ####    * zeros :
    ####        returns: zeros (as list)
    ####    * marked_points :
    ####        returns: marked points (as list of 0s)
    ####    * dim :
    ####        returns: dimension
    ####    * graph_list :
    ####        returns: graphs found so far (as a nested list by codimension)
    ####    * addtolist :
    ####        input: list of LevelGraphs
    ####        returns: number of graphs added
    ##########################################################
    def genus(self):
        return self._g
    def signature(self):
        return self._sig
    def poles(self):
        """
        The poleorders of sig.
        """
        return [k for k in self.signature() if k < 0]
    def zeros(self):
        """
        The orders of zeros of sig.
        """
        return [k for k in self.signature() if k > 0]
    def marked_points(self):
        """
        The marked points of sig.
        """
        return [k for k in self.signature() if k == 0]
    def dim(self):
        """
        The dimension of self as a projective stratum.
        """
        if self._p > 0:
            return 2*self._g - 3 + self._n
        else:
            return 2*self._g - 2 + self._n
    def graph_list(self):
        return self._graphs
    def nh_graphs(self):
        """
        Graphs with no horizontal edges.
        """
        return [[g for g in G if not g.is_horizontal()] for G in self._graphs]
    def addtolist(self,graph_list,main_list=None):
        """
        Add new graphs in graph_list to main_list, a nested list sorted by codimension (e.g. _graphs).
        """
        if main_list == None:
            main_list = self._graphs
        count = 0
        for G in graph_list:
            i = G.codim()
            found = False
            for H in main_list[i]:
                if G.is_isomorphic(H):
                    found = True
                    break
            if not found:
                main_list[i].append(G)
                count += 1
        return count
    #########################################################
    #### end interface
    #########################################################

    #########################################################
    #### Build maximal degenerate graph (on lowest level)
    #########################################################
    def dig_down(self,adddata=True,quiet=False):
        """
        Returns a list of LevelGraphs down to the lowest level (codim = dim)
        and adds everything we find on the way to _graphs.

        If adddata=True, we return a tuple (graph_list,n), where n is the
        number of newly found graphs.
        """
        graph_list = [] # we keep our own list and add this to _graphs at the end
        # we start with the "smooth graph"
        G = LevelGraph.fromPOlist([self._g],[range(1,self._n+1)],[],self._sig,[0])
        graph_list += [G]
        # add g loops and remember all intermediate graphs
        for i in range(self._g):
            graph_list += [graph_list[-1].add_loop(0)]
        # split loops to different levels
        # in the holomorphic case, we leave all points on bottom level;
        # in the meromorphic case, one pole goes to the very top (in this case, the GRC is void...)
        loops = graph_list[-1].edges
        # the leg coming from above:
        last = -1
        # in the meromorphic case, we add a pole at the very top, so all
        # level-crossing orders need to be shifted by the order of that pole
        poleorder = 0
        for i, e in enumerate(loops):
            G = graph_list[-1]
            v = G.lowest_vertex()
            if G.genus(v) != 0:
                raise RuntimeError("Oops, bottom vertex not of genus 0!")
            # all legs except for e and the one going up go to bottom level
            dL = {l : 1 for l in G.legsatvertex(v) if l not in e}
            # check if bottom component will be stable (this can only go wrong at the last edge...)
            # note that one point is added later...
            if len(dL) < 2:
                break
            dL[e[0]] = 0
            dL[e[1]] = 0
            if last > 0:
                dL[last] = 0
            if i == 0 and self._p > 0:
                # highest order pole stays on top
                dL[G.highestorderpole(v)] = 0
                poleorder = min(self.poles())
                if poleorder != G.orderatleg(G.highestorderpole(v)):
                    RuntimeError("Oops! Highest pole order not pole of highest order!")
            if not quiet:
                print "Attempting vertical split of", G, "at vertex", v, dL, [2*(i+1)-2-poleorder,-2*(i+2)+2+poleorder], "...",
            (next_graph, e) = G.split_vertical(v,dL,
                                [2*(i+1)-2-poleorder,-2*(i+2)+2+poleorder],
                                                adddata=True,quiet=True)
            if next_graph != None:
                if not quiet:
                    print "Success."
                graph_list += [next_graph]
            else:
                if not quiet:
                    print "That didn't work..."
            if e == ():
                last = -1
            else:
                last = e[1]
        # split off points on lowest level...
        G = graph_list[-1]
        v = G.lowest_vertex()
        points = G.list_markings(v)
        # if there were loops, the point attached to the loops should stay on top, otherwise the point of lowest order
        sortedpoints = sorted(points, key=G.orderatleg)
        if last == -1:
            last = sortedpoints.pop(0)
        poleorder = G.orderatleg(last)
        # the only condition is that the orders of the two points on
        # lower level add up to > -1, so we put the highest two there
        llpoints = sortedpoints[-2:]
        # the others are split onto individual components (one each)
        # by convention we start with the lowest and end at the highest
        otherpoints = sortedpoints[:-2]
        while len(otherpoints) > 0:
            p = otherpoints.pop(0)
            # all legs except for p and the one going up go to bottom level
            dL = {l : 1 for l in otherpoints}
            for l in llpoints:
                dL[l] = 1
            # check if bottom component will be stable (this can only go wrong at the last edge...)
            # note that one point is added later...
            if len(dL) < 2:
                break
            dL[p] = 0
            dL[last] = 0
            # contribution from top pole
            poleorder += G.orderatleg(p)
            orders = [-2-poleorder,+poleorder]
            if not quiet:
                print "Attempting vertical split of", G, "at vertex", v, dL, orders, "...",
            (next_graph, e) = G.split_vertical(v,dL,orders,
                                                adddata=True,quiet=True)
            if next_graph != None:
                if not quiet:
                    print "Success."
                graph_list += [next_graph]
            else:
                if not quiet:
                    print "That didn't work..."
                break
            if e == ():
                break
            last = e[1]
            G = graph_list[-1]
            v = G.lowest_vertex()

        # now we should have reached top codimension!
        if not quiet:
            if graph_list[-1].codim() != self.dim():
                print "Help! I don't know what do do! Dug down, but still only of codimension", graph_list[-1].codim()
            else:
                print "Yay! Found a graph of (top) codimension", graph_list[-1].codim()
        # sort graph_list into _graphs:
        newgraphs = self.addtolist(graph_list)
        if not quiet:
            print "Found", newgraphs, "new", _graph_word(newgraphs) + "."
        if adddata:
            return (graph_list,newgraphs)
        else:
            return graph_list

    #########################################################
    #### Find all possible graphs above G
    #########################################################
    def _go_up_by_one(self,G,quiet=False):
        """
        Return a list of graphs with codim codim(G)-1 that degenerate to G.
        """
        graph_list = []
        # codimension is reduced by squishing a level or a horizontal edge (e.g. a loop)
        for l in G.levels:
            (new,success,legs) = G.squish_vertical(l,True,True)
            if success:
                graph_list += [new]
            for e in G.horizontaledgesatlevel(l):
                graph_list += [G.squish_horizontal(e)]
        return graph_list

    def go_up_by_one(self,G,adddata=False,quiet=False):
        """
        Return all possible graphs one level above G in self and add these to _graphs

        If adddata=True, we return a tuple (graph_list,n), where n is the
        number of newly found graphs.
        """
        # we first make a nested list to store the new preimages of G and then sort it into _graphs
        graph_list = [[] for i in range(G.codim()+1)]
        graph_list[G.codim()] = [G]
        graph_list[-2] = self._go_up_by_one(G)
        # we sort _go_up_by_one into _graphs via addtolist
        newgraphs = self.addtolist(graph_list[-2])
        if not quiet:
            print "Found", newgraphs, "new", _graph_word(newgraphs) + "."
        if adddata:
            return (graph_list,newgraphs)
        else:
            return graph_list

    def go_up(self,G,adddata=False,quiet=False):
        """
        Return all possible graphs above G in self and add these to _graphs

        If adddata=True, we return a tuple (graph_list,n), where n is the
        number of newly found graphs.
        """
        # we first make a list of all preimages of G and then sort it into _graphs
        graph_list = [[] for i in range(G.codim()+1)]
        graph_list[G.codim()] = [G]
        # go through graph_list by codimension:
        for i in reversed(range(G.codim()+1)):
            for H in graph_list[i]:
                self.addtolist(self._go_up_by_one(H),graph_list)
        # sort graph_list into _graphs:
        # careful: nested!
        newgraphs = 0
        for comp in graph_list:
            newgraphs += self.addtolist(comp)
        if not quiet:
            print "Found", newgraphs, "new", _graph_word(newgraphs) + "."
        if adddata:
            return (graph_list,newgraphs)
        else:
            return graph_list

    #########################################################
    #### Find all possible one-dim degenerations
    #########################################################
    def go_down_by_one(self,G,adddata=False,quiet=False):
        """
        Return (hopefully!) all possible 1  level degenerations of G.
        THIS SHOULD ONLY BE USED ON 1-dim GRAPHS!
        """
        if G.codim() != self.dim()-1:
            print "Not touching this! (only 1-dim allowed)"
            return []
        graph_list = []
        # first try: add loops and bananas:
        for v in G.vertex_list():
            legs = G.legsatvertex(v)
            n = len(legs)
            if G.genus(v) == 1:
                if not quiet:
                    print "loop added at", v, G.add_loop(v)
                graph_list += [G.add_loop(v)]
                # attempt banana split if there at least two legs:
                if n > 1:
                    # compute possible leg-splitting dictionaries
                    dL_list = _dL_list_loop_bin(legs)
                    for dL in dL_list:
                        # for a banana split, the sum of the pole orders (on top level) can vary between 0 and  -2 -  sum(leg orders on higher level) (higher level is of genus 0)
                        maxorder = -2 - sum([G.orderatleg(k)
                                                for k in dL if dL[k]==0])
                        # we test arbitrary sums a+b=maxorder
                        # if this is actually sensible is tested by split_banana
                        for a in range(maxorder+1):
                            b = maxorder - a
                            lp=[[a,-2-a],[b,-2-b]]
                            (H,success) = G.split_banana(v,dL,lp,adddata=True,quiet=True)
                            if success:
                                if not quiet:
                                    print "Banana split at", v, "with dictionary", dL, "and new pole orders", lp, "gives graph"
                                    print H
                                graph_list += [H]
            # next try: vertical/horizontal splits and cherries:
            else:
                # 2 legs must remain on every component!
                if n > 3:
                    # compute possible leg-splitting dictionaries
                    dL_list = _dL_list_simple_bin(legs)
                    for dL in dL_list:
                        (H,success) = G.split_horizontal(v,dL,adddata=True,quiet=True)
                        if success:
                            if not quiet:
                                print "Horizontal split at", v, "with", dL, H
                            graph_list += [H]
                        # for a single vertical edge, the pole order (on top level) can vary between 0 and  -2 -  sum(leg orders on higher level) (higher level is of genus 0)
                        maxorder = -2 - sum([G.orderatleg(k)
                                                for k in dL if dL[k]==0])
                        for toporder in range(maxorder + 1):
                            lp=[toporder,-2-toporder]
                            (H,e) = G.split_vertical(v,dL,lp,adddata=True,quiet=True)
                            if e != ():
                                if not quiet:
                                    print "Vertical split at", v, "with dictionary", dL, "and new pole orders", lp, "gives graph"
                                    print H
                                graph_list += [H]
                # for cherry split, we need at least 5 legs!
                if n > 4:
                    # compute possible leg-splitting dictionaries
                    dL_list = _dL_list_tri(legs)
                    for dL in dL_list:
                        # for a cherry split, the sum of the pole orders (on top level) can vary between 0 and  -2 -  sum(leg orders on higher level) (higher level is of genus 0)
                        maxorder = -2 - sum([G.orderatleg(k)
                                                for k in dL if dL[k]==0])
                        # we test arbitrary sums a+b=maxorder
                        # if this is actually sensible is tested by split_cherry
                        for a in range(maxorder+1):
                            b = maxorder - a
                            lp=[[a,-2-a],[b,-2-b]]
                            (H,success) = G.split_cherry(v,dL,lp,adddata=True,quiet=True)
                            if success:
                                if not quiet:
                                    print "Cherry split at", v, "with dictionary", dL, "and new pole orders", lp, "gives graph"
                                    print H
                                graph_list += [H]

        # sort graph_list into _graphs:
        newgraphs = self.addtolist(graph_list)
        if not quiet:
            print "Found", newgraphs, "new", _graph_word(newgraphs) + "."
        if adddata:
            return (graph_list,newgraphs)
        else:
            return graph_list

    #########################################################
    #### Do zig-zag search
    #########################################################
    def zigzag(self):
        """
        Perform a zigzag search for graphs, i.e. starting at lowest level,
        go up one level, degenerate these 1-dim graphs and continue this
        process until no new graphs are found.

        Returns the list of newly found graphs.
        """
        if self.graph_list()[self.dim()] == []:
            print "No graphs of top codimension found yet, please find one first!"
            return -1
        newgraphs = 0
        G = self.graph_list()[self.dim()][0]
        print "Starting in codimension", G.codim(), "with graph"
        print G
        print "Determining all one-dimensional graphs that degenerate to this one..."
        (graph_list,new) = self.go_up_by_one(G,adddata=True,quiet=True)
        newgraphs += new
        print "Found", new, "new", _graph_word(new) + "."
        # loop until we find no new top-codim degenerations:
        # record the number of graphs in top codim that we have already taken
        # preimages of
        highestcodimlength = 1
        # record the number of graphs in top-1 codim that we have already
        # degenerated
        secondhighestcodimlength = 0
        # count iterations
        i = 1
        while True:
            print "Iteration", i
            print "Calculating all zero-dimensional degenerations of the codimension", G.codim()-1, "graphs:"
            newlowestgraphs = 0 # better safe than sorry ;)
            num_of_new_graphs = len(self.graph_list()[-2][secondhighestcodimlength:])
            localcount = 0
            for j,g in enumerate(self.graph_list()[-2][secondhighestcodimlength:]):
                print "Iteration", i, ": Degenerating graph", j+1, "/", num_of_new_graphs, g, "..."
                (graph_list,new) = self.go_down_by_one(g,adddata=True,quiet=True)
                newgraphs += new
                localcount += new
                newlowestgraphs += new
                print "Found", new, "new", _graph_word(new) + ". (Total found in this iteration: ", localcount, ")"
            secondhighestcodimlength = len(self.graph_list()[-2])
            if newlowestgraphs == 0:
                print "No new graphs found on lowest level ---- done!"
                break
            print "Iteration", i
            num_of_new_graphs = len(self.graph_list()[-1][highestcodimlength:])
            localcount = 0
            print "Determining all one-dimensional graphs that degenerate to the", num_of_new_graphs, "newly found graphs of top codimension..."
            for j,g in enumerate(self.graph_list()[-1][highestcodimlength:]):
                print "Iteration", i, ": Graph", j+1, "/", num_of_new_graphs, ": Going up one level from", g, "..."
                (graph_list,new) = self.go_up_by_one(g,adddata=True,quiet=True)
                newgraphs += new
                localcount += new
                print "Found", new, "new", _graph_word(new) + ". (Total found in this iteration: ", localcount, ")"
            highestcodimlength = len(self.graph_list()[-1])
            i += 1
        print "Zigzag search produced a total of", newgraphs, "new graphs. Hopefully we have all low-dimensional graphs now ;-)"
        return newgraphs

    def find_all(self):
        """
        Attempt to find all boundary components in self (via zigzag search)
        """
        print "Searching for boundary components..."
        print "Digging...",
        (graph_list,new) = self.dig_down(True,True)
        if len(self.graph_list()[-1]) > 0:
            print "Found graph of (top) codimension", self.dim(), "and a total of", new, "new", _graph_word(new) + "."
        print "Performing zigzag search..."
        try:
            newz = self.zigzag()
        except KeyboardInterrupt:
            print "\n-------Keyboard Interrupt!-----\n"
            self._print_graphs(len(flatten(self.graph_list())))
            return -1
        if newz == -1:
            # no bottom level graph found ...
            return new
        new += newz
        bottom_level_graphs = len(self.graph_list()[-2])
        print "Searching for preimages of", bottom_level_graphs, "one-dimensional graphs..."
        try:
            for i, g in enumerate(self.graph_list()[-2]):
                print "Going up all the way: Graph", i+1, "/", bottom_level_graphs, g
                (graph_list,newfound) = self.go_up(g,adddata=True,quiet=False)
                new += newfound
        except KeyboardInterrupt:
            print "\n-------Keyboard Interrupt!-----\n"
            self._print_graphs(len(flatten(self.graph_list())))
            return -1
        print "All preimages calculated!"
        self._print_graphs(new)
        print "Adopting graphs...."
        self._adopt_all()
        self.write_to_file()
        return new

    #########################################################
    #### Output routines
    #########################################################

    def _print_graphs(self,n=None,fh=None):
        if fh == None:
            fh = sys.stdout
            pre = ''
        else:
            pre = '## '
        fh.write(pre+' '.join(("Stratum", str(self._sig)))+'\n')
        if n != None:
            fh.write(pre+' '.join(("Total graphs found:", str(n)))+'\n')
        fh.write(pre+"More precisely, we now have"+'\n')
        for c in range(self.dim()+1):
            fh.write(pre+' '.join((str(len(self.graph_list()[c])), "graphs of codimension", str(c), "; of these", str(len([g for g in self.graph_list()[c] if g.is_horizontal()])), "have a horizontal edge."))+'\n')
        fh.write(pre+' '.join(("Total graphs:", str(len(flatten(self.graph_list())))))+'\n')
        fh.write(pre+"All graphs found are stored in .graph_list()"+'\n')

    def write_to_file(self,filename=None):
        if filename == None:
            filename = './' + 'Stratum' + str(self._sig).replace(' ','') + '-' + time.strftime("%Y-%m-%d-%H:%M:%S") + '.txt'
        print "Writing everything to file", filename, "..."
        with open(filename, 'w') as file:
            file.write('#############################################\n')
            file.write('#############################################\n')
            file.write('###### File of Levelgraphs ##################\n')
            file.write('#############################################\n')
            file.write('#############################################\n')
            file.write('#############################################\n')
            file.write('#### Generated automatically, do not edit ###\n')
            file.write("####### unless you know what you're doing ###\n")
            file.write('#############################################\n')
            file.write('#############################################\n')
            file.write('#### Summary ################################\n')
            file.write('#############################################\n')
            self._print_graphs(fh=file)
            file.write('#############################################\n')
            file.write(repr(self._sig) + '\n')
            for i, graphs in enumerate(self.graph_list()):
                file.write('### Codimension %i' % i + '\n')
                file.write('%i' % i + '\n')
                for g in graphs:
                    file.write(g.input_as_string() + '\n')

    #########################################################
    #### Checks
    #########################################################

    def check_dims(self,codim=None,quiet=False):
        """
        Check if, for each non-horizontal level graph of codimension codim the dimensions of the levels add up to the dimension of the level graph (dim of stratum - codim).

        If codim is ommitted, check the entire stratum.
        """
        return_value = True
        if codim == None:
            codims = range(self.dim())
        else:
            codims = [codim]
        for c in codims:
            for i,g in enumerate(self.nh_graphs()[c]):
                dimsum = 0
                if not quiet:
                    print "Codimension", c, "Graph", repr(i) + ":",
                for l in range(g.numberoflevels()):
                    L = g.stratum_from_level(l)
                    if L.dim() == -1:
                        if quiet:
                            print "Codimension", c, "Graph", repr(i) + ":",
                        print "Error: Level", l, "is of dimension -1!"
                        return_value = False
                    dimsum += L.dim()
                if dimsum != self.dim() - c:
                    if quiet:
                        print "Codimension", c, "Graph", repr(i) + ":",
                    print "Error: Level dimensions add up to", dimsum, "not", self.dim() - c, "!"
                    return_value = False
                else:
                    if not quiet:
                        print "Level sums ok!"
        return return_value

    #########################################################
    #### ALTERNATIVE APPROACH:
    #### Try to construct BIC
    #########################################################
    def gen_bic(self):
        """
        Attempt to generate all non-horizontal divisors (this is hopefully faster than a full zigzag search.)

        Result is stored in self.bic
        """
        self.bic = []
        # nested list by codim
        smooth_stratum = LevelGraph.fromPOlist([self._g],[range(1,self._n+1)],[],list(self._sig),[0],quiet=True)
        smooth_stratum.adopt(self)
        self._bic_list = [smooth_stratum,self.bic]
        ############
        ## We now try to find all graphs in BIC.
        ####
        ## Step 0:
        # collect some data for later
        ones = [i for i,a in enumerate(self._sig) if a == 1]
        higher_zeros = [i for i,a in enumerate(self._sig) if a > 1]
        meromorphic = (self._p > 0) # boolean
        ## Step 1: Bottom level vertices
        # Note that:
        # * Every component on bottom level needs at least one zero to survive.
        # * The zeros on every BL component must add up to >= 2
        # * for holomorphic strata: at least one genus lives on top
        # Therefore, we start with only one vertex on bottom level and iterate over all vertices on top level.
        # First, we look at graphs with only one edge and increasing genus:
        # generate possible distributions of the legs:
        legal_splits = _dL_legal_splits([gtop,gbot],list(self._sig),1)



    #########################################################
    #### Attempt to construct HUGE polynomial ring
    #########################################################
    def init_poly(self):
        """
        Values that can be obtained inside the stratum:
            m = dim of Stratum
            bic = number of divisors
            bicB = list of list of complements of D_j > D_i (...)
            divdim = list of dimensions of top components of BIC
            L = list of l_i's
        We then have the following variables:
            y = class of xi (deg 1)
            x_i = l_i D_i for i in bic (deg 1)
            z_ij = i_i_* (ch(E_i^top)_j) for i in bic and j until dimension of the top component (divdim[i]) (each of deg j+1)
        """
        ###### WARNING! This should be VERY memory intensive!!
        ### First, we put all non-horizontal graphs into a big list
        self._nh_list = flatten(self.nh_graphs())
        ### Then, we extract all levels
        self._level_list = [[g.stratum_from_level(l) for l in range(g.numberoflevels())] for g in self._nh_list]
        ### For simplicity, we save all their dimensions
        self._level_dims = [[lev.dim() for lev in g] for g in self._level_list]

        #### EXACTLY WHAT VARIABLES DO WE WANT NOW???
        self._m = self.dim()
        self._bic = len(self.nh_graphs()[1])
        self._bicB = []
        self._divdim = []
        self._l = []
        self.R = PolynomialRing(QQ, flatten(['y'] + ['x_%s' % i for i in range(self._bic)] +
                                            ['z_%s%s' % (i,j) for i in range(self._bic) for j in range(self._divdim[i])]),
                                            1+self._bic+sum(self._divdim),
                                    order = TermOrder('wdeglex',
                                            tuple(flatten([1]+[1 for i in range(self._bic)] + [j+1 for d in self._divdim for j in range(d)]))))
        # extract generators:
        self.y = self.R.gens()[0]
        self.x = [self.R.gens()[i+1] for i in range(self._bic)]
        self.z = [[self.R.gens()[i+j+self._bic+1] for j in range(d)] for i,d in enumerate(self._divdim)]

        # big formula
        self.ch = (self._m+1) * listToPol(self.my_exp(self.y))
        for x_i in self.x:
            self.ch *= listToPol(self.my_exp(x_i))
        for i in range(self._bic):
            temp = sum([self.z[i][j] for j in range(self._divdim[i])])
            temp *= listToPol(self.cotodd(i))
            for k in bicB[i]:
                temp *= listToPol(self.my_exp(self.x[k]))
            self.ch -= temp

        self.ch = trunc(m, self.ch)

        # polynomial (as list)
        self.c = charToPol(polToList(self.ch),m,m)
        # substitutions:
        # * z[i][0] = x[i] (push-pull)
        self.c = [p.subs({self.z[i][0]:self.x[i] for i in range(self._bic)}) for p in self.c]

        self.ctop = self.c[-1]
        # * simplify: y^k * x_i = 0 if k > divdim[i]
        for i in range(bic):
            self.ctop = sum([self.ctop.monomial_coefficient(m)*m for m in self.ctop.monomials() if not (self.y^(self._divdim[i]+1)*self.x[i]).divides(m)])
            for j in range(divdim[i]):
                self.ctop = sum([self.ctop.monomial_coefficient(m)*m for m in self.ctop.monomials() if not (self.y^(self._divdim[i]+1)*self.z[i][j]).divides(m)])


    ## Helper methods (this is not very safe!)
    def my_exp(self,x):
        return [x^d/factorial(d) for d in range(self._m+1)]

    def cotodd(self,i):
        """
        l_i*(1-e^(-x_i))/x_i
        i in range(bic)
        """
        return [(-1)^d * self._l[i] * self.x[i]^d / factorial(d+1) for d in range(self._m+1)]

# Helper methods for polynomial manipulation
def listToPol(l):
    '''We assume this is already a list that just needs to be summed!'''
    return sum(l)

def polToList(f):
    '''returns list of components indexed by degree'''
    return [deg(d,f) for d in range(f.degree()+1)]

def deg (d, f):
    '''Return degree d part of (multivariate) polynomial f'''
    mon = f.monomials()
    fd = 0
    for x in mon:
        if x.degree() == d:
            fd += f.monomial_coefficient(x)*x
    return fd

def trunc(n,f):
    '''truncate f at degree n+1'''
    return sum([deg(d,f) for d in range(n+1)])

def  polToChar(c, r, n):
    '''eats a chern polynomial (as a list), the rank of the bundle (numer of variables)
    and the dimension (degree at which to truncate) and spits out a character (as a list)'''
    # calculate recurively using Newton's identity:
    p = []
    # degree is dimension of base space
    for k in range(n):
        if k >= r:
            pk = 0
        else:
            pk = (-1)^(k) * (k+1) * c[k+1]
        for i in range(k):
            if (k-i) < r:
                pk += (-1)^(k-i+1) * p[i]*c[k-i]
        p.append(pk)
    # print (p)
    ch = [r]
    for k in range(len(p)):
        ch.append(1/factorial(k+1) * (p[k]))
    return ch

def charToPol(ch, r, n):
    '''eats a chern character (as a list), the rank of the bundle (numer of variables)
    and the dimension (degree at which to truncate) and spits out a chern polynomial (as a list)'''
    # throw out factorials:
    p = [factorial(k)*ch[k] for k in range(len(ch))]
    # calculate recursively using Newton's identity:
    E = [1]
    # degree is rank of bundle
    for k in range(1,r+1):
        ek = 0
        for i in range(1,k+1):
            ek += (-1)^(i-1)*E[k-i]*p[i]
        E.append(1/k*ek)
    return (E)


#################################################################
#################################################################
#################################################################
#################################################################

class ClutchableStratum(Stratum):
    """
    PROBABLY WE DON'T WANT/NEED THIS!!!
    USE LevelStratum FOR NOW!!!


    A (possibly disconnected) stratum that can occur as a subgraph of a levelgraph and can therefore be clutched together to give another level graph.

    INPUT :

    * str_list : list of strata signature for each connected component, i.e. of the form [(sig_1),(sig_2),...,(sig_n)] where sig_i is a signature tuple to be passed to Stratum.

    * attached_points : nested list of indices. For each stratum in str_list, the subset of the signature tuple that is not free (i.e. can be clutched to another stratum).

    * levels : list of a level for each connected component. By default the list is empty and all components will be placed on the same level.

    * res_cond : list of residue conditions, i.e. a subdivision of attached_points that are attached to the same connected component (is this enough??). Default is [], i.e. no extra conditions.

    * stackiness : fraction that remembers the stackiness of a larger graph (default 1).
    """
    def __init__(self,str_list,attached_points=[],levels=[],res_cond=[],stackiness=1):
        self._h0 = len(str_list)
        self._str_list = []
        for sig in str_list:
            # we take bare strata for now, otherwise this could take a long time....
            self._str_list += [Stratum(sig,True)]
        # all other properties are assigned to the connected components
        if attached_points == []:
            for X in self._str_list:
                X._attached_points = []
        else:
            if len(attached_points) != self._h0:
                raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(attached_points), "attached points provided!")
            for i,X in enumerate(self._str_list):
                X._attached_points = attached_points[i]
        self._levels = levels
        if levels == []:
            for X in self._str_list:
                X._level = 0
                self._levels += [0]
        else:
            if len(levels) != self._h0:
                raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(levels), "levels provided!")
            for i,X in enumerate(self._str_list):
                X._level = levels[i]
        if res_cond == []:
            for X in self._str_list:
                X._res_cond = []
        else:
            if len(res_cond) != self._h0:
                raise RuntimeError("Error:", self._h0, "connected components of strata, but only", len(res_cond), "residue conditions provided!")
            for i,X in enumerate(self._str_list):
                X._res_cond = res_cond[i]
        self._initpoly()

    def _initpoly(self):
        """
        Initialise polynomial rings to model chow ring??
        """
        pass

    def dim(self):
        """
        The dimension is the sum of the the dimensions of the connected components minus their residue conditions (and something with the number of connected components - levels?)
        """
        d = 0
        for X in self._str_list:
            d += X.dim() + 1 # projective should be undone
            if len(X._res_cond) >= 1:
                d -= (len(X._res_cond)-1)
            d += 1 # connected components for level contribution
        d -= len(set(self._levels))
        d -= 1 # projective
        return d

#################################################################
#################################################################
#################################################################
#################################################################

class LevelStratum(SageObject):
    """
    A stratum that appears as a level of a levelgraph.

    However, this is not really a stratum, but only carries the information of top products of classes associated to some stratum.

    A LevelStratum should be uniquely identified by the following information:

    * sig_list : list of signatures [sig_1,...,sig_n], where sig_i is a tuple of poleorders of the component i,

    * res_cond : list of residue conditions, i.e. [R_1,...,R_n] where each R_l is a list of tuples (i,j), corresponding to the j-th component of sig_i, that share a residue condition (i.e. the residues at these poles add up to 0).
    Note that the residue theorem for each component will be added automatically.

    * leg_list : a (bijective!) dictionary mapping the leg numbers of a graph to the corresponing tuple (i,j), i.e. the point j on the component i.

    * xi_top : the top power of xi

    * TODO: Stackiness
    """
    def __init__(self,sig_list,res_cond=[],leg_dict=None,xi_top=None):
        self._h0 = len(sig_list)
        self._sig_list = sig_list
        self._n = len(flatten(sig_list)) # total number of points
        self._g = [(sum(sig)+2)/2 for sig in sig_list]
        # remember poles as (i,j) where i is the component and j is the index in sig_i
        self._polelist = [(i,j) for i,sig in enumerate(self._sig_list) for j,a in enumerate(sig) if a < 0]
        self._p = len(self._polelist)
        self._res_cond_orig = res_cond
        self._res_cond = res_cond
        # add the conditions for the residue theorem (in the worst case, this becomes redundant....)
        for i,sig in enumerate(sig_list):
            self._res_cond += [[(i,j) for j,p in enumerate(sig) if p < 0]]
        self._xi_top = xi_top
        if leg_dict == None:
            # assume the points were numbered 1...n
            self._leg_dict = {}
            for i in range(len(sig_list)):
                for j in range(len(sig_list[i])):
                    self._leg_dict[i+j+1] = (i,j)
        else:
            self._leg_dict = leg_dict
        # build inverse dictonary
        self._inv_leg_dict = dict([(v,k) for k,v in self._leg_dict.items()])

    def __repr__(self):
        return "LevelStratum(sig_list=%r,res_cond=%r,leg_dict=%r,xi_top=%r)" % (self._sig_list,self._res_cond_orig,self._leg_dict,self._xi_top)
    def __str__(self):
        rep = ''
        if self._h0 > 1:
            rep += 'Product of Strata:\n'
        else:
            rep += 'Stratum: '
        for sig in self._sig_list:
            rep += repr(sig) + '\n'
        rep += 'with residue conditions: '
        for res in self._res_cond:
            rep += repr(res) + '\n'
        rep += 'leg dictionary: ' + repr(self._leg_dict) + '\n'
        rep += 'xi_top = ' + repr(self._xi_top)
        return rep

    def __eq__(self,other):
        if not isinstance(other,LevelStratum):
            return False
        return self.uid() == other.uid()

    def uid(self):
        """
        Determine a unique identifier by:
        * sorting the orders in each signature ascendingly
        * lexicographically sort signatures
        * lexicographically sort residue conditions

        Returns (sorted signatures,sorted residue conditions)
        """
        sorted_sigs = deepcopy(self._sig_list)
        sig_idx = []
        # sort each signature
        for i,sig in enumerate(sorted_sigs):
            # sort signatures and keep track of original list indices
            ssig = sorted(enumerate(sig), key=lambda k: k[1])
            sorted_sigs[i] = tuple([a for j,a in ssig])
            # lookup list for renaming residue conditions
            sig_idx += [[j for j,a in ssig]]
        # sort signature list
        sorted_sigs_data = sorted(enumerate(sorted_sigs), key=lambda k: k[1])
        sorted_sigs[:] = [s for i,s in sorted_sigs_data]
        # lookup list for renaming residue conditions
        sigs_idx = [i for i,s in sorted_sigs_data]
        sorted_res = []
        for res in self._res_cond:
            sorted_res += [sorted([(sigs_idx[i],sig_idx[i][j]) for i,j in res])]
        sorted_res = sorted(sorted_res)
        return (sorted_sigs,sorted_res)

    def residue_matrix(self):
        """
        Calculate the matrix associated to the residue space, i.e. a matrix with a line for every residue condition and a column for every pole of self.

        The residue conditions consist of the ones coming from the GRC (in _res_cond) and the residue theorem on each component.
        """
        res_vec = []
        for res_c in self._res_cond:
            res_vec += [[one_zero(p in res_c) for p in self._polelist]]
        return matrix(res_vec)

    def dim(self):
        """
        Return the dimension of the stratum, that is the sum of 2g_i + n_i - 1 - residue conditions for each component -1 for projective.

        The residue conditions are given by the rank of the residue matrix.
        """
        return sum([2*self._g[i] + len(self._sig_list[i]) - 1 for i in range(self._h0)]) - self.residue_matrix().rank() - 1

    ## Psi classes are numbered according to the points of the stratum, but we want to use them for the points of the graph. The leg_dicts translate between these, we make this a little more user friendly.
    def psi_number(self,n):
        """
        Returns a tuple (i,j) for the point j on the component i that corresponds to the leg n of the graph.
        """
        return self._leg_dict[n]
    def leg_number(self,n):
        """
        Returns the leg number (of the graph G) that corresponds to the psi class number n.
        """
        return self._inv_leg_dict[n]
    def psi(self,n):
        """
        Return psi class for *leg number* n.

        Note that this implies that the psi classes have been initialised!
        """
        return self._psi_classes[self.psi_number(n)]

    def init_psi_classes(self,G):
        """
        Build LGPsiClasses for all marked points.

        For this, G should be LGTautClass of the graph that this is a level of.

        Retiurn number of classes created.
        """
        self._psi_classes = {}
        tot = 0
        for k in list(self._inv_leg_dict):
            self._psi_classes[k] = LGPsiClass(self,G,self.leg_number(k))
            tot += 1
        return tot

#################################################################
#################################################################
#################################################################
#################################################################

class StratTautRing (SageObject):
    """
    The tautological ring of the Stratum X.

    This class will contain objects LGTautClass for every BIC in X and other tautological classes ;-)

    INPUT:

    * X : Stratum

    Note that we implicitly assume that X knows all its non-horizontal divisors, i.e. that X.nh_graphs() has been generated!

    The main reason to have this as a separate class is that we don't care how nh_graphs() was calculated and can extract once and for all the stuff we need to calculate with the LGTautClasses.
    """
    def __init__(self,X):
        self._X = X
        print "Setting up", self
        # data of X that we need in LGTautClasses
        self._BIC_list = [[g,g.invariant()] for g in X.nh_graphs()[1]] # maybe do this through caching like in admcycles?
        # We number the Divisors sorted by their invariants:
        self._BIC_list = sorted(self._BIC_list,key=lambda k: k[1])
        self._BIC = [g for g,inv in self._BIC_list]
        self._BIC_inv = [inv for g,inv in self._BIC_list]
        self._n = X.dim()
        self._N = len(self._BIC)
        print "We have", self._N, "(non-horizontal) divisors."
        print "Writing each level graph as a product of divisors..."
        self._graphs = [] # only nh graphs considered!
        self._graph_prods = [] # record [indices of BIC,uniqueness]
        self._setup_graph_lists()
        print "Done."
        print "Recomputing undegenerations..."
        for gl in self._graphs:
            for g in gl:
                g._find_undegenerations()
        print "Done."
        print "Initialsing all psi classes"
        print self._init_psis(), "psi classes created."

    def __repr__(self):
        return "StratTautRing(X=%r)" % self._X
    def __str__(self):
        return "Tautological ring for %s" % self._X

    def _find_in_BICs(self,G):
        """
        Find index of G in BIC.

        Returns a tuple (i,iso), where i is the index in _BIC and iso is the isomorphism G -> _BIC[i], or False (+ printed warning) if graph not found.

        This is a reimplementation of admcycles deggrfind; as we don't have caching yet, this lives inside this class where the invariants of BIC were computed once in the constructor.
        """
        Ginv = G.invariant()
        for i,inv in enumerate(self._BIC_inv):
            if Ginv == inv:
                (isobool,isos) = G.is_isomorphic(self._BIC[i],adddata=True)
                if isobool:
                    return (i,isos[0])
        # none found:
        print "Oops,", G, "does not seem to be in BIC!"
        return False

    def _setup_graph_lists(self):
        """
        To each element of X.nh_graphs(), we create and save an LGTautClass object as well as a list of their product representations. We flag these, if they are not unique (i.e. if the product of divisors has several irreducible components).
        """
        ## generate and save LGTautClasses for all graphs
        # first element is smooth stratum:
        self._graphs = [[LGTautClass(self._X.graph_list()[0][0],self)]]
        # for divisors we use ordering of BIC, not of _X.graph_list() !!!
        self._graphs += [[LGTautClass(g,self) for g in self._BIC]]
        for l in range(2,len(self._X.nh_graphs())):
            self._graphs += [[LGTautClass(g,self) for g in self._X.nh_graphs()[l]]]
        ## generate nested list of prod_lists
        # note that here the prod_lists are sorted, as we only want them for lookup purposes.
        self._graph_prods = [[[sorted(g._prod_list),True] for g in gl] for gl in self._graphs]
        ## mark those as False that appear multiple times
        for pl in self._graph_prods:
            n = len(pl)
            for i in range(n):
                if pl[i][1] == False:
                    continue
                for j in range(i+1,n):
                    if pl[j][1] == True and pl[j][0] == pl[i][0]:
                        pl[i][1] = False
                        pl[j][1] = False

    def _init_psis(self):
        """
        Create psi classes for all levels of all graphs in _graphs.

        Return the total number of classes created.
        """
        tot = 0
        for gl in self._graphs:
            for g in gl:
                tot += g.init_psi_list()
        return tot

    def find_graph_as_prod(self,prod):
        """
        Given a list/set of indices of BIC, return a (possibly empty) list of the indices where to find the product of these in _graphs
        """
        prod = sorted(list(prod))
        codim = len(prod)
        # search for graphs with _prod_set==union
        iter = ([i,[pr,unique]] for i,[pr,unique] in enumerate(self._graph_prods[codim]) if pr == prod)
        try:
            [i,[pr,unique]] = next(iter)
        except StopIteration:
            # none found
            return []
        if unique:
            return [(codim,i)]
        else:
            # pick up rest:
            components = [[i,[pr,unique]]] + list(iter)
            return [(codim,i) for i,[pr,unique] in components]

#################################################################
#################################################################
#################################################################
#################################################################

class LGTautClass (SageObject):
    """
    The class of a LevelGraph in the tautological ring of the stratum.

    This is similar to tautclass of admcycles but probably not close enough to justify inheritance...

    INPUT:

      * G : LevelGraph
      * R : Tautological ring of some stratum (preferably the _paren_stratum of G)
      * coefficient : the coefficient (default=1)
    """
    def __init__(self, G, R, coefficient=1):
        self._G = G
        self._R = R
        self._coefficient = coefficient
        self._l = G.numberoflevels()
        self._levels = [] # initialised later
        self._prod_list = []
        self._prod_isoms = []
        self._compute_prod()
        self._prod_set = set(self._prod_list)
        self._undegenerations = [] # initialised later
        self._leg_maps = [] # initialised later

    def __repr__(self):
        return "LGTautClass(G=%r,R=%r,coefficient=%r)" % (self._G,self._R,self._coefficient)
    def __str__(self):
        return ''.join([str(coeffiecient), "*", str(self._G), " as class in the Tautological Ring ", str(self._R)])

    ## comparisons are based on _prod_set, i.e. writing G as a product of divisors
    ## Note that these are "inverted", as Gamma_1 < Gamma_2 if Gamma_2 is over Gamma_1, i.e. is the product of a subset of divisors
    def __le__(self,other):
        # overload <=
        if isinstance(other,LGTautClass):
            return self._prod_set >= other._prod_set
        else:
            return NotImplemented
    def __lt__(self,other):
        # overload <
        if isinstance(other,LGTautClass):
            return self._prod_set > other._prod_set
        else:
            return NotImplemented
    def __ge__(self,other):
        # overload >=
        if isinstance(other,LGTautClass):
            return self._prod_set <= other._prod_set
        else:
            return NotImplemented
    def __gt__(self,other):
        # overload >
        if isinstance(other,LGTautClass):
            return self._prod_set < other._prod_set
        else:
            return NotImplemented
    def __eq__(self,other):
        # overload ==
        if isinstance(other,LGTautClass):
            return self._prod_set == other._prod_set
        else:
            return NotImplemented

    ## Multiplication
    def __mul__(self,other):
        if isinstance(other,LGTautClass):
            # Multiplication of two graphs works by combining their prod_sets and adding normal bundles for divisors that appear in both graphs
            # Note that we have to be more careful in case the product of divisors consists of several graphs (i.e. the prod_list is not unique)
            union = self._prod_set.union(other._prod_set)
            isec = self._prod_set.intersection(other._prod_set)
            # sort these
            union = sorted(list(union))
            isec = sorted(list(isec))
            ## TODO!!!

        elif isinstance(other,Integer) or isinstance(other,RationalNumber):
            # This currently doesn't really work, as Sage raises a TypeError instead of returning NotImplemented...
            # to be precise: self*3 is ok, 3*self raises TypeError :-/
            self._coefficient *= other
        else:
            return NotImplemented
    def __rmul__(self,other):
        return self.__mul__(other)

    def _compute_prod(self):
        """
        Find the indices of delta(i) in BIC and the appropriate isomorphisms.
        """
        for i in range(1,self._l):
            D = self._G.delta(i,quiet=True)
            try:
                (index,isom) = self._R._find_in_BICs(D)
            except TypeError:
                raise RuntimeError("delta(%i) of"%i, G, "is not in BIC!")
            self._prod_list += [index]
            self._prod_isoms += [isom]

    def _find_undegenerations(self):
        """
        Initialise the list _undegenerations consisting of the l-1 codimension l-1 graphs obtained by squish_vertical and _und_isoms consisting of the isomorphisms

        More precisely:
        _undegenerations = [x_0,...,x_l-1]
        where x_i is the tuple (c,j) such that the graph of R._graphs[c][j] is isomorphic to self._G.squish_vertical(internal_level_number(i))
        _leg_maps = [f_0,...,f_l-1]
        where f_i is the leg map of the (first) isomorphism squish_vertical(i) -> R._graphs[x_i] with all squished legs of self._G assigned None
        """
        self._undegenerations = []
        self._leg_maps = []
        for l in range(self._l-1):
            # squish
            (G,success,legs_lost) = self._G.squish_vertical(self._G.internal_level_number(l),quiet=True,adddata=True)
            # record squished edges
            leg_map = dict(zip(legs_lost,len(legs_lost)*[None]))
            # find candidates:
            # the prod_list of squish_horizontal(l) is the prod_list of self with the l-th item removed (this is the only divisor that's obtained by NOT squishing the l-th level)
            prod_list = deepcopy(self._prod_list)
            prod_list.pop(l)
            candidates = self._R.find_graph_as_prod(prod_list)
            found = False
            for cand in candidates:
                candidate = self._R._graphs[cand[0]][cand[1]]._G
                if candidate == G:
                    # leg_map is the identity
                    leg_map.update([(n,n) for n in G.leglist])
                    found = True
                    break
                # calculate isomorphisms
                (iso,isos) = G.is_isomorphic(candidate,adddata=True)
                if iso:
                    # isomorphisms consist of a dictionary of vertices, legs and levels
                    # pick first
                    (dV,dL,dLev) = isos[0]
                    leg_map.update(dL)
                    found = True
                    break
            if not found:
                raise RuntimeError("Oops, squishing level", l, "of", self, "does not seem to yield a known level graph, but", G)
            self._undegenerations += [cand]
            self._leg_maps += [leg_map]

    def as_product(self):
        """
        Write G as a product of divisors.

        Returns a list of indices of self._BIC.
        Note that these are not sorted, but correspond to the delta(i) that was applied (so essentially [delta(i) for i in levels])
        """
        return self._prod_list

    def _init_level_list(self):
        """
        Initialise the level list with the LevelStrata for all levels.
        """
        self._levels = [self._G.stratum_from_level(l) for l in range(self._l)]

    def init_psi_list(self):
        """
        Create psi classes for all LevelStrata in _levels.

        Return number of classes created.
        """
        self._init_level_list()
        tot = 0
        for ls in self._levels:
            tot += ls.init_psi_classes(self)
        return tot

#################################################################
#################################################################
#################################################################
#################################################################

class LGPsiClass (SageObject):
    """
    A Psi class on a LevelStratum of a LevelGraph G for the marked point n.

    INPUT :

      * X : LevelStratum Psi lives on
      * G : LGTautClass associated to some LevelGraph
      * n : Marked point of the LevelStratum
    """
    def __init__(self,X,G,n):
        self._X = X
        self._LG = G
        self._G = G._G # LevelGraph
        self._n = n # note that this will usually be a tuple (!)
        self._R = G._R # StratTautRing
        self._l = self._G.levelofleg(n)

    def __repr__(self):
        return "LGPsiClass(X=%r,G=%r,n=%r)" % (self._X,self._G, self._n)
    def __str__(self):
        return "Psi class of point %s on %s of Graph %s" % (self._n,self._X,self._G)

    def get_prod(self):
        """
        Return associated level graph as a product of BICs.
        """
        return self._LG.as_product()

#################################################################
#################################################################
#################################################################
#################################################################

class PsiProd(SageObject):
    """
    A (formal) product of Psi classes.

    INPUT :

      * R : Tautological Ring of some stratum
      * Psis : List of LGPsiClass objects in R
      * coefficient (default = 1)
    """
    def __init__(self,R,Psis=[],coefficient=1):
        self._R = R
        self._Psis = Psis
        self._coefficient = coefficient

    def __repr__(self):
        return "PsiProd(R=%r,Psis=%r,coefficient=%r)" % (self._R,self._Psis,self._coefficient)
    def __str__(self):
        str = "Product of Psi classes in %s: %s" % (self._R,self._coefficient)
        for psi in self._Psis:
            str += "*" + str(psi)
        return str
