from __future__ import absolute_import
from __future__ import print_function

from copy import deepcopy

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.modules.free_module import FreeModule # pylint: disable=import-error
from sage.rings.integer_ring import ZZ # pylint: disable=import-error
from sage.arith.functions import lcm # pylint: disable=import-error

from sage.misc.flatten import flatten # pylint: disable=import-error
from sage.functions.generalized import sign # pylint: disable=import-error

from sage.misc.cachefunc import cached_method # pylint: disable=import-error

from sage.graphs.graph import Graph # pylint: disable=import-error
# graphics:
from sage.repl.rich_output.pretty_print import show # pylint: disable=import-error
from sage.plot.polygon import polygon2d # pylint: disable=import-error
from sage.plot.text import text # pylint: disable=import-error
from sage.plot.bezier_path import bezier_path # pylint: disable=import-error
from sage.plot.line import line # pylint: disable=import-error
from sage.plot.circle import circle # pylint: disable=import-error

from admcycles.admcycles import GraphIsom
from admcycles.stable_graph import StableGraph as stgraph
import admcycles.diffstrata.levelstratum
from admcycles.diffstrata.sig import Signature

# TODO: Maybe it would be nicer to not have LevelGraph inherit from stgraph
#   but instead consist of vertices and edges that are classes that know the 
#   level structure and enhancements....


class LevelGraph(SageObject):
    r"""
    Create a (stable) level graph.

    NOTE: We don't inherit from stgraph/StableGraph anymore, as LevelGraphs
    should be static objects!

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

    EXAMPLES ::

        Creating a level graph with three components on different levels of genus 1,
        3 and 0. The bottom level has a horizontal node.

        sage: from admcycles.diffstrata import *
        sage: G = LevelGraph.fromPOlist([1,3,0],[[1,2],[3,4,5],[6,7,8,9]],[(2,3),(5,6),(7,8)],[2,-2,0,6,-2,0,-1,-1,0],[-2,-1,0]); G  #  doctest: +SKIP
        LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],True)

        or alternatively:

        sage: LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],True)
        LevelGraph([1, 3, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9]],[(3, 2), (6, 5), (7, 8)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0},[-2, -1, 0],True)

        We get a warning if the graph has non-stable components: (not any more ;-))

        sage: G = LevelGraph.fromPOlist([1,3,0,0],[[1,2],[3,4,5],[6,7,8,9],[10]],[(2,3),(5,6),(7,8),(9,10)],[2,-2,0,6,-2,0,-1,-1,0,-2],[-3,-2,0,-1]); G  # doctest: +SKIP
        Warning: Component 3 is not stable: g = 0 but only 1 leg(s)!
        Warning: Graph not stable!
        LevelGraph([1, 3, 0, 0],[[1, 2], [3, 4, 5], [6, 7, 8, 9], [10]],[(3, 2), (6, 5), (7, 8), (9, 10)],{1: 2, 2: -2, 3: 0, 4: 6, 5: -2, 6: 0, 7: -1, 8: -1, 9: 0, 10: -2},[-3, -2, 0, -1],True)
    """
    def __init__(self,genera,legs,edges,poleorders,levels,quiet=False):
        checks = False
        # stgraph.__init__(self,[int(g) for g in genera],[[int(l) for l in leg_list] for leg_list in legs],edges)
        if len(genera) != len(legs):
            raise ValueError('genera and legs must have the same length')
        self.genera = genera
        self.legs = legs
        self.edges = edges
        self.poleorders = poleorders
        self.levels = levels
        # the signature consists of the marked points that are not half-edges
        sig_list = tuple(poleorders[l] for l in self.list_markings())
        self.sig = Signature(sig_list)
        # associated stgraph...
        self._stgraph = None
        self.k = 1 # in case we want to implement k-differentials
        self._parent_stratum = None
        self.tidy_up() # initiate some things and make sure all is in order
        if checks:
            self.checkadmissible(quiet)
        # self._init_invariant()
        self._has_long_edge = None
        self._is_long = {}
        self._is_bic = None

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
    def __hash__(self):
        return hash(repr(self))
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

    ## reimplementing the admcycles stuff we use:
    @cached_method
    def g(self):
        genus = sum(self.genera) + len(self.edges) - len(self.genera) + ZZ.one()
        assert genus == self.sig.g, "Signature %r does not match %r!" % (self.sig,self)
        return genus

    @property
    def stgraph(self):
        if self._stgraph is None:
            self._stgraph = stgraph([int(g) for g in self.genera],[[int(l) for l in leg_list] for leg_list in self.legs],self.edges)
        return self._stgraph

    @cached_method
    def list_markings(self,v=None):
        r"""
        Return the list of markings (non-edge legs) of self at vertex v.
        """
        if v is None:
            return tuple([j for v in range(len(self.genera)) for j in self.list_markings(v) ])
        s = set(self.legs[v])
        for e in self.edges:
            s -= set(e)
        return tuple(s)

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
    ####    * is_bic :
    ####            returns : boolean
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
    @cached_method
    def vertex(self,leg):
        return self.legdict[leg]
    @cached_method
    def vertex_list(self):
        return list(range(len(self.genera)))
    @cached_method
    def edges_list(self):
        return self.edges
    @cached_method
    def prongs_list(self):
        return [(e,p) for e,p in self.prongs.items()]
    @cached_method
    def levelofvertex(self,v):
        return self.levels[v]
    @cached_method
    def levelofleg(self,leg):
        return self.levelofvertex(self.vertex(leg))
    @cached_method
    def orderatleg(self,leg):
        return self.poleorders[leg]
    @cached_method
    def ordersonvertex(self,v):
        return [self.orderatleg(leg) for leg in self.legsatvertex(v)]
    @cached_method
    def verticesonlevel(self,level):
        return [v for v in range(len(self.genera)) if self.levelofvertex(v) == level]
    @cached_method
    def edgesatvertex(self,v):
        return [e for e in self.edges if self.vertex(e[0]) == v or
                                        self.vertex(e[1]) == v]
    @cached_method
    def legsatvertex(self,v):
        return self.legs[v]
    @cached_method
    def is_halfedge(self,leg):
        """
        Check if leg has an edge attached to it.
        """
        for e in self.edges:
            if e[0] == leg or e[1] == leg:
                return True
        return False
    @cached_method
    def simplepolesatvertex(self,v):
        return [l for l in self.legsatvertex(v) if self.orderatleg(l) == -1]
    @cached_method
    def genus(self,v=None):
        """
        Return the genus of vertex v.
        If v==None, return genus of the complete LevelGraph.
        """
        if v == None:
            return self.g() # from admcycles
        else:
            return self.genera[v]
    @cached_method
    def numberoflevels(self):
        return len(set(self.levels))
    def is_bic(self):
        if self._is_bic is None:
            self._is_bic = self.numberoflevels() == 2 and not self.is_horizontal()
        return self._is_bic
    @cached_method
    def codim(self):
        """
        Return the codim = No. of levels of self + horizontal edges.
        """
        return (self.numberoflevels() - 1
                    + len([e for e in self.edges if self.is_horizontal(e)]))
    @cached_method
    def edgesatlevel(self,level):
        """
        Return list of edges with at least one node at level.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) == level or
                                        self.levelofleg(e[1]) == level]
    @cached_method
    def horizontaledgesatlevel(self,level):
        return [e for e in self.edgesatlevel(level) if self.is_horizontal(e)]
    @cached_method
    def prong(self,e):
        """
        The prong order is the pole order of the higher-level pole +1
        """
        if self.levelofleg(e[0]) > self.levelofleg(e[1]):
            return self.orderatleg(e[0]) + 1
        else:
            return self.orderatleg(e[1]) + 1
    @cached_method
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

    @cached_method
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
    @cached_method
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
    @cached_method
    def is_long(self,e):
        """
        Check if edge e is long, i.e. passes through more than one level.
        """
        try:
            return self._is_long[e]
        except KeyError:
            il = abs(self.level_number(self.levelofleg(e[0])) - self.level_number(self.levelofleg(e[1]))) > 1
            self._is_long[e] = il
            return il
    @cached_method
    def has_long_edge(self):
        if self._has_long_edge is None:
            for e in self.edges:
                if self.is_long(e):
                    self._has_long_edge = True
                    break
            else:
                self._has_long_edge = False
        return self._has_long_edge
    @cached_method
    def lowest_level(self):
        return self.sortedlevels[0]
    @cached_method
    def lowest_vertex(self):
        """
        Return (a) vertex on lowest level.
        """
        return self.verticesonlevel(self.lowest_level())[0]
    def renameleg(self,l,lnew):
        """
        DEPRECATED!!! DO NOT USE!!!!

        Replace leg l by lnew.
        Note that this affects the names of edges and poleorders.

        Todo: Maybe this is better/more effective with a dictionary as in
        admcycles? (But then checking is more subtle...)
        """
        if lnew in self.leglist:
            print("Error: leg", lnew, "is already a leg: ", self.legs)
            print("No replacement made!")
            return False
        elif l not in self.leglist:
            print("Error: leg", l, "not a leg: ", self.legs)
            print("No replacement made!")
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
    @cached_method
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
            print("Warning: " + repr(e) + " is not an edge of this graph!")
            return False
        if self.levelofleg(e[0]) == self.levelofleg(e[1]):
            return True
        else:
            return False
    @cached_method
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
        DEPRECATED!!!! DO NOT USE!!! EVER!!!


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
    @cached_method
    def edgesgoingupfromlevel(self,l):
        """
        Return the edges going up from level l.

        This uses that e[0] is not on a lower level than e[1]!
        (ensured by tidy_up??)
        """
        return [e for e in self.edges if self.levelofleg(e[1])==l and
                                        not self.is_horizontal(e)]
    @cached_method
    def verticesabove(self,l):
        """
        Return list of all vertices above level l.

        If l is None, return all vertices.
        """
        if l is None:
            return list(range(len(self.genera)))
        return [v for v in range(len(self.genera)) if self.levelofvertex(v) > l]
    @cached_method
    def edgesabove(self,l):
        """
        Return a list of all edges above level l, i.e. start and end vertex
        have level > l.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) > l
                                        and self.levelofleg(e[1]) > l]
    @cached_method
    def crosseslevel(self,e,l):
        """
        Check if e crosses level l (i.e. starts > l and ends <= l)
        """
        return self.levelofleg(e[0]) > l and self.levelofleg(e[1]) <= l
    @cached_method
    def edgesgoingpastlevel(self,l):
        """
        Return list of edges that go from above level l to below level l.
        """
        return [e for e in self.edges if self.levelofleg(e[0]) > l
                                        and self.levelofleg(e[1]) < l]
    @cached_method
    def pointtype(self,order):
        if order < 0:
            return "pole"
        elif order == 0:
            return "marked point"
        else:
            return "zero"
    @cached_method
    def automorphisms(self):
        """
        Return list of automorphisms of self.

        Todo: not really sure which ones these are exactly ;) Discuss...
        """
        (_success,auto) = self.is_isomorphic(self,adddata=True)
        return auto
    @cached_method
    def is_meromorphic(self):
        """
        Returns True iff at least one of the MARKED POINTS is a pole.
        """
        return any(self.orderatleg(l) < 0 for l in self.list_markings())
    @cached_method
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
    @cached_method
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
                print("Warning: Illegal orders!")
            admissible = False
        if not self.is_stable(quiet):
            if not quiet:
                print("Warning: Graph not stable!")
            admissible = False
        if not self.checkedgeorders(quiet):
            if not quiet:
                print("Warning: Illegal orders at a node!")
            admissible = False
        return admissible

    @cached_method
    def checkorders(self,quiet=False):
        """
        Check if the orders add up to k*(2g-2) on each component.
        """
        for v, g in enumerate(self.genera):
            if sum(self.ordersonvertex(v)) != self.k*(2*g-2):
                if not quiet:
                    print("Warning: Component " + repr(v) + " orders add up to " +
                        repr(sum(self.ordersonvertex(v))) +
                        " but component is of genus " + repr(g))
                return False
        return True

    @cached_method
    def is_stable(self,quiet=False):
        """
        Check if graph is stable.
        """
        # total graph:
        e = 2*self.genus() - 2 + len(self.leglist)
        if e < 0:
            if not quiet:
                print("Warning: Total graph not stable! 2g-2+n = " + repr(e))
            return False

        # components:
        for v in range(len(self.genera)):
            if 3*self.genus(v) - 3 + len(self.legsatvertex(v)) < 0:
                if not quiet:
                    print("Warning: Component " + repr(v) + " is not stable: g = "
                        + repr(self.genus(v)) + " but only "
                        + repr(len(self.legsatvertex(v))) + " leg(s)!")
                return False
        return True

    @cached_method
    def checkedgeorders(self,quiet=False):
        """
        Check that the orders at nodes (i.e. edges) sum to -1 and that lower
        level has lower order.
        """
        for e in self.edges:
            orders = self.orderatleg(e[0]) + self.orderatleg(e[1])
            if orders != -2:
                if not quiet:
                    print("Warning: Orders at edge " + repr(e) + " add up to " +
                        repr(orders) + " instead of -2!")
                return False
            # iff the pole order at e[0] is > the poleorder at e[1], e[0] should be on a higher level than e[1]
            if (sign(self.orderatleg(e[0]) - self.orderatleg(e[1]))
                    != sign(self.levelofleg(e[0]) - self.levelofleg(e[1]))):
                if not quiet:
                    print("Warning: Orders at edge " + repr(e) +
                        " do not respect level crossing!")
                    print("Poleorders are", 
                        (self.orderatleg(e[0]),self.orderatleg(e[1])), 
                        "but levels are",  
                        (self.levelofleg(e[0]),self.levelofleg(e[1]))
                    )
                return False
        return True

    #################################################################
    ### End checks
    #################################################################

    #################################################################
    ### Cleanup functions
    ### DO NOT USE!!! LevelGraphs should be static!!!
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
        DEPRECATED!!! DO NOT USE!!! EVER!!!!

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
        DEPRECATED!!! DO NOT USE!!! LevelGraphs should be static!!!

        This should be used _only_ for intialisation!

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
        # hopfully we don't need this anymore...
        # for i, e in enumerate(self.edges):
        #     if self.levelofleg(e[0]) < self.levelofleg(e[1]):
        #         self.edges[i] = (e[1],e[0])
        # self._clean_poleorders()
        # construct the "underlying graph" (as a sage graph)
        # the edges are labeled by their "real" name,
        # the vertices are of the form (i,g_i,'LG')
        # NOTE: In the case of an EmbeddedLevelGraph, vertices "at infinity" might
        # be added to this!
        self.underlying_graph = Graph([[self.UG_vertex(i) for i in range(len(self.genera))],
                    [(self.UG_vertex(self.vertex(e[0])), self.UG_vertex(self.vertex(e[1])), e)
                                        for e in self.edges]],
                    format='vertices_and_edges', loops=True, multiedges=True)

    def UG_vertex(self, v):
        """
        Vertex of the underlying graph corresponding to v.
        
        Args:
            v (int): vertex number (index of self.genera)
        
        Returns:
            tuple: tuple encoding the vertex of the Underlying Graph.
        """
        return (v, self.genera[v], 'LG')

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

    def stratum_from_level(self,l,excluded_poles=None):
        """
        Return the LevelStratum at (relative) level l.

        Args:
            l (int): relative level number (0,...,codim)
            excluded_poles (tuple, defaults to None): a list of poles (legs of the graph,
                that are marked points of the stratum!) to be ignored for r-GRC.

        Returns:
            LevelStratum: the LevelStratum, i.e. 
                * a list of Signatures (one for each vertex on the level)
                * a list of residue conditions, i.e. a list [res_1,...,res_r]
                    where each res_k is a list of tuples [(i_1,j_1),...,(i_n,j_n)]
                    where each tuple (i,j) refers to the point j (i.e. index) on the
                    component i and such that the residues at these points add up
                    to 0.
                * a dictionary of legs, i.e. n -> (i,j) where n is the original
                    number of the point (on the LevelGraph self) and i is the 
                    number of the component, j the index of the point in the signature tuple.
                Note that LevelStratum is a GeneralisedStratum together with
                a leg dictionary.
        """
        if self.is_horizontal():
            print("Error: Cannot extract levels of a graph with horizontal edges!")
            return None
        internal_l = self.internal_level_number(l)
        # first, we extract the obvious information from self at this level:
        vv = self.verticesonlevel(internal_l)
        legs_on_level = []
        sigs = []
        res_cond = []
        leg_dict = {}
        for i,v in enumerate(vv):
            legs_on_level += [deepcopy(self.legsatvertex(v))]
            leg_dict.update([(n,(i,j)) for j,n in enumerate(legs_on_level[-1])])
            sig_v = Signature(tuple(self.orderatleg(leg) for leg in legs_on_level[-1]))
            sigs += [sig_v]
        # Now we hunt for residue conditions.
        # We work with the underlying graph to include the "level at infinity":
        # We "cheat" here, to catch the edges going up from level l: These are the
        # edges of the graph above level l-1 that have a vertex on level l:
        # (see below for parsing of these edges)
        ee = [] 
        for e in self.UG_above_level(internal_l - 1).edges():
            for UG_vertex in e[:2]:
                if UG_vertex[2] == 'res':
                    continue
                if self.levelofvertex(UG_vertex[0]) == internal_l:
                    ee.append(e)
                    break
        G = self.UG_above_level(internal_l)
        conn_comp = G.connected_components_subgraphs()
        # Residue conditions are obtained by sorting the poles on this level
        # by connected component of G they are attached to (note that this
        # includes the "level at infinity"!)
        for c in conn_comp:
            # if there is a free pole in c, we ignore this component
            if self._redeemed_by_merom_in_comp(c,excluded_poles=excluded_poles):
                continue
            res_cond_c = []
            # Otherwise we record all poles to attached to this component in one
            # residue condition:
            for e in ee:
                # We work with edges of the underlying graph here, so we have to
                # be a bit more careful. Recall that edges of the underlying graph are of
                # the form:
                # * (UG_vertex, UG_vertex, edge name) if it's an edge of LG or
                # * (UG_vertex, UG_vertex, resiedgej) if it's an edge to level infinity
                # Here UG_vertex is either of the form (vertex number, genus, 'LG') or 
                # (i, 0, 'res') where
                # i is the number of the vertex at infinity and resiedgej is the edge
                # connecting the residue i to the leg j (of self).
                if e[0] in c or e[1] in c:
                    # res_cond contains tuples (i,j) where i is the index of the 
                    # component and j the index of the pole in sig_i.
                    #
                    # We need find the vertex on this level (i.e. not in c)
                    if e[0] in c:
                        UG_vertex = e[1]
                    else:
                        UG_vertex = e[0]
                    # to find the pole on v, we have to distinguish if this is an
                    # edge of self or if it connects to a residue at infinity:
                    edge = e[2]
                    if 'res' in edge:
                        # the leg is the number after 'edge' in the edge string:
                        _, leg = edge.split('edge')
                        leg = int(leg)
                    else:
                        # edge consists of (leg_top,leg_bot) and leg_bot is on level i:
                        leg = edge[1]
                    # We retrieve the stratum point from leg_dict:
                    res_cond_c += [leg_dict[leg]]
            if res_cond_c:
                res_cond += [res_cond_c]
        return admcycles.diffstrata.levelstratum.LevelStratum(sigs,res_cond,leg_dict)

    def UG_vertices_above_level(self,l):
        """
        The vertices above (internal) level l (including possible vertices at infinity).

        Used for checking residue conditions.
        
        Args:
            l (int): internal level number
        
        Returns:
            list: list of vertices of self.underlying_graph
        """
        # note that verticesabove checks for >l
        vertices_above = [self.UG_vertex(i) for i in self.verticesabove(l)]
        vertices_above += [v for v in self.underlying_graph.vertices() if v[2] == 'res']
        return vertices_above
    
    def UG_above_level(self,l):
        """
        Subgraph of Underlying Graph (including vertices at infinity) (strictly) above
        (relative!) level l.
        
        Args:
            l (int): relative level number
        
        Returns:
            SAGE Graph: subgraph of self.underlying_graph with all vertices strictly
                above level l.
        """
        internal_l = self.internal_level_number(l)
        vertices = self.UG_vertices_above_level(internal_l)
        abovegraph = self.underlying_graph.subgraph(vertices)
        return abovegraph

    #################################################################
    #### Check Residue condition (via inconvenient vertices/edges)
    #################################################################

    # @cached_method
    # def connectedcompabovelevel(self,l,adddata=False):
    #     """
    #     Return the number of connected components of self above level l.
    #     Setting adddata=True returns a list [G,ee,ee'] where:
    #     * G is a list of the connected components as a list of LevelGraphs
    #     * ee is the edges going up from level l
    #     * ee' is the edges going by level l (without stopping)
    #     """
    #     ee = self.edgesgoingupfromlevel(l)
    #     # total graph is connected, so if there is only one edge going up,
    #     # we are done!
    #     if len(ee) == 1:
    #         if not adddata:
    #             return 1
    #         else:
    #             return ([self.extract(self.verticesabove(l),self.edgesabove(l))],
    #                     ee,self.edgesgoingpastlevel(l))
    #     # construct the associated subgraph of underlying_graph
    #     G = self.underlying_graph.subgraph([(i,self.genera[i]) 
    #                                             for i in self.verticesabove(l)])
    #     if not adddata:
    #         return G.connected_components_number()
    #     else:
    #         # reconstruct LevelGraphs from connected components of G:
    #         conn_comp = []
    #         # note that connected_components gives a list of the vertices of
    #         # each connected components
    #         for c in G.connected_components_subgraphs():
    #             conn_comp += [self.levelGraph_from_subgraph(c)]
    #         return (conn_comp,ee,self.edgesgoingpastlevel(l))

    @cached_method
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

    def _redeemed_by_merom_in_comp(self,G,excluded_poles=None):
        """
        Check if there is a pole in the subgraph G (intended to be a connected component above a vertex).

        excluded_poles are ignored (for r-GRC).

        Returns boolean (True = exists a pole)
        """
        if excluded_poles is None:
            excluded_poles = []
        for w in G.vertices():
            if w[2] == 'res':  # vertex at infinity
                continue
            for l in self.list_markings(w[0]):
                if (self.orderatleg(l) < 0) and (not l in excluded_poles):
                    return True
        return False

    @cached_method
    def is_illegal_vertex(self,v,excluded_poles=None):
        """
        Check if vertex is inconvenient and is not redeemed, i.e.
        * v is inconvenient
        * there are no two seperate edges to the same connected component above (i.e. loop above)
        * if meromorphic: v is not connected to higher level marked poles

        We can also pass a tuple (hashing!) of poles that are to be excluded because of 
        residue conditions.

        Return boolean
        """
        if not self.is_inconvenient_vertex(v):
            return False
        l = self.levelofvertex(v)
        # in the underlying_graph, vertices are of the form (index in genera, genus, 'LG'):
        v_graph = self.UG_vertex(v)
        # edges not going down from v:
        ee = [e for e in self.edgesatvertex(v) if self.levelofleg(e[0]) >= l
                                                and self.levelofleg(e[1]) >= l]
        # in the holomorphic case, legal inconvenient vertices need at least two edges not going down
        if len(ee) < 1 and not self.is_meromorphic():
            return True
        # check if v has two edges into one connected component that don't lie below v,
        # i.e. if v can be redeemed:
        abovegraph = self.UG_above_level(l-1)
        cc = self.underlying_graph.subgraph([w
                for w in abovegraph.connected_component_containing_vertex(v_graph)
                        if w[2] == 'res' or self.levelofvertex(w[0]) >= l])
        cc.delete_vertex(v_graph)
        conn_comp = cc.connected_components_subgraphs()
        if excluded_poles is None:
            excluded_poles = []
        freepoles = len([l for l in self.list_markings(v) 
                            if (self.orderatleg(l) < 0) and (not l in excluded_poles)])
        for G in conn_comp:
            # edges from v to G:
            # (Careful: cc does not have any edges with v anymore, so we must use abovegraph!)
            eeG = [e for e in abovegraph.edges() 
                                if (e[0] == v_graph and e[1] in G.vertices())
                                            or (e[1] == v_graph and e[0] in G.vertices())]
            if len(eeG) > 1:
                # redeemed :-)
                return False
            # in the meromorphic case, we also check if a "free" pole exists in a connected component above v
            if self.is_meromorphic() and self._redeemed_by_merom_in_comp(G,excluded_poles=excluded_poles):
                freepoles += 1
        if freepoles >= 2:
            # redeemed :-)
            return False
        return True

    @cached_method
    def is_illegal_edge(self,e,excluded_poles=None):
        """
        Check if edge is illegal, i.e. if
        * e is horizontal (not loop) and
        * there no simple loop over e
        * there is no "free" pole over each end point

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        Return boolean
        """
        if not self.is_horizontal(e) or (e[0] == e[1]):
            return False
        # check if there is a simple loop above e, i.e. if the subgraph
        # above e is still connected after e is removed (e is not a bridge)
        l = self.levelofleg(e[0])
        # note that verticesabove checks for >l
        abovegraph = self.UG_above_level(l-1)
        # edges are encoded by (self.vertex(e[0]),self.vertex(e[1]),e) in
        # underlying_graph!
        cut = abovegraph.is_cut_edge((self.UG_vertex(self.vertex(e[0])), self.UG_vertex(self.vertex(e[1])), e))
        # True = e is a cut-edge, i.e. connected components increase when removing e, i.e. no loop above, 
        #       i.e. illegal unless also meromorphic
        # False = graph has a loop, i.e. not illegal
        if not cut:
            return False
        else:
            if self.is_meromorphic():
                # if there are "free" poles above the endpoints, we are still fine
                abovegraph.delete_edge((self.UG_vertex(self.vertex(e[0])), self.UG_vertex(self.vertex(e[1])), e))
                polesfound = 0
                for l in e:
                    v = self.vertex(l)
                    G = abovegraph.connected_component_containing_vertex(self.UG_vertex(v))
                    if self._redeemed_by_merom_in_comp(abovegraph.subgraph(G),excluded_poles=excluded_poles):
                        polesfound += 1
                if polesfound == 2:
                    # we are fine
                    return False
        # no redemption :/
        return True

    @cached_method
    def is_legal(self,quiet=False,excluded_poles=None):
        """
        Check if self has illegal vertices or edges.

        excluded_poles may be a tuple (hashing!) of poles to be excluded for r-GRC.

        Return boolean
        """
        for v in range(len(self.genera)):
            if self.is_illegal_vertex(v,excluded_poles=excluded_poles):
                if not quiet:
                    print("Vertex", v, "is illegal!")
                return False
        for e in self.edges:
            if self.is_illegal_edge(e,excluded_poles=excluded_poles):
                if not quiet:
                    print("Edge", e, "is illegal!")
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
            print("Warning: " + repr(e) + " is not a horizontal edge -- Not contracting.")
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

    def squish_vertical_slow(self,l,adddata=False,quiet=False):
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
                print("Warning: Illegal level to contract: " + repr(l))
            if adddata:
                return (self,False,None)
            else:
                return self

        if not quiet:
            print("Squishing levels", l, "and", ll)

        vv = self.verticesonlevel(ll)
        # edges that go to next lower level, i.e. will be contracted
        ee = [e for e in self.edgesatlevel(l) if self.levelofleg(e[1]) == ll
                                                and not self.is_horizontal(e)]

        if not quiet:
            print("Contracting edges", ee)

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

    def squish_vertical(self,l,adddata=False,quiet=True):
        """
        Squish the level l (and the next lower level!) and return the new graph.

        Implementation:
        At the moment, we remember all the edges (ee) that connect level l to
        level l-1. We then create a new LevelGraph with the same data as self,
        the only difference being that all vertices of level l-1 have now been
        assigned level l. We then remmove all edges in ee.

        (In contrast to the old squish_vertical_slow, this is now done in
        one step and not recursively so we avoid a lot of the copying of graphs.)

        In particular, all points and edges retain their numbering (only the level might have changed).

        WARNING: Level l-1 does not exist anymore afterwards!!!
        
        Args:
            l (int): (internal) level number
            adddata (bool, optional): For legacy reasons, do not use. Defaults to False.
            quiet (bool, optional): No output. Defaults to True.
        
        Returns:
            LevelGraph: new levelgraph with one level less.
        """
        if l == None:
            return self
        ll = self.nextlowerlevel(l)
        levelset = set([l,ll])
        if ll == False:
            if not quiet:
                print("Warning: Illegal level to contract: " + repr(l))
            else:
                return self
        vertices = self.verticesonlevel(l) + self.verticesonlevel(ll)
        # edges that go to next lower level, i.e. will be contracted
        edges = [e for e in self.edges 
                    if set([self.levelofleg(e[0]), self.levelofleg(e[1])]) == levelset]
        # we use two dictionaries for quick lookup while we reorder the info:
        genus_of_vertex = {v : self.genus(v) for v in vertices}
        vertex_of_leg = {leg : v for v in vertices for leg in self.legsatvertex(v)}
        legs_of_vertex = {v : self.legsatvertex(v)[:] for v in vertices}
        deleted_legs = []
        while edges:
            start, end = edges.pop()
            v = vertex_of_leg[start]
            w = vertex_of_leg[end]
            del vertex_of_leg[start]
            del vertex_of_leg[end]
            legs_of_vertex[v].remove(start)
            legs_of_vertex[w].remove(end)
            deleted_legs.extend([start,end])
            if v == w:
                # if e (now) connects a vertex to itself, increase its genus
                genus_of_vertex[v] += 1
            else:
                # if e connects two different vertices, combine their data
                # (moving everything from w to v)
                genus_of_vertex[v] += genus_of_vertex[w]
                del genus_of_vertex[w]
                for leg in legs_of_vertex[w]:
                    vertex_of_leg[leg] = v
                    legs_of_vertex[v].append(leg)
                del legs_of_vertex[w]
        # Build new graph with this data:
        # We use sets for more efficient lookup:
        vertices = set(vertices)
        deleted_legs = set(deleted_legs)

        newgenera = []
        newlegs = []
        newlevels = []
        # we copy the untouched vertices and insert the new ones:
        for v in range(len(self.genera)):
            if v in vertices:
                if v in genus_of_vertex:
                    newgenera.append(genus_of_vertex[v])
                    newlegs.append(legs_of_vertex[v][:])
                    newlevels.append(l)
                # otherwise it has been deleted
            else:
                newgenera.append(self.genus(v))
                newlegs.append(self.legsatvertex(v)[:])
                newlevels.append(self.levelofvertex(v))

        # for the edges, we remove those with a delted edge:
        newedges = []
        for start, end in self.edges:
            if start in deleted_legs:
                assert end in deleted_legs
                continue
            assert not end in deleted_legs
            newedges.append((start, end))
        # for the new poleorders, we only have to remove the deleted legs:
        newpoleorders = {leg : p for leg, p in self.poleorders.items() if not leg in deleted_legs}
        
        return LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,True)

    def delta(self,k,quiet=False):
        """
        Squish all levels except for the k-th.

        Note that delta(1) contracts everything except top-level and that the argument is interpreted via internal_level_number

        WARNING: Currently giving an out of range level (e.g. 0 or >= maxlevel) squishes the entire graph!!!

        Return the corresponding divisor.
        """
        G = self
        if self.is_horizontal():
            print("Error: Cannot delta a graph with horizontal edges!")
            return deepcopy(G)
        # recursive squishing forces us to go backwards, as the lower squished
        # level is always removed.
        for i in reversed(range(self.numberoflevels()-1)):
            # unfortunately delta and squish use slightly incompatible level
            # numbering, as the "illegal" squish here is k-1
            if abs(k)-1 == i:
                continue
            if not quiet:
                print("Squishing level", i)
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
    #### DEPRECATED!!! DO NOT USE!!! EVER!!!!
    #################################################################
    # def normal_bundle_degree(self,e):
    #     """
    #     Calculate the degree of the normal bundle of a divisor using the edge e (the result should be independent of e!)

    #     Note that this only works if self is inside a stratum!
    #     """
    #     if not self.codim() == 1:
    #         print("Error:", self, "is not a divisor!")
    #         return False
    #     if self._parent_stratum == None:
    #         print("Error: No parent stratum!")
    #         return False
    #     # THIS IS SUPER PRIMITIVE AND SLOW, IT SHOULD BE SERIOUSLY RETHOUGHT!!!
    #     gg1 = [] # delta(1) should be applied
    #     gg2 = [] # delta(2) should be applied
    #     ll = [] # collection of lcm's
    #     for g in self._parent_stratum.nh_graphs()[2]:
    #         if not g.has_long_edge():
    #             continue
    #         if self.became_long(e,g,1,True):
    #             gg1 += [g]
    #             D = g.delta(2,True)
    #             ll += [lcm([l for ee,l in D.prongs_list()])]
    #         elif self.became_long(e,g,2,True):
    #             gg2 += [g]
    #             D = g.delta(1,True)
    #             ll += [lcm([l for ee,l in D.prongs_list()])]
    #     return ll

    # def became_long(self,e,g,i,quiet=False):
    #     """
    #     Check if edge e became long in graph g, where delta(i) of g is isomorphic to self.
    #     """
    #     D = g.delta(i,True)
    #     check, isoms = self.is_isomorphic(D,True)
    #     if not check:
    #         if not quiet:
    #             print("Error: delta(%s) of" % i, g, "should be isomorphic to", self, "but isn't!")
    #         return False
    #     for phi in isoms:
    #         # phi consists of [vertex dictionary, leg dictionary, level dictionary]
    #         if g.is_long((phi[1][e[0]],phi[1][e[1]])):
    #             return True
    #     return False


    #################################################################
    #### Isomorphisms
    #### DEPRECATED!!!! USE EmbeddedLevelGraphs instead!
    #################################################################
    def _init_invariant(self):
        """
        Compute a bunch of invariants (as a quick check for not isommorphic).
        Up to now we have:
        * sorted list of genera (by level)
        * number of edges
        * number of levels
        * names and pole orders of marked points
        * sorted list of pole orders
        """
        self._invariant = (
                len(self.edges),
                self.codim(),
                [(l,self.orderatleg(l)) for l in sorted(self.list_markings())],
                sorted([self.orderatleg(l) for l in self.leglist]))
    def invariant(self): # overloaded from admcycles
        # TODO!!! Check why this is sometimes not OK!!!
        self._init_invariant()
        return self._invariant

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
        DEPRECATED!!! Instead, use EmbeddedLevelGraph!!!

        Check if self is isomorphic to other.
        Return boolean + list of isomorphisms if adddata=True.

        Note that our isomorphisms are stgraph isomorphisms plus a dictionary
        translating the level structure of self into that of other.

        At the moment we use admcycles.GraphIsom and check which of these
        preserve the LevelGraph structure (using the above invariants, though!)
        Probably it would be much faster to reimplement this for LevelGraphs
        as it seems quite redundant as is...
        """
        isoms = GraphIsom(self.stgraph,other.stgraph)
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
    def twist_group(self,quiet=True,with_degree=False):
        """
        Calculate the index of the simple twist group inside the twist group.

        with_degree=True: return a tuple (e,g) where
            * e = index of simple twist in twist
            * g = index of twist group in level rotation group

        WARNING!! STRANGE BUG IN COMPLICATED STRATA!!!
        """
        # horizontal edges => trivial twist group :-)
        if self.is_horizontal():
            return 1
        N = len(self.edges)
        M = FreeModule(ZZ,N)
        # kernel of projections to Z/prong Z
        K = M.submodule([M.basis()[i]*self.prong(e)
                            for i,e in enumerate(self.edges)])
        if not quiet:
            print("kernel:", K)
        # submodule generated by edges crossing level i
        # i.e. image of R^Gamma (level rotation group) in ZZ^edges
        t_basis = [sum([M.basis()[i] for i,e in enumerate(self.edges)
                        if self.crosseslevel(e,self.internal_level_number(l))])
                                for l in range(1,self.numberoflevels())]
        E = M.submodule(t_basis)
        if not quiet:
            print("t-module:", E)
        # simple twist group: lcm of delta(l) edge prongs*t_i
        deltas = [self.delta(l,True) for l in range(1,self.numberoflevels())]
        if not quiet:
            print("deltas:", deltas)
        ll = [lcm([d.prong(e) for e in d.edges]) for d in deltas]
        if not quiet:
            print("lcms:", ll)
        st_basis = [sum([ll[l-1] * M.basis()[i] for i,e in enumerate(self.edges)
                        if self.crosseslevel(e,self.internal_level_number(l))])
                                for l in range(1,self.numberoflevels())]
        S = M.submodule(st_basis)
        if not quiet:
            print("simple twist group:")
            print(S)
            print("Intersection:")
            print(K.intersection(E))
        # K.intersection(E) = Twist group (in ZZ^edges)
        tw_gr = K.intersection(E)
        if with_degree:
            return (S.index_in(tw_gr),tw_gr.index_in(E))
        else:
            return S.index_in(tw_gr)

    def orbifoldorder(self):
        return self.twist_group()*len(self.automorphisms())
    #################################################################
    #### Degenerations ---- i.e. going down
    #### DEPRECATED!!! DO NOT USE!!! EVER!!!
    #################################################################
    #################################################################
    #### The idea is that we explicitly do all 1-dim degenerations
    #### (and only those!)
    #################################################################

    # def add_loop(self,v,quiet=False):
    #     """
    #     Add a (horizontal) loop at vertex v.
    #     """
    #     if self.genus(v) == 0:
    #         if not quiet:
    #             print("Error! Can't add a loop to a genus 0 component.")
    #         return self
    #     returngraph = deepcopy(self)
    #     # create new legs
    #     #### How many choices for this are there??
    #     #### This should tell us the multiplicities...
    #     startleg = returngraph.newleg(v,-1)
    #     endleg = returngraph.newleg(v,-1)
    #     # add edge
    #     returngraph.edges.append((startleg,endleg))
    #     # reduce genus
    #     returngraph.genera[v] -= 1
    #     # clean up
    #     returngraph.tidy_up()
    #     return returngraph

    # def split_horizontal(self,v,dl,lg=[0,0],adddata=False,quiet=False):
    #     """
    #     Split the node v horizontally.
    #     If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g.
    #     dl should be a dictionary {leg:component} where the component is
    #     0 for the left vertex and 1 for the right vertex for all the legs at v.

    #     Returns the new graph or a copy of self if there was a problem.

    #     If adddata = True, we return a tuple (G,bool) where G is the above
    #     graph and bool is a boolean success.
    #     """
    #     # check input:
    #     if sum(lg) != self.genus(v):
    #         if not quiet:
    #             print("Illegal splitting of genus!", lg, self.genus(v))
    #         if adddata:
    #             return (deepcopy(self),False)
    #         else:
    #             return deepcopy(self)
    #     # this is potentially long and not really necessary...
    #     if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
    #                 not all(dl[k] in [0,1] for k in dl)):
    #         if not quiet:
    #             print("Illegal dictionary of legs:", dl)
    #         if adddata:
    #             return (deepcopy(self),False)
    #         else:
    #             return deepcopy(self)
    #     # check if dl gives legitimate pole orders (we add a -1 at each node)
    #     if ((sum([self.orderatleg(k) for k in dl if dl[k]==0]) - 1
    #                 != self.k*(2*lg[0]-2)) or
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==1]) - 1
    #                 != self.k*(2*lg[1]-2))):
    #         if not quiet:
    #             print("Dictionary of legs", dl, "gives illegal poleorders!")
    #         if adddata:
    #             return (deepcopy(self),False)
    #         else:
    #             return deepcopy(self)

    #     newgenera = deepcopy(self.genera)
    #     newlegs = deepcopy(self.legs)
    #     newedges = deepcopy(self.edges)
    #     newpoleorders = deepcopy(self.poleorders)
    #     newlevels = deepcopy(self.levels)
    #     # new node and level
    #     newgenera.append(lg[1])
    #     newlevels.append(self.levelofvertex(v))
    #     # adjust genus
    #     newgenera[v] = lg[0]
    #     # split legs
    #     newlegs[v] = [l for l in dl if dl[l] == 0]
    #     newlegs.append([l for l in dl if dl[l] == 1])
    #     returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
    #     # add horizontal edge
    #     e0 = returngraph.newleg(v,-1)
    #     e1 = returngraph.newleg(-1,-1) # last entry
    #     returngraph.edges.append((e0,e1))
    #     returngraph.tidy_up()
    #     # check if this was legal!
    #     if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
    #         if adddata:
    #             return (returngraph,True)
    #         else:
    #             return returngraph
    #     else:
    #         if not quiet:
    #             print("Illegal split attempted!")
    #         if adddata:
    #             return (deepcopy(self),False)
    #         else:
    #             return deepcopy(self)

    # def split_vertical(self,v,dl,lp=[0,-2],lg=[0,0],adddata=False,quiet=False):
    #     """
    #     Split the node v vertically (with one edge!).
    #     If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g.
    #     lp should be a list of poleorders for the new edge.
    #     dl should be a dictionary {leg:component} where the component is
    #     0 for the top vertex and 1 for the bottom vertex for all the legs at v.

    #     Returns the new graph or None if there was a problem.

    #     If adddata = True, we return a tuple (G,e) where G is the above
    #     graph and e is the edge that was inserted.
    #     """
    #     # check input:
    #     if sum(lg) != self.genus(v):
    #         if not quiet:
    #             print("Illegal splitting of genus!", lg, self.genus(v))
    #         if adddata:
    #             return (None,())
    #         else:
    #             return None
    #     # this is potentially long and not really necessary...
    #     if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
    #                 not all(dl[k] in [0,1] for k in dl)):
    #         if not quiet:
    #             print("Illegal dictionary of legs:", dl)
    #         if adddata:
    #             return (None,())
    #         else:
    #             return None
    #     # check if dl gives legitimate pole orders on each new vertex
    #     if sum(lp) != -2 or (
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0]
    #                 != self.k*(2*lg[0]-2)) or
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[1]
    #                 != self.k*(2*lg[1]-2))
    #             ):
    #         if not quiet:
    #             print("Illegal poleorders for new edge:", lp)
    #             print("Top: ", sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0])
    #             print("Bottom: ", sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[1])
    #         if adddata:
    #             return (None,())
    #         else:
    #             return None
    #     newgenera = deepcopy(self.genera)
    #     newlegs = deepcopy(self.legs)
    #     newedges = deepcopy(self.edges)
    #     newpoleorders = deepcopy(self.poleorders)
    #     newlevels = deepcopy(self.levels)
    #     # new node and adjust genus:
    #     newgenera[v] = lg[0]
    #     newgenera.append(lg[1])
    #     # split legs
    #     newlegs[v] = [l for l in dl if dl[l] == 0]
    #     newlegs.append([l for l in dl if dl[l] == 1])
    #     # adjust levels: insert new level below current and move all
    #     # lower levels down by 1
    #     l = self.levelofvertex(v)
    #     for i,lev in enumerate(newlevels):
    #         if lev < l:
    #             newlevels[i] -= 1
    #     newlevels.append(l-1)

    #     returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
    #     # add vertical edge
    #     e0 = returngraph.newleg(v,lp[0])
    #     e1 = returngraph.newleg(-1,lp[1]) # last entry
    #     returngraph.edges.append((e0,e1))
    #     returngraph.tidy_up()
    #     # check if this was legal!
    #     if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
    #         if adddata:
    #             return (returngraph,(e0,e1))
    #         else:
    #             return returngraph
    #     else:
    #         if not quiet:
    #             print("Illegal split attempted!")
    #         if adddata:
    #             return (None,())
    #         else:
    #             return None

    # def split_banana(self,v,dl,lp=[[0,-2],[0,-2]],lg=[0,0],adddata=False, quiet=False):
    #     """
    #     Split the node v as a vertical banana (with two edges!).
    #     If genus(v)=g > 0, lg should be a list [g_1,g_2] with g_1 + g_2 = g-1.
    #     lp should be a list of poleorders for the new edges.
    #     dl should be a dictionary {leg:component} where the component is
    #     0 for the top vertex and 1 for the bottom vertex for all the legs at v.

    #     Note: This does not give a triangle (for the 1-dim case), that's a cherry splitting...

    #     Returns the new graph or None if there was a problem.

    #     If adddata = True, we return a tuple (G,bool) where G is the above
    #     graph and bool is a boolean success.
    #     """
    #     # check input:
    #     if sum(lg) != self.genus(v)-1:
    #         if not quiet:
    #             print("Illegal splitting of genus!", lg, self.genus(v))
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     # this is potentially long and not really necessary...
    #     if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
    #                 not all(dl[k] in [0,1] for k in dl)):
    #         if not quiet:
    #             print("Illegal dictionary of legs:", dl)
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     # check if dl gives legitimate pole orders (after split)
    #     if sum(lp[0]) != -2 or sum(lp[1]) != -2 or (
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0]
    #                 != self.k*(2*lg[0]-2)) or
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1] + lp[1][1]
    #                 != self.k*(2*lg[1]-2))
    #             ):
    #         if not quiet:
    #             print("Illegal poleorders for new edges:", lp)
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     newgenera = deepcopy(self.genera)
    #     newlegs = deepcopy(self.legs)
    #     newedges = deepcopy(self.edges)
    #     newpoleorders = deepcopy(self.poleorders)
    #     newlevels = deepcopy(self.levels)
    #     # new node and adjust genus:
    #     newgenera[v] = lg[0]
    #     newgenera.append(lg[1])
    #     # split legs
    #     newlegs[v] = [l for l in dl if dl[l] == 0]
    #     newlegs.append([l for l in dl if dl[l] == 1])
    #     # adjust levels: insert new level below current and move all
    #     # lower levels down by 1
    #     l = self.levelofvertex(v)
    #     for i,lev in enumerate(newlevels):
    #         if lev < l:
    #             newlevels[i] -= 1
    #     newlevels.append(l-1)

    #     returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
    #     # add vertical edges
    #     e0 = returngraph.newleg(v,lp[0][0])
    #     e1 = returngraph.newleg(-1,lp[0][1]) # last entry
    #     returngraph.edges.append((e0,e1))
    #     e0 = returngraph.newleg(v,lp[1][0])
    #     e1 = returngraph.newleg(-1,lp[1][1]) # last entry
    #     returngraph.edges.append((e0,e1))
    #     returngraph.tidy_up()
    #     # check if this was legal!
    #     if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
    #         if adddata:
    #             return (returngraph,True)
    #         else:
    #             return returngraph
    #     else:
    #         if not quiet:
    #             print("Illegal split attempted!")
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None

    # def split_cherry(self,v,dl,lp=[[0,-2],[0,-2]],lg=[0,0,0],adddata=False, quiet=False):
    #     """
    #     Split the node v as a cherry (inserting two edges and two  vertices!).
    #     If genus(v)=g > 0, lg should be a (legal) list [g_1,g_2,g_3], where g_1 is the genus of the higher vertex and g_2,g_3 are the two on lower level.
    #     lp should be a list of poleorders for the new edges.
    #     dl should be a dictionary {leg:component} where the component is
    #     0 for the top vertex and 1 or 2 for the corresponding bottom vertex for all the legs at v.

    #     Note: This can result in a triangle if v has a loop!

    #     Returns the new graph or None if there was a problem.

    #     If adddata = True, we return a tuple (G,bool) where G is the above
    #     graph and bool is a boolean success.
    #     """
    #     # check input:
    #     if sum(lg) != self.genus(v):
    #         if not quiet:
    #             print("Illegal splitting of genus!", lg, self.genus(v))
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     # this is potentially long and not really necessary...
    #     if (sorted(list(dl)) != sorted(self.legsatvertex(v)) or
    #                 not all(dl[k] in [0,1,2] for k in dl)):
    #         if not quiet:
    #             print("Illegal dictionary of legs:", dl)
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     # check if dl gives legitimate pole orders (after split)
    #     if sum(lp[0]) != -2 or sum(lp[1]) != -2 or (
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0]
    #                 != self.k*(2*lg[0]-2)) or
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1]
    #                 != self.k*(2*lg[1]-2)) or
    #             (sum([self.orderatleg(k) for k in dl if dl[k]==2]) + lp[1][1]
    #                 != self.k*(2*lg[2]-2))
    #             ):
    #         if not quiet:
    #             print("Illegal poleorders for new edges:", lp)
    #             print("Top:", sum([self.orderatleg(k) for k in dl if dl[k]==0]) + lp[0][0] + lp[1][0])
    #             print("Bottom left:", sum([self.orderatleg(k) for k in dl if dl[k]==1]) + lp[0][1])
    #             print("Bottom right:", sum([self.orderatleg(k) for k in dl if dl[k]==2]) + lp[1][1])
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None
    #     newgenera = deepcopy(self.genera)
    #     newlegs = deepcopy(self.legs)
    #     newedges = deepcopy(self.edges)
    #     newpoleorders = deepcopy(self.poleorders)
    #     newlevels = deepcopy(self.levels)
    #     # new nodes and adjust genus:
    #     newgenera[v] = lg[0]
    #     newgenera.append(lg[1])
    #     newgenera.append(lg[2])
    #     # split legs
    #     newlegs[v] = [l for l in dl if dl[l] == 0]
    #     newlegs.append([l for l in dl if dl[l] == 1])
    #     newlegs.append([l for l in dl if dl[l] == 2])
    #     # adjust levels: insert new level below current and move all
    #     # lower levels down by 1
    #     l = self.levelofvertex(v)
    #     for i,lev in enumerate(newlevels):
    #         if lev < l:
    #             newlevels[i] -= 1
    #     newlevels.append(l-1)
    #     newlevels.append(l-1)

    #     returngraph = LevelGraph(newgenera,newlegs,newedges,newpoleorders,newlevels,quiet)
    #     # add vertical edges
    #     e0 = returngraph.newleg(v,lp[0][0])
    #     e1 = returngraph.newleg(-2,lp[0][1]) # second to last entry
    #     if not quiet:
    #         print("Adding edge", (e0,e1))
    #     returngraph.edges.append((e0,e1))
    #     e0 = returngraph.newleg(v,lp[1][0])
    #     e1 = returngraph.newleg(-1,lp[1][1]) # last entry
    #     if not quiet:
    #         print("Adding edge", (e0,e1))
    #     returngraph.edges.append((e0,e1))
    #     returngraph.tidy_up()
    #     # check if this was legal!
    #     if returngraph.is_legal(quiet) and returngraph.checkadmissible(quiet):
    #         if adddata:
    #             return (returngraph,True)
    #         else:
    #             return returngraph
    #     else:
    #         if not quiet:
    #             print("Illegal split attempted!")
    #         if adddata:
    #             return (None,False)
    #         else:
    #             return None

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
        print(legtext)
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

def smooth_LG(sig):
    """
    The smooth (i.e. one vertex) LevelGraph in the stratum (sig).
    
    Args:
        sig (Signature): signature of the stratum.
    
    Returns:
        LevelGraph: The smooth graph in the stratum.
    """
    return LevelGraph.fromPOlist([sig.g],[list(range(1,sig.n+1))],[],sig.sig,[0])
