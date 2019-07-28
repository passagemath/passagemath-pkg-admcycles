from __future__ import absolute_import

import admcycles.diffstrata.levelgraph

from sage.structure.sage_object import SageObject

from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.functions.other import factorial

from sage.misc.flatten import flatten
from sage.functions.generalized import sign

import sys
import time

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
    # (only one 1) or 2**n-1-a power of 2 (only one 0)
    illegal = sorted([2**k for k in range(n)] + [0,2**n-1] +
                     [2**n-1-2**k for k in range(n)])
    for i in range(2**n):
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
    for i in range(2**n):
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
    # i.e. only 0 and 2**n-1 are illegal
    illegal = [0,2**n-1]
    for i in range(2**n):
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
    for i in range(3**n):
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

    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=Stratum((1,1),bare=True)
        Projective stratum of signature (1, 1)
        sage: X.find_all(quiet=True)
        All preimages calculated!
        Stratum (1, 1)
        Total graphs found: 37
        More precisely, we now have
        1 graphs of codimension 0 ; of these 0 have a horizontal edge.
        5 graphs of codimension 1 ; of these 1 have a horizontal edge.
        11 graphs of codimension 2 ; of these 7 have a horizontal edge.
        14 graphs of codimension 3 ; of these 13 have a horizontal edge.
        6 graphs of codimension 4 ; of these 6 have a horizontal edge.
        Total graphs: 37  
        All graphs found are stored in .graph_list()
        Adopting graphs....

        Note that one would usually not set bare=True and then both steps are done in one with many intermediate steps (good for longer calculations!) and the final result is written to a file.

        To check if extracting levels and calculating their dimension works:

        sage: X.check_dims()
        Codimension 0 Graph 0: Level sums ok!
        Codimension 1 Graph 0: Level sums ok!
        Codimension 1 Graph 1: Level sums ok!
        Codimension 1 Graph 2: Level sums ok!
        Codimension 1 Graph 3: Level sums ok!
        Codimension 2 Graph 0: Level sums ok!
        Codimension 2 Graph 1: Level sums ok!
        Codimension 2 Graph 2: Level sums ok!
        Codimension 2 Graph 3: Level sums ok!
        Codimension 3 Graph 0: Level sums ok!
        True
        sage: X.check_dims(quiet=True)
        True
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
                    X._graphs[i] += [admcycles.diffstrata.levelgraph.LevelGraph.insideStratum(*eval(line),stratum=X)]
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
        G = admcycles.diffstrata.levelgraph.LevelGraph.fromPOlist([self._g],[range(1,self._n+1)],[],self._sig,[0])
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
    def _go_up_by_one(self,G):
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
    def zigzag(self,quiet=False):
        """
        Perform a zigzag search for graphs, i.e. starting at lowest level,
        go up one level, degenerate these 1-dim graphs and continue this
        process until no new graphs are found.

        quiet=True suppresses (almost) all output.

        Returns the list of newly found graphs.
        """
        if self.graph_list()[self.dim()] == []:
            print "No graphs of top codimension found yet, please find one first!"
            return -1
        newgraphs = 0
        G = self.graph_list()[self.dim()][0]
        if not quiet:
            print "Starting in codimension", G.codim(), "with graph"
            print G
            print "Determining all one-dimensional graphs that degenerate to this one..."
        (graph_list,new) = self.go_up_by_one(G,adddata=True,quiet=True)
        newgraphs += new
        if not quiet:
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
            if not quiet:
                print "Iteration", i
                print "Calculating all zero-dimensional degenerations of the codimension", G.codim()-1, "graphs:"
            newlowestgraphs = 0 # better safe than sorry ;)
            num_of_new_graphs = len(self.graph_list()[-2][secondhighestcodimlength:])
            localcount = 0
            for j,g in enumerate(self.graph_list()[-2][secondhighestcodimlength:]):
                if not quiet:
                    print "Iteration", i, ": Degenerating graph", j+1, "/", num_of_new_graphs, g, "..."
                (graph_list,new) = self.go_down_by_one(g,adddata=True,quiet=True)
                newgraphs += new
                localcount += new
                newlowestgraphs += new
                if not quiet:
                    print "Found", new, "new", _graph_word(new) + ". (Total found in this iteration: ", localcount, ")"
            secondhighestcodimlength = len(self.graph_list()[-2])
            if newlowestgraphs == 0:
                if not quiet:
                    print "No new graphs found on lowest level ---- done!"
                break
            if not quiet:
                print "Iteration", i
            num_of_new_graphs = len(self.graph_list()[-1][highestcodimlength:])
            localcount = 0
            if not quiet:
                print "Determining all one-dimensional graphs that degenerate to the", num_of_new_graphs, "newly found graphs of top codimension..."
            for j,g in enumerate(self.graph_list()[-1][highestcodimlength:]):
                if not quiet:
                    print "Iteration", i, ": Graph", j+1, "/", num_of_new_graphs, ": Going up one level from", g, "..."
                (graph_list,new) = self.go_up_by_one(g,adddata=True,quiet=True)
                newgraphs += new
                localcount += new
                if not quiet:
                    print "Found", new, "new", _graph_word(new) + ". (Total found in this iteration: ", localcount, ")"
            highestcodimlength = len(self.graph_list()[-1])
            i += 1
        if not quiet:
            print "Zigzag search produced a total of", newgraphs, "new graphs. Hopefully we have all low-dimensional graphs now ;-)"
        return newgraphs

    def find_all(self,quiet=False):
        """
        Attempt to find all boundary components in self (via zigzag search) and write these to file.

        If quiet=True, only the final list is printed, no in-between information, nothing is written to file (mainly for the doctest)
        """
        if not quiet:
            print "Searching for boundary components..."
            print "Digging...",
        (graph_list,new) = self.dig_down(True,True)
        if not quiet:
            if len(self.graph_list()[-1]) > 0:
                print "Found graph of (top) codimension", self.dim(), "and a total of", new, "new", _graph_word(new) + "."
            print "Performing zigzag search..."
        try:
            newz = self.zigzag(quiet)
        except KeyboardInterrupt:
            print "\n-------Keyboard Interrupt!-----\n"
            self._print_graphs(len(flatten(self.graph_list())))
            return -1
        if newz == -1:
            # no bottom level graph found ...
            return new
        new += newz
        bottom_level_graphs = len(self.graph_list()[-2])
        if not quiet:
            print "Searching for preimages of", bottom_level_graphs, "one-dimensional graphs..."
        try:
            for i, g in enumerate(self.graph_list()[-2]):
                if not quiet:
                    print "Going up all the way: Graph", i+1, "/", bottom_level_graphs, g
                (graph_list,newfound) = self.go_up(g,adddata=True,quiet=quiet)
                new += newfound
        except KeyboardInterrupt:
            print "\n-------Keyboard Interrupt!-----\n"
            self._print_graphs(len(flatten(self.graph_list())))
            return -1
        print "All preimages calculated!"
        self._print_graphs(new)
        print "Adopting graphs...."
        self._adopt_all()
        self._bare = False # if it was initialised bare, it's not really anymore...
        if not quiet:
            self.write_to_file()
            return new
        else:
            return None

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
        smooth_stratum = admcycles.diffstrata.levelgraph.LevelGraph.fromPOlist([self._g],[range(1,self._n+1)],[],list(self._sig),[0],quiet=True)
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
            z_ij = i_i_* (ch(E_i**top)_j) for i in bic and j until dimension of the top component (divdim[i]) (each of deg j+1)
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
        # * simplify: y**k * x_i = 0 if k > divdim[i]
        for i in range(bic):
            self.ctop = sum([self.ctop.monomial_coefficient(m)*m for m in self.ctop.monomials() if not (self.y**(self._divdim[i]+1)*self.x[i]).divides(m)])
            for j in range(divdim[i]):
                self.ctop = sum([self.ctop.monomial_coefficient(m)*m for m in self.ctop.monomials() if not (self.y**(self._divdim[i]+1)*self.z[i][j]).divides(m)])


    ## Helper methods (this is not very safe!)
    def my_exp(self,x):
        return [x**d/factorial(d) for d in range(self._m+1)]

    def cotodd(self,i):
        """
        l_i*(1-e**(-x_i))/x_i
        i in range(bic)
        """
        return [(-1)**d * self._l[i] * self.x[i]**d / factorial(d+1) for d in range(self._m+1)]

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
            pk = (-1)**(k) * (k+1) * c[k+1]
        for i in range(k):
            if (k-i) < r:
                pk += (-1)**(k-i+1) * p[i]*c[k-i]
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
            ek += (-1)**(i-1)*E[k-i]*p[i]
        E.append(1/k*ek)
    return (E)
