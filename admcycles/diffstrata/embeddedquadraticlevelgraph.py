from __future__ import absolute_import
from __future__ import print_function

import itertools
from collections import defaultdict

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.matrix.constructor import matrix # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error
from sage.misc.cachefunc import cached_method # pylint: disable=import-error
from sage.rings.rational_field import QQ # pylint: disable=import-error
from sage.arith.functions import lcm # pylint: disable=import-error

from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph

class EmbeddedQuadraticLevelGraph(SageObject):
    """
    QuadraticLevelGraph inside a generalised quadratic stratum.

    Note that the points of the enveloping GeneralisedQuadraticStratum are of
    the form (i,j) where i is the component and j the index of sig of that
    component, while the points of the level graph are numbers 1,...,n.

    Thus, dmp is a dictionary mapping integers to tuples of integers.

    Attributes:
        QLG (QuadraticLevelGraph): underlying QuadraticLevelGraph
        Q (GeneralisedQuadraticStratum): enveloping stratum
        dmp (dict): (bijective!) dictionary marked points of QLG -> points of stratum
        dmp_inv (dict): inverse of dmp
        dlevels (dict): (bijective!) dictionary levels of QLG -> new level numbering
        dlevels_inv (dict): inverse of dlevels
        automorphisms (list of list of dicts): automorphisms
        codim (int): codimension of QuadraticLevelGraph in stratum
        number_of_levels (int): Number of levels of self.
    """
    def __init__(self,Q,QLG,dmp,dlevels):
        """
        Initialises EmbeddedQuadraticLevelGraph.
        
        Args:
            QLG (QuadraticLevelGraph): underlying QuadraticLevelGraph
            Q (GeneralisedQuadraticStratum): enveloping stratum
            dmp (dictionary): (bijective!) dictionary marked points of QLG -> points of stratum
            dlevels (dictionary): (bijective!) dictionary levels of QLG -> new level numbering
        """
        self.QLG = QLG
        self.Q = Q
        self.dmp = dmp
        self.dmp_inv = {value: key for key, value in dmp.items()}
        self.dlevels = dlevels
        self.dlevels_inv = {value: key for key, value in dlevels.items()}
        self.codim = self.QLG.codim()
        self.number_of_levels = len(set(self.dlevels.keys()))

    def __repr__(self):
        return "EmbeddedQuadraticLevelGraph(Q=%r,QLG=%r,dmp=%r,dlevels=%r)" % (self.Q, self.QLG, self.dmp, self.dlevels)
    def __str__(self):
        return ("Embedded Quadratic Level Graph consisting of %s with point dictionary %s and level dictionary %s"
                    % (self.QLG, self.dmp, self.dlevels))

    def explain(self):
        """
        A more user-friendly display of __str__ :-)

        EXAMPLES ::

        """
        def _list_print(L):
            if len(L) > 1:
                s = ['s ']
                for x in L[:-2]:
                    s.append('%r, ' % x)
                s.append('%r ' % L[-2])
                s.append('and %r.' % L[-1])
                return ''.join(s)
            else:
                return ' %r.' % L[0]
        def _num(i):
            if i == 1:
                return 'one edge'
            else:
                return '%r edges' % i
        print("QuadraticLevelGraph embedded into stratum %s with:" % self.Q)
        QLG = self.QLG
        for l in range(QLG.numberoflevels()):
            internal_l = QLG.internal_level_number(l)
            print("On level %r:" % l)
            for v in QLG.verticesonlevel(internal_l):
                print("* A vertex (number %r) of genus %r" % (v, QLG.genus(v)))
        levels_of_mps = list(set([QLG.level_number(QLG.levelofleg(leg)) for leg in self.dmp]))
        print("The marked points are on level%s" % _list_print(sorted(levels_of_mps)))
        print("More precisely, we have:")
        for leg in self.dmp:
            print("* Marked point %r of order %r on vertex %r on level %r" % \
                    (self.dmp[leg], QLG.orderatleg(leg), QLG.vertex(leg), QLG.level_number(QLG.levelofleg(leg))))
        print("Finally, we have %s. More precisely:" % _num(len(QLG.edges)))
        edge_dict = {e : (QLG.vertex(e[0]), QLG.vertex(e[1])) for e in QLG.edges}
        edge_dict_inv = {}
        for k, v in edge_dict.items():
            if v in edge_dict_inv:
                edge_dict_inv[v].append(k)
            else:
                edge_dict_inv[v] = [k]
        for e in edge_dict_inv:
            print("* %s between vertex %r (on level %r) and vertex %r (on level %r) " % #with prong%s" %
                    (_num(len(edge_dict_inv[e])), 
                    e[0], QLG.level_number(QLG.levelofvertex(e[0])),
                    e[1], QLG.level_number(QLG.levelofvertex(e[1])),
                    # _write_prongs()
                    ))#_list_print([QLG.prong(ee) for ee in edge_dict_inv[e]])))

    def __eq__(self,other):
        if not isinstance(other, EmbeddedQuadraticLevelGraph):
            return False
        return self.QLG == other.QLG and self.dmp == other.dmp and self.dlevels == other.dlevels
                
    def is_legal(self):
        """
        Check the R-GRC for self.
        
        Returns:
            bool: result of R-GRC.
        """
        # Note that if there aren't any covers, we must return false.
        return any([ELG.is_legal() for ELG in self.canonical_covers()])

    def is_isomorphic(self,other):
        """
        Check if self and other are isomorphic (as EmbeddedQuadraticLevelGraphs).
        
        Args:
            other (EmbeddedQuadraticLevelGraph): Graph to check isomorphism.
        
        Returns:
            bool: True if there exists at least one isomorphism.
        """
        # TODO: Check embedding!
        if not isinstance(other, EmbeddedQuadraticLevelGraph):
            return False
        try:
            next(self.isomorphisms(other))
            return True
        except StopIteration:
            return False
    
    @property
    def automorphisms(self):
        """
        The automorphisms of self (as automorphisms of the underlying LevelGraph,
        respecting the embedding, see doc of isomorphisms).
        
        Returns:
            list: list of tuples:
                dict: map of vertices
                dict: map of legs
        
        EXAMPLES ::

        """
        if not self._automorphisms:
            self._automorphisms = list(self.isomorphisms(self))
        return self._automorphisms

    def isomorphisms(self,other):
        """
        Generator yielding the "next" isomorphism of self and other.

        Note that while this gives an "isomorphism" from self.LG to other.LG, this
        is not necessarily an isomorphism of the LevelGraphs (the numbered points may
        be permuted if this is "fixed" by the embedding).
        
        Args:
            other (EmbeddedQuadraticLevelGraph): The (potentially) isomorphic EmbeddedQuadraticLevelGraph.
        
        Yields:
            tuple: The next compatible isomorphism:
                dict: vertices of self.QLG -> vertices of other.QLG
                dict: legs of self.QLG -> legs of other.QLG
        """
        #### Isomorphisms of EmbeddedQuadraticLevelGraphs:
        ## An isomorphism of EmbeddedQuadraticLevelGraph is a set of compatible level isomorphisms.
        ## We iterate through the isomorphisms on each level and yield whenever we find
        ## compatible levelisomorphisms for all levels.
        ## Note that we use dlevels for this, as these should be compatible.
        # There are (at least) two ways in which this can be optimised:
        # * don't go through the entire product before checking edge compatibility!
        # * choose a smart ordering of levels (e.g. number of vertices)
        isom_vertices = {}
        isom_legs = {}
        for level_isos in itertools.product(*[self._level_iso(other,l) for l in self.dlevels.values()]):
            for level_iso_v, level_iso_l in level_isos:
                isom_vertices.update(level_iso_v)
                isom_legs.update(level_iso_l)
            # check edge compatibility
            for e in self.QLG.edges:
                if (isom_legs[e[0]],isom_legs[e[1]]) not in other.QLG.edges:
                    break
            else:  # no break
                yield isom_vertices.copy(), isom_legs.copy()

    def _level_iso(self,other,l):
        """
        Generator yielding the "next" isomorphism of level l of self and other.

        Here, l is a value of dlevels (this should be compatible).

        Note that we require the graph to have no horizontal edges, i.e. the level
        contains no edges!

        TODO: * Maybe add future horizontal support?
              * Maybe use relative level number instead? (this seems to give weird behaviour
                right now...)
        
        Args:
            other (EmbeddedQuadraticLevelGraph): The embedded graph we are checking for isomorphism.
            l (int): Level number (embedded into the stratum, i.e. value of dlevels).
        
        Yields:
            tuple: the next isomorphism of levels:
                dict: vertices of self.LG -> vertices of other.LG
                dict: legs of self.LG -> legs of other.LG
        """
        #### Isomorphisms of levels:
        ## An isomorphism of levels consist of
        ## * a map: vertices to vertices
        ## * a map: legs to legs
        ## respecting:
        ## * the genus,
        ## * the number of legs on every vertex,
        ## * the order at every leg,
        ## * the marked points of the stratum (via dmp).
        ####
        # First, we extract the data for level l from self and other.
        # Note that we do not use stratum_from_level to avoid all the overhead.
        # TODO: All this should be cached!!
        l_self = self.QLG.internal_level_number(l)
        l_other = other.QLG.internal_level_number(l)
        # we need to be careful to distinguish the indices in the list of genera
        # of the LevelGraph from the actual genera.
        vv_self_idx = self.QLG.verticesonlevel(l_self)  # list of indices
        vv_other_idx = other.QLG.verticesonlevel(l_other)  # list of indices
        if len(vv_self_idx) != len(vv_other_idx):
            return
        vv_self = [self.QLG.genus(i) for i in vv_self_idx]  # list of genera
        vv_other = [other.QLG.genus(i) for i in vv_other_idx]  # list of genera
        # extract the legs: (nested lists)
        legs_self = [self.QLG.legsatvertex(v) for v in vv_self_idx]
        legs_other = [other.QLG.legsatvertex(v) for v in vv_other_idx]
        # build dictionary: leg -> index in vv
        leg_dict_self = {l:i for i,legs in enumerate(legs_self) for l in legs}
        leg_dict_other = {l:i for i, legs in enumerate(legs_other) for l in legs}
        if len(leg_dict_self) != len(leg_dict_other):
            return
        # for quick checks, we create sorted lists of the orders at each vertex
        order_sorted_self = [sorted([self.QLG.orderatleg(l) for l in legs]) 
                                for legs in legs_self]
        order_sorted_other = [sorted([other.QLG.orderatleg(l) for l in legs]) 
                                for legs in legs_other]
        # We create the two maps as dictionaries:
        # index of vv_self -> index of vv_other
        isom_vert = {}
        # leg number (on self.LG) -> leg number (on other.LG)
        isom_legs = {}
        # We also want to keep track of whom we've already mapped:
        # source is a dictionary: genus -> list of indices of vv_self
        source = {}
        for i, g in enumerate(vv_self):
            try:
                source[g].append(i)
            except KeyError:
                source[g] = [i]
        # target is a dictionary: genus -> list of indices of vv_other
        target = {}
        for i, g in enumerate(vv_other):
            try:
                target[g].append(i)
            except KeyError:
                target[g] = [i]
        # for the legs we build copies of the nested lists to manipulate
        legs_source = [legs[:] for legs in legs_self]
        legs_target = [legs[:] for legs in legs_other]
        # Next, we exclude some deal-breakers:
        # * The same genera must appear.
        if sorted(vv_self) != sorted(vv_other):
            return
        # * The same embedded points have to be on this level (they have to be
        # mapped to each other!)
        # In particular, this gives a part of the leg map (and thus also of the
        # vertex map).
        for p_self, p in self.dmp.items():  # p is the "shared" point of the stratum
            p_other = other.dmp_inv[p]
            # If neither point is on this level, we continue:
            if not (p_self in leg_dict_self or p_other in leg_dict_other):
                continue
            # The vertex of p_self must map to that of p_other.
            # Three things can fail here:
            # * only one of the two points is on this level.
            if ((p_self in leg_dict_self and p_other not in leg_dict_other) or
                (p_self not in leg_dict_self and p_other in leg_dict_other)):
                return
            v_self = leg_dict_self[p_self]
            v_other = leg_dict_other[p_other]
            # * the points are on incompatible vertices (genus or numbers/orders of legs!)
            if (vv_self[v_self] != vv_other[v_other] or
                len(legs_self[v_self]) != len(legs_other[v_other]) or
                order_sorted_self[v_self] != order_sorted_other[v_other]):
                return
            # * two points are on the same vertex in one case, but on different vertices
            #   in the other. I.e. v_self is already being mapped somewhere other than v_other
            #   or v_other is already being mapped to (by someone else)
            try:
                if isom_vert[v_self] != v_other:
                    return
            except KeyError:  # v_self not being mapped yet, i.e. still in source
                g = vv_other[v_other]
                if v_other in target[g]:  # make sure v_other is still a possible target
                    isom_vert[v_self] = v_other
                    source[g].remove(v_self)
                    target[g].remove(v_other)
                else:
                    return
            # now we can safely map the legs:
            isom_legs[p_self] = p_other
            # and remove them from source and target (so they won't be reassigned later)
            legs_source[v_self].remove(p_self)
            legs_target[v_other].remove(p_other)
        # Next, we construct maps of the remaining vertices.
        # For this, we use a small recursive function:
        curr_v_map = {}
        legal_v_maps = []
        def vertex_maps(sl,tl):
            if not sl:
                # all entries of tl should be None at this point:
                assert(all(tv is None for tv in tl))
                legal_v_maps.append(curr_v_map.copy())
                return
            curr_v = sl.pop()
            curr_legs = len(legs_self[curr_v])
            # try to map curr_v to tl:
            for i,tv in enumerate(tl):
                # we temporarily set "hit" targets to None so we don't have to worry
                # about indexing...
                if tv is None:  
                    continue
                # check if legs _can_ be compatible:
                if (curr_legs != len(legs_other[tv]) or 
                    order_sorted_self[curr_v] != order_sorted_other[tv]):
                    continue
                tl[i] = None
                curr_v_map[curr_v] = tv
                vertex_maps(sl,tl)
                # undo
                del curr_v_map[curr_v]
                tl[i] = tv
            # undo
            sl.append(curr_v)
        # the function for the legs is almost the same, just the condition is different:
        curr_l_map = {}
        legal_l_maps = []
        def leg_maps(sl,tl):
            if not sl:
                # all entries of tl should be None at this point:
                assert(all(tleg is None for tleg in tl))
                legal_l_maps.append(curr_l_map.copy())
                return
            curr_l = sl.pop()
            # try to map curr_l to tl:
            for i, tleg in enumerate(tl):
                # we temporarily set "hit" targets to None so we don't have to worry
                # about indexing...
                if tleg is None:
                    continue
                # check if orders are compatible:
                if self.QLG.orderatleg(curr_l) == other.QLG.orderatleg(tleg):
                    tl[i] = None
                    curr_l_map[curr_l] = tleg
                    leg_maps(sl,tl)
                    # undo
                    del curr_l_map[curr_l]
                    tl[i] = tleg
            # undo
            sl.append(curr_l)
        # Now we build the list of all vertex isomorphisms going through the vertices by genus
        v_isom_list = []
        for g in source:
            legal_v_maps = []  # will get filled by vertex_maps
            vertex_maps(source[g],target[g])
            v_isom_list.append(legal_v_maps[:])  # copy!
        # v_isom_list is now a nested list of maps for each genus.
        # the product consists of tuples, one map for every genus.
        for v_maps in itertools.product(*v_isom_list):
            for v_map in v_maps:
                # this overwrites exactly the vertices in source.
                isom_vert.update(v_map)
            # Finally, the returned vertex map should use the indexing of the
            # LevelGraph, not of the level:
            return_isom_vert = {vv_self_idx[k] : vv_other_idx[v]
                                    for k,v in isom_vert.items()}
            # Now we build all leg maps, again as a product of all maps at vertices.
            # Note: This also included the previously assigned vertices (with marked points...)
            l_isom_list = []
            for v in isom_vert:  
                # Construct leg maps:
                # We work with legs_source and legs_target, i.e. the list
                # of legs with the marked points removed.
                legal_l_maps = []
                leg_maps(legs_source[v],legs_target[isom_vert[v]])
                l_isom_list.append(legal_l_maps[:])  # copy!
            for l_maps in itertools.product(*l_isom_list):
                for l_map in l_maps:
                    isom_legs.update(l_map)
                yield return_isom_vert.copy(), isom_legs.copy()

    def canonical_covers(self):
        """
        Computes all possible canonical covers

        Yields:
            EmbeddedLevelGraph: All possible covers
        """
        from admcycles.diffstrata.levelgraph import LevelGraph

        possible_covers_components = []
        for i in range(self.Q._h0):
            # extract the subgraph corresponding to the connected component i
            vertex_in_component = self.QLG.vertex(self.dmp_inv[(i,0)])
            sage_vertex_in_component = self.QLG.UG_vertex(vertex_in_component)
            sage_subgraph = self.QLG.underlying_graph.subgraph(self.QLG.underlying_graph.connected_component_containing_vertex(sage_vertex_in_component, sort=False))
            subgraph = self.QLG.levelGraph_from_subgraph(sage_subgraph)
            
            # calculate all possible covers of each component
            if self.Q._sig_list[i].difftype == "p":
                possible_covers_components.append(subgraph.canonical_covers_primitive())
            elif self.Q._sig_list[i].difftype == "gs":
                possible_covers_components.append([subgraph.canonical_cover_global_square()])
            else:
                assert False

        # take all possible combinations of covers
        for data in itertools.product(*possible_covers_components):
            newgenera = []
            newlegs = []
            newedges = []
            newpoleorders = {}
            newlevels = []
            dicl = {}
            max_leg = 0 # the currently maximal leg number
            for (_LG, _dicl) in data:
                newgenera += _LG.genera
                newlegs += [[l + max_leg for l in legs] for legs in _LG.legs]
                newedges += [(e1+max_leg, e2+max_leg) for (e1, e2) in _LG.edges]
                newpoleorders.update({l + max_leg: _LG.poleorders[l] for legs in _LG.legs for l in legs})
                newlevels += _LG.levels
                dicl.update({l: [ll+max_leg for ll in lls] for (l, lls) in _dicl.items()})
                max_leg += max(l for legs in _LG.legs for l in legs)
            LG = LevelGraph(newgenera, newlegs, newedges, newpoleorders, newlevels)
            dmp = {}
            for l, dmpscov in self.Q.dmp_cover.items():
                assert len(dmpscov) == len(dicl[self.dmp_inv[l]])
                for i in range(len(dmpscov)):
                    dmp[dicl[self.dmp_inv[l]][i]] = dmpscov[i]
            yield EmbeddedLevelGraph(self.Q.X, LG, dmp, self.dlevels)
