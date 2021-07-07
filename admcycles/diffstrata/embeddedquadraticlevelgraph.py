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
from admcycles.diffstrata.sig import QuadraticSignature
import admcycles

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
    def __init__(self,Q,covering,dmp,dmp_cover,dlevels):
        """
        Initialises EmbeddedQuadraticLevelGraph.
        
        Args:
            Q (GeneralisedQuadraticStratum): enveloping stratum
            QLG (QuadraticLevelGraph): underlying QuadraticLevelGraph
            dmp (dictionary): (bijective!) dictionary marked points of base -> points of stratum
            dmp_cover (dictionary): (bijective!) dictionary marked points of cover -> points of stratum
            dlevels (dictionary): (bijective!) dictionary levels of QLG -> new level numbering
            cover (EmbeddedLevelGraph): The (choosen) canonicla cover of self
            dcover (dictionary): dictionary legs of cover -> legs of self
        """
        self.covering = covering
        self.QLG = covering.base
        self.ELG_cover = EmbeddedLevelGraph(Q.X, covering.cover, dmp_cover, dlevels)
        self.Q = Q
        self.dmp = dmp
        self.dmp_inv = {value: key for key, value in dmp.items()}
        self.dmp_cover = dmp_cover
        self.dmp_cover_inv = {value: key for key, value in dmp_cover.items()}
        self.dlevels = dlevels
        self.dlevels_inv = {value: key for key, value in dlevels.items()}
        self.codim = self.QLG.codim()
        self.number_of_levels = len(set(self.dlevels.keys()))
        self._top = None
        self._bot = None

    @classmethod
    def fromEmbeddedLevelGraph(cls, Q, ELG):
        """
        Creates the EmbeddedQuadraticLevelGraph that is the quotient of ELG.

        Args:
            Q (GeneralisedQuadraticStratum): enveloping stratum
            ELG (EmbeddedLevelGraph): level graph embedded into Q.X

        Raises:
            ValueError: if the given graph doesn't admit a non-empty quadratic
                        quotient

        EXAMPLES ::
        sage: from admcycles.diffstrata import *
        sage: Q = QuadraticStratum((0,), "gs")
        sage: G = Q.smooth_QLG
        sage: assert EmbeddedQuadraticLevelGraph.fromEmbeddedLevelGraph(Q, G.ELG_cover) == G # doctest: +SKIP
        """
        raise NotImplementedError("FIX THIS")

        def _is_valid_involution(LG, inv):
            """
            Check if the given involution produces a valid quadratic quotient.

            We find those by checking
                - there are no genus 1 vertices without fixed points and
                - that the number of fixed points on each vertex statisfies #FP=2g-2 (mod 4),
                - that there aren't more then 2g+2 fixed points per vertex.

            Args:
                LG (LevelGraph): The level graph
                inv (dict, dict): The involution given as (vmap, lmap)

            Returns:
                bool
            """
            (vmap, lmap) = inv

            # Check if inv is an involution
            if any(lmap[lmap[i]] != i for i in lmap):
                return False

            fixed_verts = [v for v in vmap if v == vmap[v]]

            # If there aren't any fixed vertices there can't be any fixed points.
            if len(fixed_verts) == 0:
                return True
            fixed_legs = [l for l in lmap if l == lmap[l]]

            # Fixed points can only sit on fixed vertices, so we only need to check those.
            for v in fixed_verts:
                fixed_legs_v = [l for l in fixed_legs if LG.vertex(l) == v]
                if (len(fixed_legs_v) - 2*LG.genera[v] + 2) % 4 != 0:
                    return False
                if len(fixed_legs_v) > 2*LG.genera[v] + 2:
                    return False
            return True

        friend_dmp = {l: Q.involution[ll] for (l, ll) in ELG.dmp.items()}
        friend = EmbeddedLevelGraph(Q.X, ELG.LG, friend_dmp, ELG.dlevels)
        # It's not clear to me if the quotient depends on the choosen involution.
        # For now, we compute all possible quotients and complain if they aren't
        # isomorphic.
        # TODO: Solve this problem.
        quot = None
        for inv in friend.isomorphisms(ELG):
            if not _is_valid_involution(ELG.LG, inv):
                continue
            dcover = {}
            QLG = ELG.LG.quadratic_quotient(inv, dcover)
            dmp = {dcover[l]: Q.dcover[ll] for (l, ll) in ELG.dmp.items()}
            newQuot = cls(Q, QLG, dmp, ELG.dlevels, ELG, dcover)
            if not newQuot.is_legal(): # TODO: checking for is_empty should be
                                       #sufficient.
                continue
            if quot is None:
                quot = newQuot
            else:
                if not quot.is_isomorphic(newQuot):
                    print("Quotients of %r are NOT isomorphic: %r, %r" % (ELG, quot, cls(Q, QLG, dmp, ELG.dlevels, ELG, dcover)))
                    assert False

        if quot is None:
            raise ValueError("Graph %r does not admit a non-empty quadratic \
                             quotient" % (ELG,))
        return quot

    def __repr__(self):
        return "EmbeddedQuadraticLevelGraph(Q=%r,covering=%r,dmp=%r,dmp_cover=%r,dlevels=%r)" % (self.Q, self.covering, self.dmp, self.dmp_cover, self.dlevels)
    def __str__(self):
        return ("Embedded Quadratic Level Graph consisting of %s with point dictionary %s and %s and level dictionary %s"
                    % (self.covering, self.dmp, self.dmp_cover, self.dlevels))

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
        return self.covering == other.covering and self.dmp == other.dmp and self.dmp_cover == other.dmp_cover and self.dlevels == other.dlevels

    def is_empty(self):
        """
        Check if self is empty.
        """
        return any(self.level(l).is_empty() \
                for l in range(self.number_of_levels))
                
    def is_legal(self):
        """
        Check the R-GRC for self.
        
        Returns:
            bool: result of R-GRC.
        """
        joined_poles = None
        if self.Q._res_cond:
            joined_poles = [[self.dmp_cover_inv[p] for p in poles] \
                            for poles in self.Q._res_cond]
        return self.covering.is_legal(joined_poles=joined_poles) and not self.is_empty()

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

    def level(self, l):
        """
        The generalised quadratic stratum on level l.

        Note that this is cached, i.e. on first call, it is stored in the dictionary
        _level.
        
        Args:
            l (int): relative level number (0,...,codim)
        
        Returns:
            GeneralisedQuadraticStratum: the stratum of level l

        EXAMPLES::
        sage: from admcycles.diffstrata import *
        sage: from admcycles.diffstrata.embeddedquadraticlevelgraph import EmbeddedQuadraticLevelGraph
        sage: from admcycles.diffstrata.quadraticlevelgraph import QuadraticLevelGraph
        sage: Q = QuadraticStratum((2, 2), "p")
        sage: EQLG = next(EmbeddedQuadraticLevelGraph.canonical_covers(Q, QuadraticLevelGraph([1,0],[[1,2],[3,4,5,6]],[(1,3),(2,4)],{1:0,2:0,3:-4,4:-4,5:2,6:2},[0,-1]), {5:(0,0), 6:(0,1)}, {0:0, -1:-1}))
        sage: L1 = EQLG.level(0)
        sage: assert L1._sig_list == [QuadraticSignature((0, 0), 'gs')]
        sage: assert L1._sig_list_cover == [Signature((0, 0)), Signature((0, 0))]
        sage: assert L1._dcover == {(0, 0): (0, 0), (0, 1): (0, 1), (1, 0): (0, 0), (1, 1): (0, 1)}
        sage: L2 = EQLG.level(-1)
        sage: assert L2._sig_list == [QuadraticSignature((-4, -4, 2, 2), 'gs')]
        sage: assert L2._sig_list_cover == [Signature((-2, -2, 1, 1)), Signature((-2, -2, 1, 1))]
        sage: assert L2._dcover == {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3), (1, 0): (0, 0), (1, 1): (0, 1), (1, 2): (0, 2), (1, 3): (0, 3)}

        # TODO : Test residue conditions.

        sage: EQLG = next(EmbeddedQuadraticLevelGraph.canonical_covers(Q, QuadraticLevelGraph([1, 0],[[1, 2, 3], [4, 5, 6]],[(2, 5), (3, 6)],{1: 2, 2: -1, 3: -1, 4: 2, 5: -3, 6: -3},[0, -1]), {1:(0,1), 4:(0,0)}, {0:0, -1:-1}))
        sage: L1 = EQLG.level(0)
        sage: assert L1._sig_list == [QuadraticSignature((-1, -1, 2), 'p')]
        sage: assert L1._sig_list_cover == [Signature((0, 0, 1, 1))]
        sage: assert L1._dcover == {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 2)}
        sage: L2 = EQLG.level(-1)
        sage: assert L2._sig_list == [QuadraticSignature((-3, -3, 2), 'p')]
        sage: assert L2._sig_list_cover == [Signature((-2, -2, 1, 1))]
        sage: assert L2._dcover == {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 2)}
        """
        # We first take the level of the cover.
        level_cover = self.ELG_cover.level(l)

        # Next we create a dict for the involution on the cover of the level.
        legs_in_level = [l for legs in self.covering.cover.legs for l in legs \
                if l in level_cover.leg_dict]
        level_invol = {}
        for l in legs_in_level:
            level_invol[level_cover.leg_dict[l]] = \
                    level_cover.leg_dict[self.covering._ltau[l]]

        # We generate the corresponding quadratic signature.
        # We do this by iterating over all components of the level of the cover
        # and check if they are fixed by the involution or interchanged.
        to_process = list(range(level_cover._h0))
        sig_list = []
        dcover = {}
        res_cond = []
        while to_process:
            # We pick one component we haven't processed yet
            comp = to_process[0]
            if level_invol[(comp, 0)][0] == comp:
                # This component has only one preimage
                sig = []
                seen_legs = []
                for i in range(len(level_cover._sig_list[comp].sig)):
                    if (comp, i) in seen_legs:
                        continue
                    if level_invol[(comp, i)] == (comp, i):
                        # We have a fixpoint
                        dcover[(comp,i)] = (len(sig_list), len(sig))
                        sig.append(level_cover._sig_list[comp].sig[i] - 1)
                        seen_legs.append((comp, i))
                        res_cond.append([(comp, i)])
                    else:
                        # This isn't a fixpoint
                        dcover[(comp,i)] = (len(sig_list), len(sig))
                        dcover[level_invol[(comp,i)]] = (len(sig_list), len(sig))
                        sig.append(level_cover._sig_list[comp].sig[i] * 2)
                        seen_legs.append((comp, i))
                        seen_legs.append(level_invol[(comp, i)])
                        res_cond.append([(comp, i), level_invol[(comp, i)]])
                sig_list.append(QuadraticSignature(sig, "p"))
                to_process.remove(comp)
            else:
                # This component has two preimages
                sig = [s * 2 for s in level_cover._sig_list[comp].sig]
                dcover.update({(comp, i) : (len(sig_list), i) \
                        for i in range(len(level_cover._sig_list[comp].sig))})
                dcover.update({level_invol[(comp, i)] : (len(sig_list), i) \
                        for i in range(len(level_cover._sig_list[comp].sig))})
                res_cond += [[(comp, i), level_invol[(comp, i)]] \
                        for i in range(len(level_cover._sig_list[comp].sig))]
                sig_list.append(QuadraticSignature(sig, "gs"))
                to_process.remove(comp)
                to_process.remove(level_invol[(comp, 0)][0])

        #TODO
        res_cond = []
        #TODO: are there any additional residue conditions we need to consider?
        return admcycles.diffstrata.GeneralisedQuadraticStratum( \
                sig_list, level_cover._sig_list, dcover, level_cover._res_cond + res_cond)

    @property
    def top(self):
        if self._top is None:
            self._top = self.level(0)
        return self._top

    @property
    def bot(self):
        if self._bot is None:
            self._bot = self.level(1)
        return self._bot

    def delta(self, i):
        """
        Squish all levels except for i.

        Note that delta(1) contracts everything except top-level and that the
        argument is interpreted via internal_level_number (i.e. a relative level number).

        Moreover, dlevels is set to map to 0 and -1(!).

        Args:
            i (int): Level not to be squished.

        Returns:
            EmbeddedQuadraticLevelGraph: Embedded BIC (result of applying
                delta to the underlying LevelGraph)
        """
        newLGcover = self.cover.LG.delta(i, quiet=True)
        newdmpcover = self.cover.dmp.copy()
        # level_number is (positive!) relative level number.
        newdlevelscover = {l: -newLGcover.level_number(l)
                           for l in newLGcover.levels}
        newcover = EmbeddedLevelGraph(self.Q.X, newLGcover, newdmpcover,
                                      newdlevelscover)
        newQLG = self.QLG.delta(i, quiet=True)
        newdmp = self.dmp.copy()
        newlevels = {l: -newQLG.level_number(l) for l in newLGcover.levels}
        newdcover = {l: self.dcover[l] for l in self.dcover
                     if l in flatten(newLGcover.legs)}
        return EmbeddedQuadraticLevelGraph(self.Q, newQLG, newdmp, newlevels,
                                           newcover, newdcover)

    @property
    def involution(self):
        """
        Returns the involution on the cover as a dictionary legs of cover ->
        legs of cover.
        """
        if self._involution is None:
            self._involution = {}
            for legs in self.dcover_inv.values():
                if len(legs) == 1:
                    self._involution[legs[0]] = legs[0]
                else:
                    self._involution[legs[0]] = legs[1]
                    self._involution[legs[1]] = legs[0]
        return self._involution

    def isomorphisms(self,other):
        """
        Generator yielding the "next" isomorphism of self and other.

        Note that while this gives an "isomorphism" from self.LG to other.LG, this
        is not necessarily an isomorphism of the LevelGraphs (the numbered points may
        be permuted if this is "fixed" by the embedding).
        TODO: we don't guarantee that isos are only listed once.
        
        Args:
            other (EmbeddedQuadraticLevelGraph): The (potentially) isomorphic EmbeddedQuadraticLevelGraph.
        
        Yields:
            tuple: The next compatible isomorphism:
                dict: vertices of self.QLG -> vertices of other.QLG
                dict: legs of self.QLG -> legs of other.QLG
        """
        # An isomorphism of an embedded quadratic levelgraph is an isomorphism
        # of the covers that is compatible with the involution.
        # We have to deal with the additional problem that the markings of the
        # abelian differential are only deterined up to
        # "interchange the preimages of a point".

        possible_markings = []
        for l, legs in self.covering.lmap_inv.items():
            if not l in self.dmp:
                continue
            if len(legs) == 1:
                l = self.dmp_cover[legs[0]]
                possible_markings.append([{l : l}])
            else:
                l1 = self.dmp_cover[legs[0]]
                l2 = self.dmp_cover[legs[1]]
                possible_markings.append([{l1:l1, l2:l2}, {l1:l2, l2:l1}])
        for _marking in itertools.product(*possible_markings):
            marking = {}
            for m in _marking:
                marking.update(m)
            assert len(self.covering.lmap) == sum(len(ls) 
                                           for ls in self.covering.cover.legs)
            _dmp = {l : marking[p] for l, p in self.dmp_cover.items()}
            ELG = EmbeddedLevelGraph(self.Q.X, self.covering.cover, _dmp, self.dlevels)
            for (_, cov_dicl) in ELG.isomorphisms(other.ELG_cover):
                dicl = {}
                bad_iso = False
                for l1, l2 in cov_dicl.items():
                    if self.covering.lmap[l1] in dicl:
                        if dicl[self.covering.lmap[l1]] != other.covering.lmap[l2]:
                            bad_iso = True
                            break
                    else:
                        dicl[self.covering.lmap[l1]] = other.covering.lmap[l2]
                if bad_iso:
                    continue

                dicv = {}
                for v in self.QLG.vertex_list():
                    dicv[v] = other.QLG.vertex(dicl[self.QLG.legs[v][0]])
                
                yield (dicv, dicl)

    @classmethod
    def canonical_covers(cls,Q,QLG,dmp,dlevels):
        """
        Computes all possible canonical covers

        Yields:
            EmbeddedLevelGraph: All possible covers
        """
        from admcycles.diffstrata.levelgraph import LevelGraph
        from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover

        dmp_inv = {value: key for key, value in dmp.items()}

        possible_covers_components = []
        for i in range(Q._h0):
            # extract the subgraph corresponding to the connected component i
            vertex_in_component = QLG.vertex(dmp_inv[(i,0)])
            sage_vertex_in_component = QLG.UG_vertex(vertex_in_component)
            sage_subgraph = QLG.underlying_graph.subgraph(QLG.underlying_graph.connected_component_containing_vertex(sage_vertex_in_component, sort=False))
            subgraph = QLG.levelGraph_from_subgraph(sage_subgraph)
            
            # calculate all possible covers of each component
            if Q._sig_list[i].difftype == "p":
                possible_covers_components.append(subgraph.canonical_covers_primitive())
            elif Q._sig_list[i].difftype == "gs":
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
            lmap = {} # Dictionary legs of cover -> legs of self QLG
            vmap = {}
            ltau = {}
            vtau = {}
            max_leg = 0 # the currently maximal leg number
            max_vert_cover = 0
            max_vert_base = 0
            for c in data:
                newgenera += c.cover.genera
                newlegs += [[l + max_leg for l in legs] for legs in c.cover.legs]
                newedges += [(e1+max_leg, e2+max_leg) for (e1, e2) in c.cover.edges]
                newpoleorders.update({l + max_leg: c.cover.poleorders[l] for legs in c.cover.legs for l in legs})
                newlevels += c.cover.levels
                lmap.update({l+max_leg: ll for (l, ll) in c.lmap.items()})
                vmap.update({v+max_vert_cover: vv+max_vert_base for (v, vv) in c.vmap.items()})
                ltau.update({l+max_leg: ll+max_leg for (l, ll) in c._ltau.items()})
                vtau.update({v+max_vert_cover: vv+max_vert_cover for (v, vv) in c._vtau.items()})
                max_leg += max(l for legs in c.cover.legs for l in legs)
                max_vert_base += len(c.base.genera)
                max_vert_cover += len(c.cover.genera)
            LG = LevelGraph(newgenera, newlegs, newedges, newpoleorders, newlevels)
            covering = KLevelGraphCover(LG,QLG,lmap,vmap,ltau,vtau)

            # Construct an embedding for the LevelGraph LG.
            # Note that the embedding is only well-defined up to "interchaning
            # preimages of points", thus we mark the two preimages of a point
            # arbitrarily.
            lmap_inv = defaultdict(list)
            for (l, ll) in lmap.items():
                lmap_inv[ll].append(l)

            dmp_LG = {}
            for l, dmpscov in Q.dcover_inv.items():
                assert len(dmpscov) == len(lmap_inv[dmp_inv[l]])
                for i in range(len(dmpscov)):
                    dmp_LG[lmap_inv[dmp_inv[l]][i]] = dmpscov[i]
            yield cls(Q,covering,dmp,dmp_LG,dlevels)
