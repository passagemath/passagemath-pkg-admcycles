from __future__ import absolute_import
from __future__ import print_function

import itertools
import sys
from sympy.utilities.iterables import partitions

# pylint does not know sage
from sage.structure.sage_object import SageObject  # pylint: disable=import-error
from sage.matrix.constructor import matrix  # pylint: disable=import-error
from sage.misc.flatten import flatten  # pylint: disable=import-error
from sage.misc.cachefunc import cached_method  # pylint: disable=import-error
from sage.rings.rational_field import QQ  # pylint: disable=import-error
from sage.functions.other import factorial  # pylint: disable=import-error
from sage.combinat.integer_vector_weighted import WeightedIntegerVectors  # pylint: disable=import-error
from sage.functions.other import binomial  # pylint: disable=import-error

from copy import deepcopy

import admcycles.admcycles
import admcycles.stratarecursion

import admcycles.diffstrata.levelgraph
import admcycles.diffstrata.bic
import admcycles.diffstrata.sig
import admcycles.diffstrata.stratatautring
import admcycles.diffstrata.embeddedlevelgraph
import admcycles.diffstrata.additivegenerator
import admcycles.diffstrata.elgtautclass

from admcycles.diffstrata.auxiliary import (hash_AG, unite_embedded_graphs,
                                      adm_key, get_squished_level)

from .cache import ADM_EVALS, TOP_XIS

class GeneralisedStratumCommon(SageObject):
    """
    A base class containing some common methods of GeneralisedStratum and 
    GeneralisedQuadraticStratum.
    """

    def __init__(self, k):
        self.k = k
        self._bics = None
        self._DG = None
        self._lookup_list = None
        self._ZERO = None
        self._all_graphs = None
        self._lookup = {}

    def is_disconnected(self):
        return self._h0 > 1

    @property
    def bics(self):
        """
        Initialise BIC list on first call.

        Note that _bics is a list of tuples of EmbeddedLevelGraphs
        (each tuple consists of one EmbeddedLevelGraph for every
        connected component).
        """
        if self.is_empty():
            return []
        if self._bics is None:
            return self.gen_bic()
        return self._bics

    @property
    def lookup_list(self):
        """
        The list of all (ordered) profiles.

        Note that starting with SAGE 9.0 profile numbering is no longer deterministic.

        Note that this generates all graphs and can take a long time for large strata!

        Returns:
            list: Nested list of tuples.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=Stratum((2,))
            sage: assert len(X.lookup_list) == 3
            sage: X.lookup_list[0]
            [()]
            sage: X.lookup_list[1]
            [(0,), (1,)]
            sage: assert len(X.lookup_list[2]) == 1
        """
        if self.is_empty():
            return []
        if self._lookup_list is None:
            # First, we build the "lookup-list", i.e. the list of all profiles:
            # the non-empty profiles can be found recursively:
            # given a profile, we create new profiles by adding top and bottom
            # degenerations of the corresponding bic to the begining and end.
            self._lookup_list = [[tuple()]]  # only one with 0 levels
            n = len(self.bics)
            self._lookup_list += [[(i,) for i in range(n)]]  # bics
            new_profiles = n
            while new_profiles:
                # we temporarily work with a set to avoid duplicates
                self._lookup_list.append(set())
                for profile in self._lookup_list[-2]:
                    first = profile[0]
                    for i in self.DG.top_to_bic(first).values():
                        self._lookup_list[-1].add((i,)+profile)
                    if len(profile) > 1:
                        last = profile[-1]
                        for i in self.DG.bot_to_bic(last).values():
                            self._lookup_list[-1].add(profile+(i,))
                self._lookup_list[-1] = list(self._lookup_list[-1])
                new_profiles = len(self._lookup_list[-1])
            self._lookup_list.pop()
        return self._lookup_list

    @property
    def DG(self):
        assert not self.is_empty()
        if self._DG is None:
            self._DG = admcycles.diffstrata.stratatautring.GenDegenerationGraph(
                self)
        return self._DG

    @property
    def ZERO(self):
        if self._ZERO is None:
            self._ZERO = admcycles.diffstrata.elgtautclass.ELGTautClass(self, [
            ])
        return self._ZERO

    @property
    def all_graphs(self):
        """
        Nested list of all EmbeddedLevelGraphs in self.

        This list is built on first call.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((1,1))])
            sage: assert comp_list(X.all_graphs[0], [EmbeddedLevelGraph(X, LG=LevelGraph([2],[[1, 2]],[],{1: 1, 2: 1},[0],True),dmp={1: (0, 0), 2: (0, 1)},dlevels={0: 0})])
            sage: assert comp_list(X.all_graphs[1], \
            [EmbeddedLevelGraph(X, LG=LevelGraph([1, 0],[[1, 2], [3, 4, 5, 6]],[(1, 5), (2, 6)],{1: 0, 2: 0, 3: 1, 4: 1, 5: -2, 6: -2},[0, -1],True),dmp={3: (0, 0), 4: (0, 1)},dlevels={0: 0, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([1, 1, 0],[[1], [2], [3, 4, 5, 6]],[(2, 5), (1, 6)],{1: 0, 2: 0, 3: 1, 4: 1, 5: -2, 6: -2},[0, 0, -1],True),dmp={3: (0, 0), 4: (0, 1)},dlevels={0: 0, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([1, 1],[[1], [2, 3, 4]],[(1, 4)],{1: 0, 2: 1, 3: 1, 4: -2},[0, -1],True),dmp={2: (0, 0), 3: (0, 1)},dlevels={0: 0, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([2, 0],[[1], [2, 3, 4]],[(1, 4)],{1: 2, 2: 1, 3: 1, 4: -4},[0, -1],True),dmp={2: (0, 0), 3: (0, 1)},dlevels={0: 0, -1: -1})])
            sage: assert comp_list(X.all_graphs[2],\
            [EmbeddedLevelGraph(X, LG=LevelGraph([1, 0, 0],[[1], [2, 3, 4], [5, 6, 7, 8]],[(1, 4), (3, 8), (2, 7)],{1: 0, 2: 0, 3: 0, 4: -2, 5: 1, 6: 1, 7: -2, 8: -2},[0, -1, -2],True),dmp={5: (0, 0), 6: (0, 1)},dlevels={0: 0, -2: -2, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([1, 0, 0],[[1, 2], [3, 4, 5], [6, 7, 8]],[(1, 4), (2, 5), (3, 8)],{1: 0, 2: 0, 3: 2, 4: -2, 5: -2, 6: 1, 7: 1, 8: -4},[0, -1, -2],True),dmp={6: (0, 0), 7: (0, 1)},dlevels={0: 0, -2: -2, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([1, 1, 0],[[1], [2, 3], [4, 5, 6]],[(1, 3), (2, 6)],{1: 0, 2: 2, 3: -2, 4: 1, 5: 1, 6: -4},[0, -1, -2],True),dmp={4: (0, 0), 5: (0, 1)},dlevels={0: 0, -2: -2, -1: -1}),\
            EmbeddedLevelGraph(X, LG=LevelGraph([1, 1, 0],[[1], [2], [3, 4, 5, 6]],[(2, 5), (1, 6)],{1: 0, 2: 0, 3: 1, 4: 1, 5: -2, 6: -2},[0, -1, -2],True),dmp={3: (0, 0), 4: (0, 1)},dlevels={0: 0, -2: -2, -1: -1})])
            sage: assert comp_list(X.all_graphs[2], [EmbeddedLevelGraph(X, LG=LevelGraph([1, 0, 0, 0],[[1], [2, 3, 4], [5, 6, 7], [8, 9, 10]],[(1, 4), (3, 7), (2, 6), (5, 10)],{1: 0, 2: 0, 3: 0, 4: -2, 5: 2, 6: -2, 7: -2, 8: 1, 9: 1, 10: -4},[0, -1, -2, -3],True),dmp={8: (0, 0), 9: (0, 1)},dlevels={0: 0, -2: -2, -1: -1, -3: -3})])
        """
        if self.is_empty():
            return []
        if self._all_graphs is None:
            # We build the graph list from the lookup list:
            # Note that lookup returns a list of graphs.
            self._all_graphs = []
            for l in self.lookup_list:
                self._all_graphs.append(
                    list(itertools.chain.from_iterable(self.lookup(g)
                                                       for g in l))
                )
            # Ensure that degenerations of top and bottom match up:
            assert all(k in self.DG.bot_to_bic(j).values()
                       for k in range(self.DG.n)
                       for j in self.DG.top_to_bic(k).values())
        return self._all_graphs

    @property
    def N(self):
        """
        Unprojectivised dimension of self.

        Returns:
            int: dim() + 1
        """
        return self.dim() + 1

    #### Ideally, we could always work with enhanced profiles, never with graphs.
    #### Then edge maps could work like this:
    ## Def: A leg is a tuple consisting of:
    ## * an enhanced profile (of a levelgraph)
    ## * the levelstratum inside the profile (e.g. for the profile (1,2,3) this would
    ##   be either 1^top, 3^bot, (12) or (23)). These were computed for the stratum anyway.
    ## * an orbit of a marked point of this gen levelstratum, which corresponds to an edge
    ##   of the corresponding graph
    ##   i.e. an ordered tuple of marked points equivalent by automorphisms of the corresponding
    ##   BIC or 3-level graph (which should be also an automorphism of the full graph??!!)
    ##
    ## Then:
    ## INPUT: (leg, enhanced profile)
    ## The enhanced profile should be that of a degeneration of the graph of leg (!)
    ##
    ## OUTPUT: leg (on the second profile)
    ##
    ## Case 1:
    ##   The levelstratum of the leg is unchanged by the degeneration.
    ##   i.e.: (1,2) and (1,2,3) for an edge on (1,2).
    ##   In this case the output is trivially the same edge embedded into (1,2,3)
    ##   (because (1,2) is still a level of (1,2,3)).
    ##
    ## Case 2:
    ##   The levelstratum is degenerated,
    ##   i.e.: (1,2) and (1,3,2) for an leg e on (1,2).
    ##   In this case we know that e (by checking the sign of the order) is either
    ##   a leg on 1^bot or 2^top and the degeneration is given by top_to_bic_inv (or
    ##   bot_to_bic_inv) of 3, where we can then track the marked point associated to e.
    ####

    # TODO: This should work "smarter", see above.
    @cached_method
    def explicit_leg_maps(self, enh_profile, enh_deg_profile, only_one=False):
        """
        Provide explicit leg maps (as list of dictionaries: legs of LG to legs of LG), from
        the graph associated to enh_profile to the one associated to enh_deg_profile.

        If enh_deg_profile is not a degeneration (on the level of profiles), None is
        returned.

        Args:
            enh_profile (enhanced profile): tuple (profile, index).
            enh_deg_profile (enhanced profile): tuple (profile, index).
            only_one (bool, optional): Give only one (the 'first') map (or None if none exist).
                Defaults to False.

        Raises:
            RuntimeError: If enh_profile is empty.
            UserWarning: If there are no degenerations in the appropriate profile.

        Returns:
            list of dicts: List of the leg isomorphisms, None if not a degeneration,
                only one dict if only_one=True.

        EXAMPLES ::

        """
        profile = enh_profile[0]
        deg_profile = enh_deg_profile[0]
        # check if deg_profile is actually a (profile) degeneration:
        if not set(profile).issubset(set(deg_profile)):
            return None
        g = self.lookup_graph(*enh_profile)
        degen = self.lookup_graph(*enh_deg_profile)
        if not degen:
            raise RuntimeError("%r is not a graph in %r!" %
                               (enh_deg_profile, self))
        # To obtain g, we have to squish degen at the places in the profile
        # of degen that are not in the profile of g.
        # We work from right to left to avoid confusion with the level
        # numbering.
        degen_squish = degen
        for level, bic_index in list(enumerate(deg_profile))[::-1]:
            if bic_index in profile:
                continue
            degen_squish = degen_squish.squish_vertical(level)
        isoms = (l_iso for v_iso, l_iso in g.isomorphisms(degen_squish))
        try:
            first_isom = next(isoms)
        except StopIteration:
            # No isomorphisms found
            raise UserWarning("Squish of %r not isomorphic to %r!" %
                              (enh_deg_profile, enh_profile))
        if only_one:
            return first_isom
        else:
            return [first_isom] + list(isoms)

    #####
    ### Common degenerations:
    ## This should eat two graphs, given by their "enhanced profile" i.e. things we can
    ## feed to graph_lookup (a list of BICs and an index) and also return a list of
    ## enhanced profiles.

    ### Naive approach:
    ## do a (set-wise) degeneration of the profile and just go through the list
    ## checking which ones are actually degenerations:
    ## INPUT: Profile + index
    ## OUTPUT: List of profiles + indices

    ## TODO: There should be a smart way! For that one has to understand
    ## how to correctly encode the irreducible components of the profiles.

    @cached_method
    def common_degenerations(self, s_enh_profile, o_enh_profile):
        """
        Find common degenerations of two graphs.

        Args:
            s_enh_profile (tuple): Enhanced profile, i.e. a tuple (p,k) consisting of
                * a sorted (!) profile p
                * an index in self.lookup(p)
                thus giving the information of an EmbeddedLevelGraph in self.
            o_enh_profile (tuple): Enhanced profile.

        Returns:
            list: list of enhanced profiles, i.e. entries of type [tuple profile, index]
                    (that undegenerate to the two given graphs).

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])

            To retrieve the actual EmbeddedLevelGraphs, we must use lookup_graph.
            (Because of BIC renumbering between different SAGE versions we can't provide any concrete examples :/)

            Note that the number of components can also go down.

            Providing common graphs works:

            sage: X.common_degenerations(((2,),0),((2,),0))
            [((2,), 0)]

            Empty intersection gives empty list.

        """
        s_profile = s_enh_profile[0]
        o_profile = o_enh_profile[0]
        try:
            # merge_profiles returns None if there aren't any...
            deg_profile = tuple(self.merge_profiles(s_profile, o_profile))
        except TypeError:
            return []
        return_list = []
        # careful with reducible profiles:
        for i in range(len(self.lookup(deg_profile))):
            if self.is_degeneration(
                    (deg_profile, i), s_enh_profile) and self.is_degeneration(
                    (deg_profile, i), o_enh_profile):
                return_list.append((deg_profile, i))
        return return_list

    ### Finding codimension one degenerations:
    # This is not very fancy yet.
    # At the moment, we take a profile and check at which places we can compatibly
    # insert a BIC (similarly to creating the lookup_list).
    # We then check "by hand", if this is ok with the enhanced structure, i.e.
    # on connected components.
    # Note that this check is bypassed if the input profile is irreducible.
    @cached_method
    def codim_one_degenerations(self, enh_profile):
        """
        Degenerations of enh_profile with one more level.

        Args:
            enh_profile (enhanced profile): tuple (profile, index)

        Raises:
            RuntimeError: Error if we find a degeneration that doesn't squish
                back to the graph we started with.

        Returns:
            list: list of enhanced profiles.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])
            sage: assert all(len(p) == 2 for p, _ in X.codim_one_degenerations(((2,),0)))

            Empty profile gives all bics:

            sage: assert X.codim_one_degenerations(((),0)) == [((0,), 0), ((1,), 0), ((2,), 0), ((3,), 0), ((4,), 0), ((5,), 0), ((6,), 0), ((7,), 0)]
        """
        profile = list(enh_profile[0])
        # empty profile gives all bics:
        if not profile:
            return [((b,), 0) for b in range(len(self.bics))]
        deg_list = []
        # build all length 1 profile extensions:
        # The first and last entry don't have any compatibility conditions:
        # add all top degenerations of the first guy
        for bic in self.DG.top_to_bic(profile[0]).values():
            deg_list.append(tuple([bic] + profile[:]))
        # and all bottom degenerations of the last guy
        for bic in self.DG.bot_to_bic(profile[-1]).values():
            deg_list.append(tuple(profile[:] + [bic]))
        # For the "middle" entries of the profile, we have to check
        # compatibility
        for i in range(len(profile)-1):
            for bic in self.DG.bot_to_bic(profile[i]).values():  # candidates
                if bic in self.DG.top_to_bic(profile[i+1]).values():
                    deg_list.append(
                        tuple(profile[:i+1] + [bic] + profile[i+1:]))
        deg_list = list(set(deg_list))  # remove duplicates
        # We now build the list of enhanced profiles:
        enh_list = []
        for p in deg_list:
            for i in range(len(self.lookup(p))):
                if self.is_degeneration((p, i), enh_profile):
                    enh_list.append((p, i))
        return enh_list

    @cached_method
    def codim_one_common_undegenerations(
            self, s_enh_profile, o_enh_profile, amb_enh_profile=None):
        """
        Profiles that are 1-level degenerations of amb_enh_profile and include
        s_enh_profile and o_enh_profile.

        Args:
            s_enh_profile (tuple): enhanced profile
            o_enh_profile (tuple): enhanced profile
            amb_enh_profile (tuple): enhanced profile

        Returns:
            list: list of enhanced profiles

        EXAMPLES ::

        """
        if amb_enh_profile is None:
            amb_enh_profile = ((), 0)
        profile_list = []
        for ep in self.codim_one_degenerations(amb_enh_profile):
            if self.is_degeneration(
                    s_enh_profile,
                    ep) and self.is_degeneration(
                    o_enh_profile,
                    ep):
                profile_list.append(ep)
        return profile_list

    @cached_method
    def minimal_common_undegeneration(self, s_enh_profile, o_enh_profile):
        """
        The minimal dimension graph that is undegeneration of both s_enh_profile
        and o_enh_profile.

        Args:
            s_enh_profile (tuple): enhanced profile
            o_enh_profile (tuple): enhanced profile

        Raises:
            RuntimeError: If there are no common undgenerations in the intersection profile.

        Returns:
            tuple: enhanced profile

        EXAMPLES ::

        """
        s_profile = s_enh_profile[0]
        o_profile = o_enh_profile[0]
        # build "sorted" intersection
        intersection = []
        for b in s_profile:
            if b in o_profile:
                intersection.append(b)
        # make hashable
        intersection = tuple(intersection)
        # if the intersection profile is irreducible, we are done:
        if len(self.lookup(intersection)) == 1:
            return (intersection, 0)
        else:
            for i in range(len(self.lookup(intersection))):
                if (self.is_degeneration(s_enh_profile, (intersection, i))
                        and self.is_degeneration(o_enh_profile, (intersection, i))):
                    return (intersection, i)
            else:
                raise RuntimeError(
                    "No common undegeneration in profile %r" % intersection)

    @cached_method
    def is_degeneration(self, s_enh_profile, o_enh_profile):
        """
        Check if s_enh_profile is a degeneration of o_enh_profile.

        Args:
            s_enh_profile (tuple): enhanced profile
            o_enh_profile (tuple): enhanced profile

        Returns:
            bool: True if the graph associated to s_enh_profile is a degeneration
                of the graph associated to o_enh_profile, False otherwise.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])
            sage: assert X.is_degeneration(((7,),0),((7,),0))

            The empty tuple corresponds to the stratum:

            sage: assert X.is_degeneration(((2,),0),((),0))
        """
        s_profile = s_enh_profile[0]
        o_profile = o_enh_profile[0]
        # first check: subset:
        if not set(o_profile) <= set(s_profile):
            return False
        # in the irreducible case, we are done:
        if len(self.lookup(s_profile)) == len(self.lookup(o_profile)) == 1:
            assert self.explicit_leg_maps(o_enh_profile, s_enh_profile),\
                "%r and %r contain only one graph, but these are not degenerations!"\
                % (o_enh_profile, s_enh_profile)
            return True
        else:
            # otherwise: check if an undegeneration map exists:
            try:
                if self.explicit_leg_maps(
                        o_enh_profile, s_enh_profile, only_one=True) is None:
                    return False
                else:
                    return True
            except UserWarning:
                # This is raised if there is no undegeneration inside the
                # expected profile...
                return False

    @cached_method
    def squish(self, enh_profile, l):
        """
        Squish level l of the graph associated to enh_profile. Returns the enhanced profile
        associated to the squished graph.

        Args:
            enh_profile (tuple): enhanced profile
            l (int): level of graph associated to enhanced profile

        Raises:
            RuntimeError: Raised if a BIC is squished at a level other than 0.
            RuntimeError: Raised if the squished graph is not found in the squished profile.

        Returns:
            tuple: enhanced profile.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=Stratum((2,))
            sage: assert all(X.squish(ep,0) == ((),0) for ep in X.enhanced_profiles_of_length(1))
            sage: assert all(X.squish((p,i),1-l) == ((p[l],),0) for p, i in X.enhanced_profiles_of_length(2) for l in range(2))
        """
        p, i = enh_profile
        if len(p) == 1:
            if l != 0:
                raise RuntimeError(
                    "BIC can only be squished at level 0!" % (enh_profile, l))
            return ((), 0)
        new_p = list(p)
        new_p.pop(l)
        new_p = tuple(new_p)
        enhancements = []
        for j in range(len(self.lookup(new_p))):
            if self.is_degeneration(enh_profile, (new_p, j)):
                enhancements.append(j)
        if len(enhancements) != 1:
            raise RuntimeError(
                "Cannot squish %r at level %r! No unique graph found in %r!" %
                (enh_profile, l, new_p))
        return (new_p, enhancements[0])

    ### Partial order
    ## The lookup graph gives a partial order on the BICs (the 3-level graph (i,j)
    ## implies i > j).
    @cached_method
    def lies_over(self, i, j):
        """
        Determine if (i,j) is a 3-level graph.

        Args:
            i (int): Index of BIC.
            j (int): Index of BIC.

        Returns:
            bool: True if (i,j) is a 3-level graph, False otherwise.

        EXAMPLES ::

        """
        if j in self.DG.bot_to_bic(i).values():
            assert i in self.DG.top_to_bic(j).values(),\
                "%r is a bottom degeneration of %r, but %r is not a top degeneration of %r!"\
                % (j, i, i, j) + str(self.bics[j]) + str(self.bics[i])
            return True
        else:
            assert i not in self.DG.top_to_bic(j).values(),\
                "%r is not a bottom degeneration of %r, but %r is a top degeneration of %r!"\
                % (j, i, i, j) + str(self.bics[j]) + str(self.bics[i])
            return False

    ### Merging profiles (with respect to lies_over)
    @cached_method
    def merge_profiles(self, p, q):
        """
        Merge profiles with respect to the ordering "lies_over".

        Args:
            p (iterable): sorted profile
            q (iterable): sorted profile

        Returns:
            tuple: sorted profile or None if no such sorted profile exists.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])
            sage: X.merge_profiles((5,),(5,))
            (5,)
        """
        # input profiles should be sorted:
        assert all(self.lies_over(p[i], p[i+1]) for i in range(len(p)-1)),\
            "Profile %r not sorted!" % (p,)
        assert all(self.lies_over(q[i], q[i+1]) for i in range(len(q)-1)),\
            "Profile %r not sorted!" % (q,)
        new_profile = []
        next_p = 0
        next_q = 0
        while next_p < len(p) and next_q < len(q):
            if p[next_p] == q[next_q]:
                new_profile.append(p[next_p])
                next_p += 1
                next_q += 1
            else:
                if self.lies_over(p[next_p], q[next_q]):
                    new_profile.append(p[next_p])
                    next_p += 1
                else:
                    if self.lies_over(q[next_q], p[next_p]):
                        new_profile.append(q[next_q])
                    else:
                        return None
                    next_q += 1
        # pick up rest (one of these is empty!):
        new_profile += p[next_p:]
        new_profile += q[next_q:]
        return tuple(new_profile)

    ### Better graph lookup:
    ## Here we should really work with "enhanced dominos", because
    ## otherwise it's not clear how the list indices of degenerations are related
    ## to each other.
    ## Therefore, arguments are:
    ##   * a sorted(!) list of BICs, i.e. an element of the lookup_list
    ##   * a (consistent) choice of components of the involved 3-level graph (i.e.
    ##      enhanced dominos)
    ## This can consistently produce a graph.
    ##
    ## For now, we use the workaround to forcably only work with sorted profiles
    ## where the indexing is at least consistent.
    ###

    def lookup_graph(self, bic_list, index=0):
        """
        Return the graph associated to an enhanced profile.

        Note that starting in SAGE 9.0 profile numbering will change between sessions!

        Args:
            bic_list (iterable): (sorted!) tuple/list of indices of bics.
            index (int, optional): Index in lookup list. Defaults to 0.

        Returns:
            EmbeddedLevelGraph: graph associated to the enhanced (sorted) profile
                (None if empty).

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=Stratum((2,))
            sage: X.lookup_graph(())
            EmbeddedLevelGraph(LG=LevelGraph([2],[[1]],[],{1: 2},[0],True),dmp={1: (0, 0)},dlevels={0: 0})

            Note that an enhanced profile needs to be unpacked with *:

            sage: X.lookup_graph(*X.enhanced_profiles_of_length(2)[0])  # 'unsafe' (edge ordering may change)  # doctest:+SKIP
            EmbeddedLevelGraph(LG=LevelGraph([1, 0, 0],[[1], [2, 3, 4], [5, 6, 7]],[(1, 4), (2, 6), (3, 7)],{1: 0, 2: 0, 3: 0, 4: -2, 5: 2, 6: -2, 7: -2},[0, -1, -2],True),dmp={5: (0, 0)},dlevels={0: 0, -1: -1, -2: -2})

        """
        # this is a bit stupid, but whatever...
        if all(self.lies_over(bic_list[i], bic_list[i+1])
               for i in range(len(bic_list)-1)):
            return self.lookup(bic_list)[index]
        else:
            return None

    def lookup(self, bic_list, quiet=True):
        """
        Take a profile (i.e. a list of indices of BIC) and return the corresponding
        EmbeddedLevelGraphs (i.e. the product of these BICs).

        Note that this will be a one element list "most of the time", but
        it can happen that this is not irreducible:

        This implementation is not dependent on the order (!) (we look in top and
        bottom degenerations and clutch...)

        However, for caching purposes, it makes sense to use only the sorted profiles...

        NOTE THAT IN PYTHON3 PROFILES ARE NO LONGER DETERMINISTIC!!!!!

        (they typically change with every python session...)

        Args:
            bic_list (iterable): list of indices of bics

        Returns:
            list: The list of EmbeddedLevelGraphs corresponding to the profile.

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])

            This is independent of the order.

            sage: p, _ = X.enhanced_profiles_of_length(2)[0]
            sage: assert any(X.lookup(p)[0].is_isomorphic(G) for G in X.lookup((p[1],p[0])))

            Note that the profile can be empty or reducible.

        """
        if not quiet:
            print("Looking up enhanced profiles in %r..." % (bic_list,))
            sys.stdout.flush()  # MPI computer has congestion issues...
        lookup_key = tuple(bic_list)
        if not bic_list:  # empty
            if not quiet:
                print("Empty profile, returning smooth_LG. Done.")
                sys.stdout.flush()
            return [self.smooth_LG]
        if len(bic_list) == 1:
            if not quiet:
                print("BIC, profile irreducible by definition. Done.")
                sys.stdout.flush()
            return [self.bics[bic_list[0]]]
        try:
            cached_list = self._lookup[lookup_key]
            if not quiet:
                print("Using cached lookup. Done.")
                sys.stdout.flush()
            return cached_list
        except KeyError:
            bic_list = list(bic_list)  # in case we are passed a tuple...
            # otherwise, making a copy if we're about to manipulate is also not
            # such a bad idea...
            i = bic_list.pop()  # index in self.bics
            B = self.bics[i]  # this might build bics (!)
            # We split the remainder of bic_list into those coming from
            # degenerations of the top component and those from bottom.
            # Note that these lists will contain their indices in B.top
            # and B.bot, respectively.
            # Moreover, they have to be nested in case there are multiple
            # components.
            top_lists = [[]]
            bot_lists = [[]]
            for j in bic_list:
                if not quiet:
                    print("Looking at BIC %r:" % j, end=' ')
                    sys.stdout.flush()
                # a bic is either in the image of top_to_bic
                # or bot_to_bic.
                # If it isn't in any image, the intersection is empty
                # and we return None.
                # Note that again this might build the maps.
                try:
                    top_bics = self.DG.top_to_bic_inv(i)[j]
                    if not quiet:
                        print(
                            "Adding %r BICs from top component to top_lists..." %
                            len(top_bics))
                        sys.stdout.flush()
                    # if there are several components, we "branch out":
                    new_top_lists = []
                    for b in top_bics:
                        for top_list in top_lists:
                            new_top_lists.append(top_list + [b])
                    top_lists = new_top_lists
                except KeyError:
                    try:
                        bot_bics = self.DG.bot_to_bic_inv(i)[j]
                        if not quiet:
                            print(
                                "Adding %r BICs from bottom component to bot_lists..." %
                                len(bot_bics))
                            sys.stdout.flush()
                        # if there are several components, we "branch out":
                        new_bot_lists = []
                        for b in bot_bics:
                            for bot_list in bot_lists:
                                new_bot_lists.append(bot_list + [b])
                        bot_lists = new_bot_lists
                    except KeyError:
                        # Intersection empty.
                        return []
            if not quiet:
                print("Done building top_lists and bot_lists.")
                print(
                    "This gives us %r profiles in %s and %r profiles in %s that we will now clutch pairwise and recursively." %
                    (len(top_lists), B.top, len(bot_lists), B.bot))
                sys.stdout.flush()
            if self.k == 1:
                clutch_method = admcycles.diffstrata.stratatautring.clutch_abelian
                clutch_dict = B.clutch_dict
                emb_top = B.emb_top
                emb_bot = B.emb_bot
            elif self.k == 2:
                clutch_method = admcycles.diffstrata.stratatautring.clutch_quadratic
                clutch_dict = B.ELG_cover.clutch_dict
                emb_top = B.ELG_cover.emb_top
                emb_bot = B.ELG_cover.emb_bot
            else:
                raise NotImplementedError("Clutching not implemented for k > 2")
            graph_list = [clutch_method(
                self,
                top,
                bot,
                clutch_dict,
                emb_top,
                emb_bot
            )
                for top_list, bot_list in itertools.product(top_lists, bot_lists)
                for top in B.top.lookup(top_list, quiet=quiet)
                for bot in B.bot.lookup(bot_list, quiet=quiet)
            ]
            # we might have picked up isomorphic guys (e.g. v-graph)
            if not quiet:
                print(
                    "For profile %r in %s, we have thus obtained %r graphs." %
                    (bic_list, self, len(graph_list)))
                print("Sorting these by isomorphism class...", end=' ')
                sys.stdout.flush()
            rep_list = admcycles.diffstrata.bic.isom_rep(graph_list)
            self._lookup[lookup_key] = rep_list
            if not quiet:
                print("Done. Found %r isomorphism classes." % len(rep_list))
                sys.stdout.flush()  # MPI computer has congestion issues...
            return rep_list

    @cached_method
    def enhanced_profiles_of_length(self, l, quiet=True):
        """
        A little helper for generating all enhanced profiles in self of a given length.

        Note that this generates the *entire* lookup_list first!
        For large strata this can take a long time!

        Args:
            l (int): length (codim) of profiles to be generated.

        Returns:
            tuple: tuple of enhanced profiles

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=Stratum((4,))
            sage: len(X.lookup_list[2])
            17
            sage: len(X.enhanced_profiles_of_length(2))
            19

        """
        if not quiet:
            print('Generating enhanced profiles of length %r...' % l)
            sys.stdout.flush()
        if l >= len(self.lookup_list):
            return tuple()
        ep_list = []
        for c, p in enumerate(self.lookup_list[l]):
            if not quiet:
                print('Building all graphs in %r (%r/%r)...' %
                      (p, c+1, len(self.lookup_list[l])))
                sys.stdout.flush()
            # quiet=False gives A LOT of output here...
            for i in range(len(self.lookup(p, quiet=True))):
                ep_list.append((p, i))
        return tuple(ep_list)
