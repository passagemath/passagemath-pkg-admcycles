from __future__ import print_function

import itertools

from sage.structure.sage_object import SageObject # pylint: disable=import-error

from admcycles.diffstrata.generalisedstratum import GeneralisedStratum
from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph
from admcycles.diffstrata.embeddedquadraticlevelgraph import EmbeddedQuadraticLevelGraph
from admcycles.diffstrata.sig import Signature, QuadraticSignature
from admcycles.diffstrata.bic import isom_rep, comp_list
from admcycles.diffstrata.aux import unite_embedded_quadratic_graphs
import admcycles.diffstrata.stratatautring
import admcycles

class GeneralisedQuadraticStratum(SageObject):
    """
    A union of (meromorphic) quadratic strata with residue conditions.

    A GeneralisedQuadraticStratum is uniquely identified by the following information:

    * sig_list : list of QuadraticSignatures [sig_1,...,sig_n], where
        sig_i is the QuadraticSignature of the component i,

    * sig_list_cover : The signature of the abelian cover

    * dcover : A dictionary sig_list_cover -> sig_list

    * res_cond : list of residue conditions on the canonical cover,
        i.e. [R_1,...,R_n] where each R_l is a list of tuples (i,j),
        corresponding to the j-th component of sig_i, that share a
        residue condition (i.e. the residues at these poles add up to 0).

    Note that the residue theorem for each component of the cover
    will be added automatically.
    """

    def __init__(self, sig_list, sig_list_cover, dcover, res_cond=[]):
        assert all(sig.k == 2 for sig in sig_list)
        self._sig_list = sig_list
        self._h0 = len(sig_list)
        self._sig_list_cover = sig_list_cover
        self._bics = None
        self._bics_from_abelian = None
        self._involution = None
        self._dcover = dcover
        self._dcover_inv = None
        self._smooth_QLG = None
        self._DG = None
        self._lookup_list = None
        #self._res_cond = res_cond + self.res_cond_cover() # TODO do we really
                                                          # want to add
                                                          # res_cond_cover???
        self._res_cond = res_cond
        self.X = GeneralisedStratum(self._sig_list_cover, self._res_cond)

    def res_cond_cover(self):
        """
        Returns the residue conditions coming from the covering, i.e. the
        residues of the preimages of a point of the quadratic differential must
        add up to zero.

        TODO unused, maybe remove
        """
        return [t for t in self.dcover_inv.values() if self._sig_list_cover[t[0][0]].sig[t[0][1]] < 0]

    @classmethod
    def fromQuadraticSigList(cls, sig_list):
        """
        Initialize a GeneralizedQuadraticStratum from a list of
        QuadraticSignatures.
        """
        sig_list_cover = []
        res_cond = []
        dcover = {}
        comp_q = 0 # number of next connected quadratic component
        comp_a = 0 # number of next connected abelian component
        for sig in sig_list:
            i = 0  # count points in new (abelian) sig to describe involution
            j = 0  # count points in quadratic sig
            abelian_sig = []
            if sig.difftype == "p":
                for a in sig.sig:
                    if a % 2 == 0:
                        abelian_sig.extend([a/2, a/2])
                        res_cond.append([(comp_a, i), (comp_a, i+1)]) # The residues at the two preimages need to add up to zero
                        dcover[(comp_a, i)] = (comp_q, j)
                        dcover[(comp_a, i+1)] = (comp_a, j)
                        i += 2
                    else:
                        abelian_sig.append(a+1)
                        res_cond.append([(comp_a, i)]) # The residue at fixed points is forced to be zero (TODO: check)
                        dcover[(comp_a, i)] = (comp_q, j)
                        i += 1
                    j += 1
                comp_q += 1
                comp_a += 1
                sig_list_cover.append(Signature(abelian_sig))
            elif sig.difftype == "gs":
                if any(a % 2 != 0 for a in sig.sig):
                    raise ValueError("Strata with points of odd order can not be global squares")
                for a in sig.sig:
                    abelian_sig.extend([a/2])
                    res_cond.append([(comp_a, i), (comp_a+1, i)]) # The residues at the two preimages need to add up to zero
                    dcover[(comp_a, i)] = (comp_q, j)
                    dcover[(comp_a+1, i)] = (comp_q, j)
                    i += 1
                    j += 1
                comp_q += 1
                comp_a += 2
                sig_list_cover.append(Signature(abelian_sig))
                sig_list_cover.append(Signature(abelian_sig))
            else:
                assert False

        #TODO
        res_cond = []
        return cls(sig_list, sig_list_cover, dcover, res_cond)

    def __repr__(self):
        return "GeneralisedQuadraticStratum(sig_list=%r, sig_list_cover=%r, dcover=%r, res_cond=%r)" \
            % (self._sig_list,self._sig_list_cover,self._dcover,self._res_cond)

    @property
    def smooth_QLG(self):
        """
        The smooth EmbeddedQuadraticLevelGraph inside a GeneralisedQuadraticStratum.

        Note that the graph might be disconnected!

        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=QuadraticStratum((2,2), "p")
            sage: X.smooth_QLG.QLG
            QuadraticLevelGraph([2],[[1, 2]],[],{1: 2, 2: 2},[0],True)

            Note that we get a single disconnected graph if the stratum is
            disconnected.

            sage: X=GeneralisedQuadraticStratum.fromQuadraticSigList([QuadraticSignature((0,), "gs"), QuadraticSignature((0,), "gs")])
            sage: X.smooth_QLG.QLG
            QuadraticLevelGraph([1, 1],[[1], [2]],[],{1: 0, 2: 0},[0, 0],True)

        Returns:
            EmbeddedLevelGraph: The output of unite_embedded_graphs applied to
                the (embedded) smooth_LGs of each component of self.
        """
        if not self._smooth_QLG:
            graph_list = []
            for i, sig in enumerate(self._sig_list):
                g = admcycles.diffstrata.quadraticlevelgraph.smooth_QLG(sig)
                dmp = {j: (i, j-1) for j in range(1, sig.n+1)}
                graph_list.append((self, g, dmp, {0: 0}))
            smooth_QLGs = unite_embedded_quadratic_graphs(tuple(graph_list))
            self._smooth_QLG = next(smooth_QLGs)

            # There should be only one graph up to isomorphism.
            for QLG in smooth_QLGs:
                assert QLG.is_isomorphic(self._smooth_QLG)

        return self._smooth_QLG

    @property
    def involution(self):
        """
        Returns the involution on the cover.
        """
        if self._involution is None:
            self._involution = {}
            for legs in self.dcover_inv.values():
                if len(legs) == 1:
                    l = legs[0]
                    self._involution[l] = l
                else:
                    (l1, l2) = legs
                    self._involution[l1] = l2
                    self._involution[l2] = l1
        return self._involution

    @property
    def dcover(self):
        return self._dcover

    @property
    def dcover_inv(self):
        """
        Returns the inverse of dcover.
        """
        if self._dcover_inv is None:
            self._dcover_inv = {l : [] for l in self._dcover.values()}
            for (l, ll) in self._dcover.items():
                self._dcover_inv[ll].append(l)
        return self._dcover_inv

    @property
    def DG(self):
        assert not self.is_empty()
        if self._DG is None:
            self._DG = admcycles.diffstrata.stratatautring.GenDegenerationGraph(
                self)
        return self._DG

    def quotient(self, enh_profile):
        """
        Returns the EmbeddedQuatraticLevelGraph of the abelian differential given by enh_profile.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Raises:
            ValueError: if the given graph does not admit a non-empty quadratic
                        quotient.

        Returns:
            EmbeddedQuadraticLevelGraph: quotient in self
        """
        def _quotient(self, ELG, inv):
            dicl = {}
            G = self.X.lookup_graph(*enh_profile)
            QLG = G.LG.quadratic_quotient(inv, dicl)
            dmp = {}
            for d, l in G.dmp.items():
                dmp[dicl[d]] = self._dcover[l]
            return EmbeddedQuadraticLevelGraph(self, QLG, dmp, G.dlevels, ELG, dicl)

        # TODO: we are computing all quotients by all possible involutions and check if they are isomorphic. To be removed!
        ELG = self.X.lookup_graph(*enh_profile)
        QLGs = [_quotient(self, ELG, inv) for inv in self.involutions(enh_profile)]
        QLGs = [quot for quot in QLGs if quot.is_legal()] # TODO: checking for
                                                # is_empty should be sufficient.
        if len(QLGs) == 0:
            raise ValueError("Given differential %r is not the square of a quadratic differential in this stratum." % (ELG, ))

        ret = QLGs.pop()
        for other in QLGs:
            if next(ret.isomorphisms(other), None) is None:
                raise RuntimeError("The quotients of %r aren't isomorphic as expected: %r, %r" % (ELG, ret, other))
        return ret

    def has_involution(self, enh_profile):
        """
        Check if enh_profile has an involution, i.e. comes from a quadratic differential.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Returns:
            boolean: True if enh_profile is QD.
        """
        try:
            next(self.involutions(enh_profile))
            return True
        except StopIteration:
            return False

    def involutions(self, enh_profile):
        """
        Iterator over all involutions of enh_profile, i.e. all involutions that testify that enh_profile comes from a quadratic differential.

        We find those by checking
            - if enh_profile is isomorphic to its friend,
            - this isomorphism is an involution,
            - that the number of fixed points on each vertex statisfies #FP=2g-2 (mod 4),
            - that there aren't more then 2g+2 fixed points per vertex.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Yields:
            tuple of dicts: the involution given as (vmap, lmap).
        """
        G = self.X.lookup_graph(*enh_profile)
        friend = self.find_friend(enh_profile)
        for (vmap, lmap) in G.isomorphisms(friend):
            if not is_involution((vmap, lmap)):
                continue
            fixed_verts = [v for v in vmap if v == vmap[v]]

            # If there aren't any fixed vertices there can't be any fixed points.
            if len(fixed_verts) == 0:
                yield (vmap, lmap)
                continue
            fixed_legs = [l for l in lmap if l == lmap[l]]
            bad_iso = False

            # Fixed points can only sit on fixed vertices, so we only need to check those.
            for v in fixed_verts:
                fixed_legs_v = [l for l in fixed_legs if G.LG.vertex(l) == v]
                if (len(fixed_legs_v) - 2*G.LG.genera[v] + 2) % 4 != 0:
                    bad_iso = True
                    break
                if len(fixed_legs_v) > 2*G.LG.genera[v] + 2:
                    bad_iso = True
                    break
            if not bad_iso:
                yield (vmap, lmap)
    
    def find_friend(self, enh_profile):
        """
        Finds the "friend" of enh_profile, that is the
        EmbeddedLevelGraph with the embedding permuted by
        self.involution.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Returns:
            EmbeddedLevelGraph: graph of friend
        """
        G = self.X.lookup_graph(*enh_profile)
        friend_dmp = {l:self.involution[p] for l, p in G.dmp.items()}
        friend = EmbeddedLevelGraph(self.X, G.LG, friend_dmp, G.dlevels)
        return friend
    
    def find_quadratic(self, level=1):
        """
        List the quadratic differentials with level levels.

        Args:
            level (int, optional): Levels of graphs we are checking. Defaults to 1.

        Returns:
            list: list of enhanced profiles of self.X
        """
        if level == 1:
            graph_list = [((i,),0) for i in range(len(self.X.bics))]
        else:
            graph_list = self.X.enhanced_profiles_of_length(level)
        return [ep for ep in graph_list if self.has_involution(ep)]

    """
    def gen_bic_from_abelian(self):
        self._bics_from_abelian = []
        quotients = []
        for ELG in self.find_quadratic():
            try:
                quotients.append(self.quotient(ELG))
            except ValueError:
                pass
        for b in isom_rep(quotients):
            if b.is_legal():
                self._bics_from_abelian.append(b)
            else:
                assert False
                #TODO: should not happen. Remove if.
    """

    def gen_bic(self):
        """
        Generates all BICs (using bic) as EmbeddedLevelGraphs.
        
        Returns:
            list: self._bics i.e. a list of (possibly disconnected) 
                EmbeddedLevelGraphs.
                (More precisely, each one is a tuple consisting of one 
                EmbeddedLevelGraph for every connected component that has
                been fed to unite_embedded_graphs).

        EXAMPLES:

            sage: from admcycles.diffstrata import *
            sage: assert not QuadraticStratum((-1,1), "p").bics
        """
        self._bics = []
        if self.is_empty():
            return
        ## The BICs are the products of BICs for each connected component
        ## (satisfying the residue condition).
        ## Moreover, if there are several connected components, we also need
        ## to include the smooth stratum on each level.
        emb_bic_list = []

        ## First, we establish the dictionaries for the EmbeddedLevelGraphs:
        ## * the marked points of the stratum are numbered (i,j) where (i,j)
        ##      is the j-th point on the i-th connected component.
        ##      Note that j is the index in sig, i.e. starts at 0.
        ## * on each BIC, the i-th point of the signature is the point i+1
        ## mp_dict maps the points on the BIC to the points of the stratum
        for i, sig in enumerate(self._sig_list):
            mp_dict = {j : (i,j-1) for j in range(1,sig.n+1)}
            # We can't build the EmbeddedLevelGraph until we have the data for all
            # components (otherwise we mess up the legality check, etc.)
            # So for now, we just store the generating info for each connected component seperately.
            emb_bic_list_cur = []
            for g in admcycles.diffstrata.bic.bic_alt_noiso(sig):
                level_dict = {g.internal_level_number(0): 0,
                              g.internal_level_number(-1): -1}
                EG = (self,g,mp_dict,level_dict)
                emb_bic_list_cur.append(EG)
            if self._h0 > 1:
                # we need the smooth component on each level
                for l in [0,-1]:
                    emb_bic_list_cur.append((self, admcycles.diffstrata.quadraticlevelgraph.smooth_QLG(sig), mp_dict,
                            {0 : l},  # one for each level
                        )
                    )
            emb_bic_list.append(emb_bic_list_cur)
        # The elements of _bics are now products of the (embedded) bics of the components
        # Careful: The only ones that are not allowed are those, where all
        #       components are on one level!!
        prod_bics = itertools.product(*emb_bic_list)
        for prod_graph in prod_bics:
            # levels are stored in values of the dict in component 3 of each tuple:
            if (any(0 in g[3].values() for g in prod_graph) and
                any(-1 in g[3].values() for g in prod_graph)
            ):
                # NOTE: This actually builds the EmbeddedLevelGraphs!
                for pg in unite_embedded_quadratic_graphs(prod_graph):
                    if pg.is_legal():  # check r-GRC
                        self._bics.append(pg)
        # isomorphism classes:  (possibly figure out how to check earlier?)
        self._bics = admcycles.diffstrata.bic.isom_rep(self._bics)
        return self._bics

    def is_empty(self):
        """
        Check if this stratum is empty.
        """
        if self.X.is_empty():
            return True
        for (i, sig) in enumerate(self._sig_list):
            if sig.difftype == "gs" or sig.g >= 3:
                continue
            if sig.p == 0:
                # This is the finite area case.
                # There are only 4 empty strata by Masur-Smillie.
                sig_without_reg_pts = [s for s in sig.sig if s != 0]
                sig_without_reg_pts.sort()
                if sig_without_reg_pts in [[], [-1, 1], [4], [1, 3]]:
                    return True
                else:
                    continue
            else:
                # The infinite area case.
                if sig.g >= 2:
                    # If g >= 2, every stratum is non-empty, [GT, Theoreme 1.1]
                    continue

                even_order_pole_ind = [(i, j) for j in sig.nonsimple_pole_ind
                                          if sig.sig[j] % 2 == 0]
                even_order_poles = [sig.sig[j]
                                       for (_, j) in even_order_pole_ind]
                ns_odd_order_poles = [s for s in sig.nonsimple_poles
                                      if s % 2 == 1]
                assert len(even_order_poles) + len(ns_odd_order_poles) == sig.nsp

                if sig.g == 1:
                    # In genus 1, the empty strata a given in [GT, Theoreme 1.2].
                    if ns_odd_order_poles:
                        continue
                    if all(s == -4 for s in even_order_poles):
                        pseudo_zeroes = list(sig.zeroes + sig.simple_poles)
                        pseudo_zeroes.sort()
                        a = len(even_order_poles)
                        if pseudo_zeroes in [[4*a], [2*a-1, 2*a+1]]:
                            if all(self.is_2res_zero(s)
                                   for s in even_order_pole_ind):
                                return True
                            else:
                                continue
                    if all(s == -2 for s in even_order_poles):
                        continue
                        # TODO: what happens here? At least if there is only one
                        # pole, its residue should be forced to zero.

                if sig.g == 0:
                    even_order_zeroes = [s for s in sig.zeroes if s % 2 == 0]
                    odd_order_zeroes = [s for s in sig.zeroes if s % 2 == 1] + list(sig.simple_poles)
                    # Note that in [GT] for quadratic differentials
                    # simple poles are considered to be zeroes.

                    # Only the 2-residue of poles with even order may be
                    # restricted. If there aren't any, stop early.
                    if not even_order_poles:
                        continue

                    if ns_odd_order_poles:
                        # This is the case of [GT, Theoreme 1.8]
                        if len(ns_odd_order_poles) == 1 \
                                and all(s != -2 for s in even_order_poles) \
                                and odd_order_zeroes \
                                and sum(even_order_zeroes) < 2*len(even_order_poles):
                            if all(self.is_2res_zero(s)
                                   for s in even_order_pole_ind):
                                return True
                            else:
                                continue
                        else:
                            continue
                    elif not ns_odd_order_poles \
                            and any(s == -2 for s in even_order_poles) \
                            and any(s != -2 for s in even_order_poles):
                        # This is the case of [GT, Theoreme 1.9]
                        if any(s != -2 and s != -4 for s in even_order_poles):
                            continue
                        pseudo_zeroes = list(sig.zeroes + sig.simple_poles)
                        if len(pseudo_zeroes) != 2:
                            continue
                        pseudo_zeroes.sort()
                        num_order2 = sum(1 for s in even_order_poles if s == -2)
                        num_order4 = sum(1 for s in even_order_poles if s == -4)
                        if num_order2 == 1:
                            a = num_order4
                            if pseudo_zeroes == [2*a-1, 2*a-1]:
                                # TODO: What should happen here??
                                print("Warning: maybe not implemented correctly")
                                continue
                            else:
                                continue
                        # TODO: implement the other cases
                        raise RuntimeError("Not implemented for %r" % (sig,))
                        continue
                    elif not ns_odd_order_poles \
                            and all(s < -2 for s in even_order_poles):
                        # This is the case of [GT, Theoreme 1.10]
                        if not all(self.is_2res_zero(s)
                                   for s in even_order_pole_ind):
                            continue
                        if not sig.z + sig.sp >= 3:
                            return True
                        if not even_order_poles:
                            return True
                        if len(even_order_poles) >= 2:
                            if not (len(odd_order_zeroes) >= 3
                                    or (len(odd_order_zeroes) == 2
                                        and sum(s for s in even_order_zeroes) \
                                            >= 2*len(even_order_poles))):
                                return True
                        continue
                    elif not ns_odd_order_poles \
                            and all(s == -2 for s in even_order_poles):
                        # This is the case of
                        # [GT, Propositio 1.11 & Theoreme 1.13]
                        print("Fixme: is_empty not implemented for", sig)
                    else:
                        raise RuntimeError("Not implemented for %r" % (sig,))
        return False

    def is_2res_zero(self, p):
        (j, i) = p
        if self._sig_list[j].sig[i] % 2 != 0:
            raise RuntimeError("Not implemented")
        p_cover = self.dcover_inv[p][0]
        if self.X.smooth_LG.residue_zero(p_cover):
            return True
        return False

    @property
    def lookup_list(self):
        """
        The list of all (ordered) profiles.

        Note that starting with SAGE 9.0 profile numbering is no longer deterministic.

        Note that this generates all graphs and can take a long time for large strata!

        Returns:
            list: Nested list of tuples.

        EXAMPLES ::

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
    def bics(self):
        if self._bics is None:
            self.gen_bic()
        return self._bics

    """
    @property
    def bics_from_abelian(self):
        if self._bics_from_abelian is None:
            self.gen_bic_from_abelian()
        return self._bics_from_abelian

    def check_bics_agree(self):
        ""
        For testing only: Check that bics returned by bics and bics_from_abelian are the same.

        EXAMPLES:

            sage: from admcycles.diffstrata import *
            sage: assert QuadraticStratum((-1,-1,2), "p").check_bics_agree()
            sage: assert QuadraticStratum((2,2), "p").check_bics_agree()
            sage: assert QuadraticStratum((2,2), "gs").check_bics_agree()
            sage: assert QuadraticStratum((-1,1), "p").check_bics_agree()
            sage: assert GeneralisedQuadraticStratum.fromQuadraticSigList([QuadraticSignature((-1,-1,2), "p"), QuadraticSignature((-1,-1,-1,-1), "p")]).check_bics_agree()
            sage: assert GeneralisedQuadraticStratum.fromQuadraticSigList([QuadraticSignature((-1,-1,2), "p"), QuadraticSignature((2,2), "gs")]).check_bics_agree() # long time
            sage: assert GeneralisedQuadraticStratum.fromQuadraticSigList([QuadraticSignature((-2,2), "p")]).check_bics_agree()
        ""
        c = comp_list(self.bics, self.bics_from_abelian)
        if c == ([],[]):
            return True
        else:
            print("Bics don't agree!")
            print("\nIn bics but not in bics_from_abelian:")
            print(c[0])
            print("\nIn bics_from_abelian but not in bics:")
            print(c[1])
            return False
    """

def QuadraticStratum(sig, difftype):
    return GeneralisedQuadraticStratum.fromQuadraticSigList([QuadraticSignature(sig, difftype)])

def is_identity(isom):
    """
    Checks if an automorphism is the identity.

    Note that we only check the leg map.

    Args:
        isom (tuple): tuple of dictionaries: vertex map,
            leg map.

    Returns:
        boolean: check if isom is the identity.

    EXAMPLES ::

        sage: from admcycles.diffstrata.generalisedquadraticstratum import is_identity
        sage: assert is_identity(({1:1}, {1:1, 2:2}))
        sage: assert not is_identity(({1:1}, {1:2, 2:1}))
    """
    _vmap, lmap = isom
    return all(k == v for k, v in lmap.items())

def is_involution(isom):
    """
    Checks if isom is an involution, i.e. the dictionaries
    composed with themselves give the identity.

    Note that this is also true if isom is the identity!

    Args:
        isom (tuple): tuple of dicts: vertex map, leg map.

    EXAMPLES ::

        sage: from admcycles.diffstrata.generalisedquadraticstratum import is_involution
        sage: assert is_involution(({1:1}, {1:1, 2:2}))
        sage: assert is_involution(({1:1}, {1:2, 2:1}))
        sage: assert not is_involution(({1:1}, {1:3, 2:1, 3:2}))
    """
    def _is_involution(d):
        # test if d o d = id
        for k, v in d.items():
            if d[v] != k:
                return False
        return True
    vmap, lmap = isom
    return _is_involution(vmap) and _is_involution(lmap)

#################################
#### Additional tests
#################################

def test_empty_strata():
    """
    TESTS ::
    
    sage: from admcycles.diffstrata.generalisedquadraticstratum import test_empty_strata
    sage: test_empty_strata()
    """
    sigs = [((4,), "p"),
            ((1,3), "p"),
            ((-1,1), "p"),
            ((-2,2), "gs"),
            #((2,-2,-2,-2), "p"),
            ((2,-4,-2), "p")]
    for sig in sigs:
        Q = QuadraticStratum(*sig)
        if Q.bics:
            print("Should not appear for %s:" % (sig,))
            for b in Q.bics:
                print(b)

def test_small_strata_bics():
    """
    TESTS ::
    
    sage: from admcycles.diffstrata.generalisedquadraticstratum import test_small_strata_bics
    sage: test_small_strata_bics()
    """
    from sage.functions.other import factorial
    data = [((0,), "gs", 0),
            ((-1,-1,2), "p", 2),
            ((-1,-1,-1,-1,-1,1), "p", 15),
            ((-1,-1,-1,3), "p", 9),
            ((-1,5), "p", 4),
            ((-8,1,1,1,1), "p", 13)]
    for d in data:
        Q = QuadraticStratum(d[0], d[1])
        if len(Q.bics) != d[2]:
            print("For", Q, "there should be precisely", d[2], "bics, got", len(Q.bics), ":")
            for b in Q.bics:
                print(b)

def test_small_strata_tripple_prods():
    """
    TESTS ::
    
    sage: from admcycles.diffstrata.generalisedquadraticstratum import test_small_strata_tripple_prods
    sage: test_small_strata_tripple_prods()
    """
    from sage.functions.other import factorial
    data = [((0,), "gs", 0),
            ((-1,-1,2), "p", 0),
            ((-1,-1,-1,-1,-1,1), "p", 20),
            ((-1,-1,-1,3), "p", 10),
            #((-1,5), "p", 4), TODO
            ((-8,1,1,1,1), "p", 18)]
    for d in data:
        Q = QuadraticStratum(d[0], d[1])
        if len(Q.DG.triple_prods) != d[2]:
            print("For", Q, "there should be precisely", d[2], "triple prods, got", len(Q.triple_prods), ":")
            for b in Q.DG.triple_prods:
                print(b)
