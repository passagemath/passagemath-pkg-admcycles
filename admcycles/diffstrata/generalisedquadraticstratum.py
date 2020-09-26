from __future__ import print_function

import itertools

from sage.structure.sage_object import SageObject # pylint: disable=import-error

from admcycles.diffstrata.generalisedstratum import GeneralisedStratum
from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph
from admcycles.diffstrata.embeddedquadraticlevelgraph import EmbeddedQuadraticLevelGraph
from admcycles.diffstrata.sig import Signature, QuadraticSignature
from admcycles.diffstrata.bic import isom_rep, comp_list
from admcycles.diffstrata.aux import unite_embedded_quadratic_graphs
import admcycles

class GeneralisedQuadraticStratum(SageObject):
    """
    A union of (meromorphic) quadratic strata with residue conditions.

    A GeneralisedQuadraticStratum is uniquely identified by the following information:

    * sig_list : list of QuadraticSignatures [sig_1,...,sig_n], where
        sig_i is the QuadraticSignature of the component i,

    * res_cond : list of residue conditions on the canonical cover,
        i.e. [R_1,...,R_n] where each R_l is a list of tuples (i,j,l),
        corresponding to the l-th preimage of the j-th component of sig_i, that
        share a residue condition (i.e. the residues at these poles add up to 0).

    Note that the residue theorem for each component and the conditions coming from the cover construction (that is, the residues of preimages of one point
    add up to zero) will be added automatically.
    """

    def __init__(self, sig_list, res_cond=[]):
        assert all(sig.k == 2 for sig in sig_list)
        self._sig_list = sig_list
        self._res_cond = res_cond
        self._h0 = len(sig_list)
        self._init_abelian_sig()
        self.X = GeneralisedStratum(self._abelian_sig_list, self._abelian_res_cond_cover + self._abelian_res_cond_extra)
        self._bics = None
        self._bics_from_abelian = None

    def __repr__(self):
        return "GeneralisedQuadraticStratum(sig=%r)" % (self._sig_list,)

    def _init_abelian_sig(self):
        self._abelian_sig_list = []
        self._abelian_res_cond_cover = [] # residue conditions coming from the covering construction (that is: residues of all preimages of a point add up to zero)
        self._abelian_res_cond_extra = [] # residue conditions coming from self.res_cond
        self.invol_dict = {} # the involution on the marked points of the abelian cover
        self.dmp_cover = {} # multi-valued map from the markings of self to those of the cover (values are tuples of tuples)
        self.dmp_cover_inv = {} # inverse of dmp_cover
        comp_q = 0 # number of next connected quadratic component
        comp_a = 0 # number of next connected abelian component
        for sig in self._sig_list:
            i = 0  # count points in new (abelian) sig to describe involution
            j = 0  # count points in quadratic sig
            abelian_sig = []
            if sig.difftype == "p":
                for a in sig.sig:
                    if a % 2 == 0:
                        abelian_sig.extend([a/2, a/2])
                        self._abelian_res_cond_cover.append([(comp_a, i), (comp_a, i+1)]) # The residues at the two preimages need to add up to zero
                        self.invol_dict[(comp_a, i)] = (comp_a, i+1)
                        self.invol_dict[(comp_a, i+1)] = (comp_a, i)
                        self.dmp_cover[(comp_q, j)] = ((comp_a, i), (comp_a, i+1))
                        self.dmp_cover_inv[(comp_a, i)] = (comp_q, j)
                        self.dmp_cover_inv[(comp_a, i+1)] = (comp_q, j)
                        i += 2
                    else:
                        abelian_sig.append(a+1)
                        self._abelian_res_cond_cover.append([(comp_a, i)]) # The residue at fixed points is forced to be zero (TODO: check)
                        self.invol_dict[(comp_a, i)] = (comp_a, i)
                        self.dmp_cover[(comp_q, j)] = ((comp_a, i),)
                        self.dmp_cover_inv[(comp_a, i)] = (comp_q, j)
                        i += 1
                    j += 1
                comp_q += 1
                comp_a += 1
                self._abelian_sig_list.append(Signature(abelian_sig))
            elif sig.difftype == "gs":
                if any(a % 2 != 0 for a in sig.sig):
                    raise ValueError("Strata with points of odd order can not be global squares")
                for a in sig.sig:
                    abelian_sig.extend([a/2])
                    self._abelian_res_cond_cover.append([(comp_a, i), (comp_a+1, i)]) # The residues at the two preimages need to add up to zero
                    self.invol_dict[(comp_a, i)] = (comp_a+1, i)
                    self.invol_dict[(comp_a+1, i)] = (comp_a, i)
                    self.dmp_cover[(comp_q, j)] = ((comp_a, i), (comp_a+1, i))
                    self.dmp_cover_inv[(comp_a, i)] = (comp_q, j)
                    self.dmp_cover_inv[(comp_a+1, i)] = (comp_q, j)
                    i += 1
                    j += 1
                comp_q += 1
                comp_a += 2
                self._abelian_sig_list.append(Signature(abelian_sig))
                self._abelian_sig_list.append(Signature(abelian_sig))
            else:
                assert False

        self._abelian_res_cond_extra = [[self.dmp_cover[(i,j)][l] for (i,j,l) in r] for r in self._res_cond]

    def res_cond_tup_from_ab_leg(self, l):
        """
        For a leg (i,j), where (i, j) refers to a the abelian signature of self,
        return a tuple (i, j, l) as expected by self.__ini__.
        """
        quad_l = self.dmp_cover_inv[l]
        if self.dmp_cover[quad_l][0] == l:
            return (quad_l[0], quad_l[1], 0)
        elif self.dmp_cover[quad_l][1] == l:
            return (quad_l[0], quad_l[1], 1)
        else:
            raise RuntimeError("Data is inconsistend.")

    def quotient(self, enh_profile):
        """
        Returns the EmbeddedQuatraticLevelGraph of the abelian differential given by enh_profile.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Returns:
            EmbeddedQuadraticLevelGraph: quotient in self
        """
        def _quotient(self, ELG, inv):
            dicl = {}
            G = self.X.lookup_graph(*enh_profile)
            QLG = G.LG.quadratic_quotient(inv, dicl)
            dmp = {}
            for d, l in G.dmp.items():
                dmp[dicl[d]] = self.dmp_cover_inv[l]
            return EmbeddedQuadraticLevelGraph(self, QLG, dmp, G.dlevels, ELG, dicl)

        # TODO: we are computing all quotients by all possible involutions and check if they are isomorphic. To be removed!
        ELG = self.X.lookup_graph(*enh_profile)
        QLGs = [_quotient(self, ELG, inv) for inv in self.involutions(enh_profile)]
        if len(QLGs) == 0:
            raise ValueError("Given differential is not the square of a quadratic differential in this stratum.")

        ret = QLGs.pop()
        for other in QLGs:
            if next(ret.isomorphisms(other), None) is None:
                raise RuntimeError("The quotients aren't isomorphic as expected")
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
            - there are no genus 1 vertices without fixed points and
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
                if G.LG.genera[v] == 1 and len(fixed_legs_v) == 0:
                    # There aren't any fixpoint-free involutions in genus 1
                    bad_iso = True
                    break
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
        self.invol_dict.

        Args:
            enh_profile (tuple): enhanced profile of self.X

        Returns:
            EmbeddedLevelGraph: graph of friend
        """
        G = self.X.lookup_graph(*enh_profile)
        friend_dmp = {l:self.invol_dict[p] for l, p in G.dmp.items()}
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

    def gen_bic_from_abelian(self):
        self._bics_from_abelian = []
        for b in isom_rep(self.quotient(ELG) for ELG in self.find_quadratic()):
            if b.is_legal():
                self._bics_from_abelian.append(b)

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
        TODO: Are there any empty quadratic strata with infinity area (i.e.
        with poles of order >= 2)?
        """
        if self.X.is_empty():
            return True
        for sig in self._sig_list:
            if sig.difftype == "gs":
                continue
            sig_without_zeros = [s for s in sig.sig if s != 0]
            sig_without_zeros.sort()
            if sig_without_zeros in [[], [-1, 1], [4], [1, 3]]:
                # These strata are empty by Masur-Smillie.
                return True
        return False

    @property
    def bics(self):
        if self._bics is None:
            self.gen_bic()
        return self._bics

    @property
    def bics_from_abelian(self):
        if self._bics_from_abelian is None:
            self.gen_bic_from_abelian()
        return self._bics_from_abelian

    def check_bics_agree(self):
        """
        For testing only: Check that bics returned by bics and bics_from_abelian are the same.

        EXAMPLES:

            sage: from admcycles.diffstrata import *
            sage: assert QuadraticStratum((-1,-1,2), "p").check_bics_agree()
            sage: assert QuadraticStratum((2,2), "p").check_bics_agree()
            sage: assert QuadraticStratum((2,2), "gs").check_bics_agree()
            sage: assert QuadraticStratum((-1,1), "p").check_bics_agree()
            sage: assert GeneralisedQuadraticStratum([QuadraticSignature((-1,-1,2), "p"), QuadraticSignature((-1,-1,-1,-1), "p")]).check_bics_agree()
            sage: assert GeneralisedQuadraticStratum([QuadraticSignature((-1,-1,2), "p"), QuadraticSignature((2,2), "gs")]).check_bics_agree() # long time
            sage: assert GeneralisedQuadraticStratum([QuadraticSignature((-2,2), "p")]).check_bics_agree()
        """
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

class QuadraticStratum(GeneralisedQuadraticStratum):
    def __init__(self, sig, difftype):
        super(QuadraticStratum, self).__init__([QuadraticSignature(sig, difftype)])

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
