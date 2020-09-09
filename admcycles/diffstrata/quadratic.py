from __future__ import print_function

from admcycles.diffstrata.generalisedstratum import GeneralisedStratum, Stratum
from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph
from admcycles.diffstrata.embeddedquadraticlevelgraph import EmbeddedQuadraticLevelGraph
from admcycles.diffstrata.sig import Signature
import admcycles

class QuadraticStratum:
    def __init__(self, sig):
        if isinstance(sig, tuple):
            self.sig = Signature(sig,2)
        else:
            assert sig.k == 2
            self.sig = sig
        abelian_sig = []
        self.invol_dict = {}
        self.dmp_cover = {} # multi-valued map from the markings of self to those of the cover (values are tuples of tuples)
        self.dmp_cover_inv = {} # inverse of dmp_cover
        i = 0  # count points in new sig to describe involution
        j = 0  # count points in own sig
        has_fixpoint = False
        for a in self.sig.sig:
            if a % 2 == 0:
                abelian_sig.extend([a/2, a/2])
                self.invol_dict[(0,i)] = (0, i+1)
                self.invol_dict[(0,i+1)] = (0, i)
                self.dmp_cover[(0,j)] = ((0,i), (0,i+1))
                self.dmp_cover_inv[(0,i)] = (0,j)
                self.dmp_cover_inv[(0,i+1)] = (0,j)
                i += 2
            else:
                has_fixpoint = True
                abelian_sig.append(a+1)
                self.invol_dict[(0,i)] = (0,i)
                self.dmp_cover[(0,j)] = ((0,i),)
                self.dmp_cover_inv[(0,i)] = (0,j)
                i += 1
            j += 1
        if not has_fixpoint:
            raise ValueError("Only QuadraticStrata with at least one zero or pole with of odd order are supported at the moment.")
            # TODO: If there isn't at least one fixpoint, the abelian cover
            # is disconnected. In this case, the labels will be different.
        self.abelian_sig = tuple(abelian_sig)
        self.X = Stratum(abelian_sig)
        self._bics = None
        self._bics_from_abelian = None

    def __repr__(self):
        return "QuadraticStratum(sig=%r)" % (self.sig,)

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
            return EmbeddedQuadraticLevelGraph(self, QLG, dmp, G.dlevels)

        print("WARNING: we are computing all quotients by all possible involutions and check if they are isomorphic. To be removed!")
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
            - that the number of fixed points on each vertex is even and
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
        List the quadratic differentials of with level levels.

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
        for ELG in self.find_quadratic():
            EQLG = self.quotient(ELG)
            if all(next(EQLG.isomorphisms(g), None) == None for g in self._bics_from_abelian):
                self._bics_from_abelian.append(EQLG)

    def gen_bic(self):
        #TODO check if empty?
        self._bics = []
        mp_dict = {j: (0,j-1) for j in range(1,self.sig.n+1)}
        for g in admcycles.diffstrata.bic.bic_alt_noiso(self.sig):
            level_dict = {g.internal_level_number(0): 0,
                          g.internal_level_number(-1): -1}
            EQLG = EmbeddedQuadraticLevelGraph(self, g, mp_dict, level_dict)
            if not EQLG.is_legal():
                print("Not legal")
                continue
            if all(next(EQLG.isomorphisms(eg), None) == None for eg in self._bics):
                self._bics.append(EQLG)          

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

        sage: from admcycles.diffstrata.quadratic import is_identity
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

        sage: from admcycles.diffstrata.quadratic import is_involution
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
