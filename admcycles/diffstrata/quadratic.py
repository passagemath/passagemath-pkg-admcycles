from __future__ import print_function

from admcycles.diffstrata.generalisedstratum import GeneralisedStratum, Stratum
from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph
from admcycles.diffstrata.sig import Signature

class QuadraticStratum:
    def __init__(self, sig):
        self.sig = sig
        abelian_sig = []
        self.invol_dict = {}
        i = 0  # count points in new sig to describe involution
        for a in sig:
            if a % 2 == 0:
                abelian_sig.extend([a/2, a/2])
                self.invol_dict[(0,i)] = (0, i+1)
                self.invol_dict[(0,i+1)] = (0, i)
                i += 2
            else:
                abelian_sig.append(a+1)
                self.invol_dict[(0,i)] = (0,i)
                i += 1
        self.abelian_sig = tuple(abelian_sig)
        self.X = Stratum(abelian_sig)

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
