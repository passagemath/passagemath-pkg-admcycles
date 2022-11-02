from __future__ import print_function

from collections import defaultdict

# pylint does not know sage
from sage.arith.misc import gcd  # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error
from sage.rings.qqbar import QQbar  # pylint: disable=import-error
from sage.structure.sage_object import SageObject  # pylint: disable=import-error

from admcycles.diffstrata.klevelgraph import KLevelGraph
from admcycles.diffstrata.levelgraph import LevelGraph
from admcycles.diffstrata.auxiliary import get_orbits

# TODO get rid of this class all together

class KLevelGraphCover(SageObject):
    r"""
    Create a cover of KLevelGraphs

    INPUT:

    cover : LevelGraph
        The cover
    base : KLevelGraph
        The base
    lmap : {cover.legs: base.legs}
        Map of legs
    vmap (optional) : {range(len(cover.genera)): range(len(base.genera))}
        Map of vertices

    EXAMPLES ::

    """

    def __init__(self, cover, base, lmap, vmap, ltau, vtau):
        # TODO ltau is already in cover (named deck there)
        self.cover = cover
        self.base = base
        self.lmap = lmap
        self.vmap = vmap
        self._vtau = vtau
        self._ltau = ltau
        self.lmap_inv = defaultdict(list)
        for (l1, l2) in lmap.items():
            self.lmap_inv[l2].append(l1)
        self.vmap_inv = defaultdict(list)
        for (v1, v2) in vmap.items():
            self.vmap_inv[v2].append(v1)

        # TODO make execution of tests dependent on some switch
        self._sanity_check()

    @classmethod
    def from_cover(cls, cover):
        ltau = cover.deck
        vtau = cover.deck_v()
        l_orbits = get_orbits(ltau) # Orbits are the new legs, numbered 1,...,n
        # We sort the l_orbits to make sure that the new legs are numbered in some deterministic way.
        l_orbits.sort(key=lambda x: min(x))
        v_orbits = get_orbits(vtau) # Orbits are the new vertices, numbered 0,...,m
        lmap = {}
        for i, o in enumerate(l_orbits):
            for l in o:
                lmap[l] = i + 1
        vmap = {}
        for i, o in enumerate(v_orbits):
            for v in o:
                vmap[v] = i

        leg_attachment = {} # Dictionary of new legs -> new vertices
        new_poleorders = {}
        for i, o in enumerate(l_orbits):
            leg_attachment[i + 1] = vmap[cover.vertex(o[0])]
            new_poleorders[i + 1] = (cover.poleorders[o[0]] + 1) * len(o) - cover.cover_of_k

        new_legs = [[] for _ in v_orbits]
        for l, v in leg_attachment.items():
            new_legs[v].append(l)

        attached_poles = [[new_poleorders[l] for l in ls] for ls in new_legs]
        new_genera = [int((sum(poles) / cover.cover_of_k + 2) / 2) for poles in attached_poles]

        new_edges = list(set(tuple(sorted([lmap[l1], lmap[l2]])) for l1, l2 in cover.edges))
        new_levels = [cover.levels[o[0]] for o in v_orbits]

        base = KLevelGraph(new_genera, new_legs, new_edges, new_poleorders,
                           new_levels, cover.cover_of_k, quiet=True)

        return cls(cover, base, lmap, vmap, ltau, vtau)

    def _sanity_check(self):
        """
        Checks the sanity of the input data.

        Raises ValueError if input data is invalid.
        """
        # TODO: Do some sanity checks (Riemann-Hurwitz, orders, order of tau, internal level numbers agree, etc.)

        assert self.cover.cover_of_k == self.base.k

        # Make shure lmap and vmap are valid
        if set(self.lmap.keys()) != set(flatten(self.cover.legs)):
            raise ValueError("lmap has invalid keys")
        if set(self.vmap.keys()) != set(range(len(self.cover.genera))):
            raise ValueError("vmap has invalid keys")
        if set(self.lmap.values()) != set(flatten(self.base.legs)):
            raise ValueError("lmap has invalid values", self)
        if set(self.vmap.values()) != set(range(len(self.base.genera))):
            raise ValueError("vmap has invalid values")

    def __repr__(self):
        return "KLevelGraphCover("+self.input_as_string()+")"

    def __hash__(self):
        return hash(repr(self))

    def __str__(self):
        return (
            "KLevelGraphCover " +
            repr(
                self.cover) +
            ' ' +
            repr(
                self.base) +
            ' ' +
            repr(
                self.lmap) +
            ' ' +
            repr(
                self.vmap) +
            ' ' +
            repr(
                self._ltau) +
            ' ' +
            repr(
                self._vtau))

    def input_as_string(self):
        """
        return a string that can be given as argument to __init__ to give self
        """
        return (repr(self.cover) + ',' + repr(self.base) + ','
                + repr(self.lmap) + ',' + repr(self.vmap) + ','
                + repr(self._ltau) + ',' + repr(self._vtau))

    def __eq__(self, other):
        if not isinstance(other, KLevelGraphCover):
            return False
        return (
            self.cover == other.cover) and (
            self.base == other.base) and (
            self.lmap == other.lmap) and (
            self.vmap == other.vmap) and (
            self._ltau == other._ltau) and (
            self._vtau == other._vtau)

    @property
    def k(self):
        return self.base.sig.k

    def ltau(self, l, i=1):
        for _ in range(i):
            l = self._ltau[l]
        return l

    def etau(self, e, i=1):
        return (self.ltau(e[0], i), self.ltau(e[1], i))

    def vtau(self, v, i=1):
        for _ in range(i):
            v = self._vtau[v]
        return v

    def squish_vertical(self, i):
        """
        Squish the level l (and the next lower level!) and return the new graph.

        WARNING: Level l-1 does not exist anymore afterwards!!!

        Args:
            l (int): (internal) level number
            quiet (bool, optional): No output. Defaults to True.

        Returns:
            KLevelGraphCover
        """
        vsquish = {}
        newBase = self.base.squish_vertical(i, vsquish, quiet=True)

        vsquish_cov = {}
        newCover = self.cover.squish_vertical(i, vsquish_cov, quiet=True)

        vsquish_cov_inv = defaultdict(list)
        for v, vv in vsquish_cov.items():
            vsquish_cov_inv[vv].append(v)

        newLegsCover = flatten(newCover.legs)
        newLtau = {l: ll for l, ll in self._ltau.items() if l in newLegsCover}
        newVtau = {v: vsquish_cov[self.vtau(vsquish_cov_inv[v][0])] \
                   for v in range(len(newCover.genera))}
        newLmap = {l: ll for l, ll in self.lmap.items() if l in newLegsCover}
        newVmap = {v: vsquish[self.vmap[vsquish_cov_inv[v][0]]] \
                   for v in range(len(newCover.genera))}
        return KLevelGraphCover(newCover, newBase, newLmap, newVmap, newLtau, newVtau)

    def delta(self, i):
        """
        Squish all levels except for i.

        Note that delta(1) contracts everything except top-level and that the
        argument is interpreted via internal_level_number (i.e. a relative level number).

        Args:
            i (int): Level not to be squished.

        Returns:
            KLevelGraphCover
        """
        vdelta = {}
        newBase = self.base.delta(i, vdelta, quiet=True)

        vdelta_cov = {}
        newCover = self.cover.delta(i, vdelta_cov, quiet=True)

        vdelta_cov_inv = defaultdict(list)
        for v, vv in vdelta_cov.items():
            vdelta_cov_inv[vv].append(v)

        newLegsCover = flatten(newCover.legs)
        newLtau = {l: ll for l, ll in self._ltau.items() if l in newLegsCover}
        newVtau = {v: vdelta_cov[self.vtau(vdelta_cov_inv[v][0])] \
                   for v in range(len(newCover.genera))}
        newLmap = {l: ll for l, ll in self.lmap.items() if l in newLegsCover}
        newVmap = {v: vdelta[self.vmap[vdelta_cov_inv[v][0]]] \
                   for v in range(len(newCover.genera))}
        return KLevelGraphCover(newCover, newBase, newLmap, newVmap, newLtau, newVtau)

#################################
#### Additional tests
#################################

def test_empty_strata():
    """
    TESTS ::
    
    sage: from admcycles.diffstrata.klevelgraphcover import test_empty_strata
    sage: test_empty_strata()
    """
    from admcycles.diffstrata import bic_alt
    from admcycles.diffstrata.sig import QuadraticSignature
    sigs = [QuadraticSignature((4,), "p"),
            QuadraticSignature((1,3), "p"),
            QuadraticSignature((-1,1), "p"),
            QuadraticSignature((-2,2), "gs"),
            QuadraticSignature((2,-2,-2,-2), "p"),
            QuadraticSignature((2,-4,-2), "p")]
    for sig in sigs:
        if bic_alt(sig):
            print("Should not appear for %s:" % (sig,))
            for b in bic_alt(sig):
                print(b)
