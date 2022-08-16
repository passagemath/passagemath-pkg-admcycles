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

    def reduced_type_of_vertex(self, v):
        k = self.base.sig.k
        d_v = len(self.vmap_inv[v])
        k_v = k / d_v
        ll = self.base.legsatvertex(v)
        type_v = sorted([self.base.orderatleg(l) for l in ll])
        reduced_type = sorted([o/d_v for o in type_v if o != 0])
        assert all(o.is_integer() for o in reduced_type)
        return(k_v, reduced_type)

    def is_inconvenient_vertex(self, v):
        """
        Check if v is inconvenient.

        Note that we make havy use of the fact that there are no horizontal
        edges!
        """
        k = self.base.sig.k
        if k > 2:
            raise NotImplementedError("Not implemented for k > 2!")
        g = self.base.genus(v)
        if g >= 2:
            return False
        k_v, reduced_type = self.reduced_type_of_vertex(v)
        if k_v == 1:
            if g != 0:
                return False
            # The vertex may by MUW-inconvenient
            poles = [-o for o in reduced_type if o < -1]
            sum_poles = sum(poles)
            num_poles = len(poles)
            if any(a > sum_poles - (num_poles + 1) for a in reduced_type):
                return True
        elif k_v == 2:
            poles = [-o for o in reduced_type if o < -2]
            odd_poles = [o for o in poles if o % 2 == 1]
            even_poles = [o for o in poles if o % 2 == 0]
            zeros = [o for o in reduced_type if o > -2] # including -1
            odd_zeros = [o for o in zeros if o % 2 == 1]
            even_zeros = [o for o in zeros if o % 2 == 0]
            # The case (4p; -4^p) [GT, Theoreme 1.2 i)]
            if g == 1 and all(p == 4 for p in poles) and zeros == [4*len(poles)]:
                return True

            # The case (2p-1,2p+1; -4^p) [GT, Theoreme 1.2 i)]
            if g == 1 and all(p == 4 for p in poles) and \
                    zeros == [2*len(poles)-1,2*len(poles)+1]:
                return True

            # The case [GT, Theoreme 1.8 i)]
            if g == 0 and len(odd_poles) == 1 and len(odd_zeros) <= 1 and \
                    sum(even_zeros) < k*len(even_poles):
                return True

            # The case [GT, Theoreme 1.10]
            if g == 0 and not odd_poles and even_poles:
                if len(even_poles) == 1 and len(zeros) >= 3:
                    return False
                if len(even_poles) >= 2 and len(zeros) >= 3 and \
                        len(odd_zeros) >= 3:
                    return False
                if len(even_poles) >= 2 and len(zeros) >= 3 and \
                        len(odd_zeros) >= 2 and \
                        sum(even_zeros) >= k*len(even_poles):
                    return False
                return True
        return False

    def is_illegal_vertex(self, v):
        """
        Check if v is illegal.

        Note that we make havy use of the fact that there are no horizontal
        edges!
        """
        g = self.base.genus(v)
        k_v, reduced_type = self.reduced_type_of_vertex(v)
        if g == 0 and all(o >= -1 for o in reduced_type) and \
                sum(1 for o in reduced_type if o == -1) == 1:
            return True
        if g == 0 and gcd(reduced_type + [k_v]) != 1:
            return True
        if g == 1 and reduced_type == [-1,1]:
            return True
        if g == 1 and k_v >= 2 and not reduced_type:
            return True
        if g == 2 and k_v == 2 and  \
                (reduced_type == [4] or reduced_type == [1,3]):
            return True
        return False

    def effective_generalized_cycle_vectors(self, v, joined_poles=None):
        """
        For a vertex v of the base, TODO

        Args:
            v (int): vertex number (index of self.base.genera)

        Yields:
            [{int: element of QQbar}]: TODO

        EXAMPLES ::
            sage: from admcycles.diffstrata.klevelgraph import KLevelGraph
            sage: from admcycles.diffstrata.klevelgraphcover import KLevelGraphCover
            sage: B = KLevelGraph([1, 3, 0],[[1, 8, 9], [3, 5, 7], [6, 10, 11]],[(1, 3), (5, 6)],{1: 0, 3: -4, 5: 0, 6: -4, 7: 12, 8: -3, 9: 3, 10: -4, 11: 4},[0 -1, -2],2,True)
            sage: C = KLevelGraph([1, 3, 0],[[1, 2, 8, 9], [3, 4, 5, 7], [6, 10, 11, 12, 13]],[(1, 3), (2, 4), (5, 6)],{1: 0, 2: 0, 3: -2, 4: -2, 5: 0, 6: -2, 7: 8, 8: -4, 9: 4, 10: -2, 11: 2, 12: -2, 13: 2},[0, -1, -2],1,True)
            sage: lmap = {1: 1, 2: 1, 3: 3, 4: 3, 5: 5, 6: 6, 7: 7, 8: 8, 9: 9, 10: 10, 11: 11, 12: 10, 13: 11}
            sage: vmap = {0: 0, 1: 1, 2: 2}
            sage: ltau = {1: 2, 2: 1, 3: 4, 4: 3, 5: 5, 6: 6, 7: 7, 8: 8, 9: 9, 10: 12, 11: 13, 12: 10, 13: 11}
            sage: vtau = {0: 0, 1: 1, 2: 2}
            sage: cov = KLevelGraphCover(C, B, lmap, vmap, ltau, vtau)
            sage: list(cov.effective_generalized_cycle_vectors(0))
            []
            sage: list(cov.effective_generalized_cycle_vectors(1))
            [{3: 1}]
            sage: list(cov.effective_generalized_cycle_vectors(2))
            [{6: 0, 10: 1}]
            sage: list(cov.effective_generalized_cycle_vectors(2, joined_poles=[[8, 10, 12]]))
            [{6: 0, 10: 1}]
            sage: list(cov.effective_generalized_cycle_vectors(2, joined_poles=[[10], [12]]))
            []
        """
        vecs = []
        vc = self.vmap_inv[v][0]
        legs_cov = [l for l in self.cover.legsatvertex(vc) if self.cover.orderatleg(l) <= -1]
        legs = [l for l in self.base.legsatvertex(v) if self.base.orderatleg(l) <= -self.k]
        assert set(self.lmap[l] for l in legs_cov) == set(legs)
        if not legs:
            return
        cycles = self.cover.simple_cycles(vc)
        # cycles are in a form ((vertices), (edges)).
        # A list [(v1, v2, e), ...] where e is the edge from v1 to v2 is more
        # convenient for now, so we convert it
        cycles = []
        for vs, es in self.cover.simple_cycles(vc):
            c = []
            for i in range(len(es)):
                c.append((vs[i], vs[i+1], es[i]))
            cycles.append(c)

        # We add the free-pole-paths to the cycles, but not all of them:
        # We want only those where both ends are joined by a residue condition
        # or both ends do not appear in any residue condition.
        # To handle everything at once in the following, we add a "phantom vertex" at every end of each path.
        # We name the fake vertex added to the half edges l by -l, and the
        # corresponding edge (-l, l).
        # Make shure we don't produce naming conflicts
        assert all(l >= 1 for legs in self.cover.legs for l in legs)
        for vs, es, l1, l2 in self.cover.pole_paths(vc):
            if joined_poles is not None:
                good_cycle = True
                for r in joined_poles:
                    if (l1 in r and l2 not in r) or \
                            (l2 in r and l1 not in r):
                        good_cycle = False
                        break
                if not good_cycle:
                    continue
            c = [(-l1, vs[0], (-l1, l1))] 
            for i in range(len(es)):
                c.append((vs[i], vs[i+1], es[i]))
            c.append((vs[-1], -l2, (-l2, l2)))
            cycles.append(c)

        def fakevtau(v1, i):
            if v1 < 0:
                return -self.ltau(-v1, i)
            else:
                return self.vtau(v1, i)

        def fakeetau(e, i):
            if e[0] < 0:
                l = self.ltau(e[1], i)
                return (-l, l)
            else:
                return self.etau(e, i)

        for c in cycles:
            vec_cov = {l : 0 for l in legs_cov}
            for v1, v2, e, i in [(fakevtau(v1, i), fakevtau(v2, i), fakeetau(e, i), i) \
                    for (v1, v2, e) in c for i in range(self.base.sig.k)]:
                if v1 == v2:
                    # This edge is a self-loop. This should not happen and we
                    # don't handle it.
                    raise ValueError("Self-loops are not permitted")
                if v1 == vc:
                    # We are leaving vertex v through the edge e
                    if e[0] in vec_cov:
                        vec_cov[e[0]] += QQbar.zeta(self.k)**i
                    elif e[1] in vec_cov:
                        vec_cov[e[1]] += QQbar.zeta(self.k)**i
                    else:
                        raise RuntimeError("Edge not found")
                elif v2 == vc:
                    # We are entering vertex v through the edge e
                    if e[0] in vec_cov:
                        vec_cov[e[0]] -= QQbar.zeta(self.k)**i
                    elif e[1] in vec_cov:
                        vec_cov[e[1]] -= QQbar.zeta(self.k)**i
                    else:
                        raise RuntimeError("Edge not found")
            if any(r != 0 for r in vec_cov.values()):
                vec = {}
                for l, r in vec_cov.items():
                    lb = self.lmap[l]
                    rb = r**self.k
                    if lb in vec:
                        assert(vec[lb] == rb), repr(self)
                    else:
                        vec[lb] = rb
                # Normalize vec to easily check for linear independence
                # We normalize such that the first non-zero entry is 1, where
                # the order is given by the list legs.
                d = None
                for l in legs:
                    if vec[l] != 0:
                        d = vec[l]
                        break
                assert d is not None
                vec = {l: r/d for l, r in vec.items()}
                if not vec in vecs:
                    vecs.append(vec)
                    yield vec

    def is_admissible_cycle(self, v, r):
        """
        Check if r is an admissible cycle-vector for v.

        Note that we make havy use of the fact that there are no horizontal
        edges!
        """
        if not self.is_inconvenient_vertex(v):
            # The vertex is not inconvenient at all
            return True
        if not any(w != 0 for w in r.values()):
            # The cycle is not effective
            return False
        k = self.k
        if k > 2:
            raise NotImplementedError("Not implemented for k > 2!")
        g = self.base.genus(v)
        k_v, reduced_type = self.reduced_type_of_vertex(v)
        # The only cases we have to check carefully are the once from
        # [GT, Theoreme 1.10] where more then one line is missing.
        # In all other cases, only the origin is missing and the existence
        # of any effective cycle is sufficient.
        if k_v != 2 or g != 0:
            return True
        poles = [-o for o in reduced_type if o < -2]
        odd_poles = [o for o in poles if o % 2 == 1]
        zeros = [o for o in reduced_type if o > -2] # including -1
        if len(zeros) != 2 or odd_poles:
            return True
        p = len(poles)
        if p < 2:
            return True
        a1, a2 = zeros
        if a1 == a2:
            # This may only be the case ((2p+b-5)^2; -b,-b-2,-4^{p-2})
            b = a1+5-2*p
            if b % 2 != 0 or b < 4:
                return True
            if not sorted(reduced_type) == sorted([a1, a1, -b, -b-2] + [-4 for _ in range(p-2)]):
                return True
            # This indeed is the above case.
            # The vector (1, 1, 0, ..., 0) is missing.

            # The vector r should be normalized, but better check
            assert 1 in r.values()

            if b != 4:
                for l in self.base.legsatvertex(v):
                    if l in r:
                        if self.base.orderatleg(l) in (-b, -b-2):
                            if r[l] != 1:
                                return True
                        else:
                            assert self.base.orderatleg(l) == -4
                            if r[l] != 0:
                                return True
                return False
            else:
                # If b == 4, the possition of the 1s is not uniquely determined.
                onesAtFour = 0
                for l in self.base.legsatvertex(v):
                    if l in r:
                        if self.base.orderatleg(l) == -6:
                            if r[l] != 1:
                                return True
                        else:
                            assert self.base.orderatleg(l) == -4
                            if r[l] == 1:
                                onesAtFour += 1
                            elif r[l] == 0:
                                continue
                            else:
                                return True
                return onesAtFour != 1
        elif abs(a1 - a2) == 2:
            # This may only be the case (2p+b-7, 2p+b-5; -b^2,-4^{p-2})
            b = min(a1,a2)+7-2*p
            if b % 2 != 0 or b < 4:
                return True
            if not sorted(reduced_type) == sorted([a1, a2, -b, -b] + [-4 for _ in range(p-2)]):
                return True
            # This indeed is the above case.
            # The vector (1, 1, 0, ..., 0) is missing.

            # The vector r should be normalized, but better check
            assert 1 in r.values()

            if b != 4:
                for l in self.base.legsatvertex(v):
                    if l in r:
                        if self.base.orderatleg(l) == -b:
                            if r[l] != 1:
                                return True
                        else:
                            assert self.base.orderatleg(l) == -4
                            if r[l] != 0:
                                return True
                return False
            else:
                # If b == 4, the possition of the 1s is not uniquely determined.
                assert all(self.base.orderatleg(l) == -4 for l in self.base.legsatvertex(v) if l in r)
                vals = sorted(set(r.values()))
                if vals != [0, 1] and vals != [1]:
                    return True
                return sum(w for w in r.values()) != 2
        else:
            return True

        raise RuntimeError("Should never be reached")

    def is_legal(self, joined_poles=None):
        # TODO Check for horizontal edges?

        for v in range(len(self.base.genera)):
            if self.is_illegal_vertex(v):
                return False
            if self.is_inconvenient_vertex(v):
                R = self.effective_generalized_cycle_vectors(v, joined_poles)
                r1 = next(R, None)
                if r1 is None:
                    # There is no effective cycle at all
                    return False
                r2 = next(R, None)
                if r2 is not None:
                    # There is a pair of indipendent cycles
                    continue
                # legal iff r1 is admissible for v
                if not self.is_admissible_cycle(v, r1):
                    return False
        return True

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
