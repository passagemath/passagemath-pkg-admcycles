from __future__ import print_function

from collections import defaultdict

# pylint does not know sage
from sage.structure.sage_object import SageObject  # pylint: disable=import-error
from sage.arith.misc import gcd  # pylint: disable=import-error

from admcycles.diffstrata.klevelgraph import KLevelGraph
from admcycles.diffstrata.levelgraph import LevelGraph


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
    vmap : {range(len(cover.genera)): range(len(base.genera))}
        Map of vertices

    EXAMPLES ::

    """

    def __init__(self, cover, base, lmap, vmap):
        self.cover = cover
        self.base = base
        self.lmap = lmap
        self.vmap = vmap
        self.vmap_inv = defaultdict(list)
        for (v1, v2) in vmap.items():
            self.vmap_inv[v2].append(v1)

        # TODO: Do some sanity checks (Riemann-Hurwitz etc.)?

    def __eq__(self, other):
        if not isinstance(other, KLevelGraphCover):
            return False
        return (
            self.cover == other.cover) and (
            self.base == other.base) and (
            self.lmap == other.lmap) and (
            self.vmap == other.vmap)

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

    def is_legal(self):
        if not self.cover.is_legal():
            return False
        # TODO Check for horizontal edges?
        for v in range(len(self.base.genera)):
            if self.is_illegal_vertex(v):
                return False
            if self.is_inconvenient_vertex(v):
                print("Warning: legality check not sufficient!")
        return True
        #raise NotImplementedError()
