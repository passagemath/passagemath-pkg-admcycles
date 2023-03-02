"""
The target smooth projective variety for a moduli of stable maps

This file implements an abstract base class :class:`LocalizedStableMapTarget`
and concrete instances of it such as :class:`LocalizedStableMapToricTarget`
which represent target varieties for stable maps.
"""

from abc import ABC, abstractmethod
from sage.schemes.toric.variety import ToricVariety_field

class LocalizedStableMapTarget(ABC):
    """
    The abstract base class representing a target smooth variety for
    the moduli of stable maps.
    """
    @abstractmethod
    def fixed_points(self):
        """
        Iterate over all torus-fixed points in the target variety.
        """
        pass

    @abstractmethod
    def fixed_curves(self):
        """
        Iterate over all torus-fixed curves in this variety.

        OUTPUT: pairs ``(p, q)`` of torus-fixed points ``p`` and ``q``
        connected by a torus-fixed curve.
        """
        pass

    #@abstractmethod
    #def H2(self):
    #    r"""
    #    Return the second integral homology (mod torsion?) of this variety.

    #    This should always be a lattice isomorphic to `\mathbb{Z}^r` for some `r`.
    #    """
    #    pass

    @abstractmethod
    def curve_class(self, p, q):
        """
        Return the homology class of the invariant curve connecting
        two given fixed points.

        OUTPUT: an error if no such invariant curve exists, otherwise
        an effective element of the group :meth:`H2`.
        """
        pass

    @abstractmethod
    def curve_weight(self, p, q):
        """
        Return the weight of the fixed curve connecting the fixed point ``p``
        to the fixed point ``q``.
        """
        pass

class LocalizedStableMapGKMTarget(LocalizedStableMapTarget):
    """
    A target smooth variety for stable maps which is a GKM manifold.

    INPUTS::

    - ``G`` - a directed graph with edges labeled by pairs ``(w, beta)``
      where ``w`` is the torus-weight along the edge and ``beta`` is the
      homology class of the edge.

    - ``R`` - a Laurent polynomial ring, representing the coordinate ring
      of the torus `T`.
    """
    def __init__(self, G, R, name=None, latex=None):
        self._G = DiGraph(G)
        self._R = R

        self._name = name
        self._latex = latex

        # Infer dimension.
        if not self._G.is_regular():
            raise ValueError("GKM graphs must be k-regular where k = dim")
        self._dim = next(self._G.degree_iterator())

        # Infer normal bundles of edges using GKM condition.
        # This also serves to check the input is a valid GKM manifold.
        self._bundles = {}
        for p, q in self.fixed_curves():
            p_edges = [p1 for _, p1 in self.fixed_curves(p) if p1 != q]
            q_edges = [q1 for _, q1 in self.fixed_curves(q) if q1 != p]
            matching = []
            for p1 in p_edges:
                wt1 = self.curve_weight_cohom(p, p1)
                for j, q1 in enumerate(q_edges):
                    wt2 = self.curve_weight_cohom(q, q1)
                    d, rem = (wt1 - wt2).quo_rem(self.curve_weight_cohom(p, q))
                    if rem.is_zero() and d.is_constant():
                        matching.append((j, Integer(d)))
                        break
            if sorted(list(j for j, _ in matching)) != list(range(self._dim-1)):
                raise ValueError("tangent weights at %s and %s do not satisfy GKM condition" % (p, q))
            self._normal_bundles[p, q] = [(p_edges[i], q_edges[j], d)
                                          for i, (j, d) in enumerate(matching)]

    def __repr__(self):
        if self._name:
            return self._name
        else:
            return self._G

    def _latex_(self):
        if self._latex:
            return self._latex
        else:
            return latex(self._G)

    def dimension(self):
        return self._dim

    def fixed_points(self):
        return self._G.vertices()

    def fixed_curves(self, p=None):
        edges = self._G.edges(vertices=p, labels=False,
                              ignore_direction=True, sort_vertices=False)
        if p is None:
            return edges
        else:
            return [(p1, p2) if p1 == p else (p2, p1) for p1, p2 in edges]

    def has_fixed_curve(self, p, q):
        return self._G.has_edge(p, q) or self._G.has_edge(q, p)

    def _edge_data(self, p, q):
        if self._G.has_edge(p, q):
            return self._G.edge_label(p, q), False
        elif self._G.has_edge(q, p):
            return self._G.edge_label(q, p), True
        else:
            raise ValueError("no edge between %s and %s" % (p, q))

    def curve_class(self, p, q):
        data, _ = self._edge_data(p, q)
        return data[1]

    def is_effective_curve_class(self, beta):
        if beta in ZZ:
            return beta >= 0
        else:
            return all(ni >= 0 for ni in beta)

    def curve_weight(self, p, q, d=1):
        data, flipped = self._edge_data(p, q)
        return (data[0])^(-1/d if flipped else 1/d)

    def curve_weight_cohom(self, p, q, d=1):
        return _weight_log(self.curve_weight(p, q, 1)) / d

    def curve_normal_bundle(self, p, q):
        r"""
        Return the line bundles forming the normal bundle in this
        target variety to the fixed curve connecting ``p`` and ``q``.

        OUTPUT: a list of triples ``(p1, q1, d)`` where each triple
        corresponds to a line bundle `\mathcal{O}(d)` whose fiber at ``p``
        is given by the edge ``(p, p1)`` and whose fiber at ``q`` is given
        by the edge ``(q, q1)``.
        """
        if (p, q) in self._normal_bundles:
            return self._normal_bundles[p, q]
        else:
            return [(p1, q1, d) for (q1, p1, d) in self._normal_bundles[q, p]]

def _weight_log(w):
    es, xs = w.exponents()[0], w.parent().gens()
    if len(xs) == 1:
        return es * xs[0]
    else:
        return sum(e*x for e, x in zip(es, xs))
