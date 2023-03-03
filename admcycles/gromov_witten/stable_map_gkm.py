r"""
Moduli of stable maps

This file implements the moduli of stable maps to a target GKM manifold
`X` with linearizable action of an algebraic torus `(\mathbb{C}^\times)^r`.
Namely:

- the `T`-fixed locus in `X` must consist of isolated fixed points;

- all `T`-invariant curves (necessarily connecting two different fixed points)
are copies of `\mathbb{P}^1`

- at each fixed point `p \in X^T`, the `T`-weights `T_p C_i` form a basis of
`T_p X`, as `C_i` ranges over all `T`-invariant curves containing `p`.

Specifically, `X` must be an instance of :class:`StableMapGKMTarget`.

EXAMPLES::

    sage: StableMapsGKM(X)
"""
from itertools import chain, combinations

from six import add_metaclass

from hodge_integral import hodge_integral

from sage.combinat.integer_vector import integer_vectors_nk_fast_iter
from sage.misc.cachefunc import cached_method, cached_function
from sage.misc.misc_c import prod
from sage.arith.misc import factorial
from sage.structure.unique_representation import UniqueRepresentation
from sage.misc.inherit_comparison import InheritComparisonClasscallMetaclass
from sage.structure.element import parent
from sage.structure.all import coercion_model

from sage.structure.list_clone import ClonableElement
from sage.structure.parent import Parent
from sage.categories.infinite_enumerated_sets import InfiniteEnumeratedSets

from sage.graphs.graph import Graph
from sage.rings.integer_ring import ZZ
from sage.rings.rational_field import QQ

def _powerset(iterable):
    s = list(iterable)
    return chain.from_iterable(combinations(s, r) for r in range(len(s)+1))

@add_metaclass(InheritComparisonClasscallMetaclass)
class StableMapGKM(ClonableElement):
    """
    A :class:`StableMapGKM` is, internally, represented by an undirected graph
    which has a self-loop at each vertex labeled by 3-tuples `(g, S, p)` where:

    - `g` is the genus of the contracted component represented by the vertex;

    - `S` is the set of marked points at the vertex;

    - `p` is the fixed point in the target that the vertex maps to.

    These self-loops, instead of vertex labels, are for the sake of Sage's graph
    isomorphism routines, which can only handle edge labels and not vertex labels.

    Edges other than these self-loops are labeled by the degree of the stable map
    restricted to that curve component.

    EXAMPLES::

        sage: StableMapGKM({1: {1: (1, set(), 0), 2: 2}, 2: {2: (0, {1,2}, 1)}})


    """
    @staticmethod
    def __classcall_private__(cls, G, X, check=True):
        """
        Standardize all inputs and create a stable map with the appropriate
        parent.
        """
        if isinstance(G, cls):
            return G
        return StableMapsGKM(X)(Graph(G), check)

    def __init__(self, parent, G, check=True):
        """
        Initialize this stable map.
        """
        ClonableElement.__init__(self, parent)
        self._G = G
        self._X = parent._X

        self.set_immutable()
        if check:
            self.check()

    def check(self):
        """
        Check that this is a valid stable map.
        """
        if any(not self._G.has_edge(v, v) for v in self._G.vertices()):
            raise ValueError("all vertices must have self-loops specifying (genus, markings, image)")
        if any(self.genus(v) < 0 for v in self.vertices()):
            raise ValueError("all genera must be non-negative integers")
        markings = sum((list(self.marked_points(v)) for v in self.vertices()), [])
        if sorted(markings) != list(range(1, len(markings)+1)):
            raise ValueError("marked points must form the set {1, 2, ..., n}")
        if any(self.image(v) not in self._X.fixed_points() for v in self.vertices()):
            raise ValueError("all vertices must map to fixed points in %s" % self._X)
        if any(not self._X.has_fixed_curve(self.image(v), self.image(w))
               for v, w in self.edges()):
            raise ValueError("all edges must map to fixed curves in %s" % self._X)
        if any(self.edge_degree(v, w) <= 0 for v, w in self.edges()):
            raise ValueError("all edge degrees must be positive")

    def __repr__(self):
        """
        Return a string representation of this stable map.
        """
        return "Element of %s (g=%s, n=%s, beta=%s)" % \
            (self.parent(), self.genus(), self.marked_points(), self.degree())

    def plot(self):
        """
        Return a :class:`Graphics` object representing the stable map as a graph.
        """
        return self._G.plot(edge_labels=True)

    def show(self):
        """
        Show the stable map as a graph.
        """
        self._G.name(new=repr(self._G))
        self._G.show(edge_labels=True)

    def __hash__(self):
        return ( hash(self.parent()) ^
                 hash(self._G.canonical_label(edge_labels=True).copy(immutable=True)) )

    def __eq__(self, other):
        """
        Return true if this stable map is isomorphic to the stable map
        given by ``other``.
        """
        if type(self) != type(other):
            return NotImplemented

        if (self.parent() != other.parent() or
            any(self.image(self.marked_point_to_vertex(i)) !=
                other.image(other.marked_point_to_vertex(i))
                for i in range(1, self.marked_points()+1))):
            return False

        return self._G.is_isomorphic(other._G, edge_labels=True)

    def __copy__(self):
        # Manually copy graph, otherwise res._G is self._G
        res = ClonableElement.__copy__(self)
        res._G = self._G.copy()
        return res

    def genus(self, v=None):
        """
        Return the genus of this stable map.

        If a vertex ``v`` is specified, return the genus of the vertex ``v``.
        """
        if v is None:
            return sum(self.genus(v) for v in self.vertices())
        else:
            return self._G.edge_label(v, v)[0]

    def degree(self):
        """
        Return the curve class of this stable map.
        """
        return sum(self.edge_degree(v1, v2) *
                   self._X.curve_class(self.image(v1), self.image(v2))
                   for v1, v2 in self.edges())

    def edge_degree(self, v, w):
        """
        Return the degree of the edge connecting vertices ``v`` and ``w``
        in this stable map.
        """
        if v == w:
            raise ValueError("use methods such as .genus() to get vertex data")
        return self._G.edge_label(v, w)

    def marked_point_to_vertex(self, i):
        """
        Return the vertex containing the `i`-th marked point.
        """
        return [v for v in self.vertices() if i in self.marked_points(v)][0]

    def marked_points(self, v=None):
        """
        Return the number of marked points in the source of this stable map.

        If a vertex ``v`` is specified, return the set of marked points at the
        vertex ``v``.
        """
        if v is None:
            return sum(len(self.marked_points(v)) for v in self.vertices())
        else:
            return self._G.edge_label(v, v)[1]

    def marked_point_image(self, i):
        """
        Return the image in the target variety of the `i`-th marked point.
        """
        return self.image(self.marked_point_to_vertex(i))

    def image(self, v):
        """
        Return the image of the vertex ``v`` in the target variety.
        """
        return self._G.edge_label(v, v)[2]

    def automorphism_group(self):
        """
        Return the automorphism group of this stable map.
        """
        # TODO: how to implement edge automorphisms?
        raise NotImplementedError

    def automorphism_group_size(self):
        """
        Return the cardinality of the automorphism group of this stable map.
        """
        return ( len(self._G.automorphism_group(edge_labels=True)) *
                 prod(self.edge_degree(v, w) for v, w in self.edges()) )

    def vertices(self, mapping_to=None):
        """
        Return a list of vertices of the graph underlying this stable map.

        If ``mapping_to`` (default: ``None``) is set to a fixed point of
        the target, then return only vertices mapping to this fixed point.
        """
        if mapping_to is None:
            return self._G.vertices()
        else:
            return [v for v in self._G.vertices() if self.image(v) == mapping_to]

    def edges(self, v=None):
        """
        Return a list of edges in the graph underlying this stable map.

        Does not include the self-loops at each vertex recording vertex labels.

        If a vertex ``v`` is specified, return the set of edges incident to the
        vertex ``v``.
        """
        edges = self._G.edges(vertices=v)
        if v is None:
            return [(v1, v2) for v1, v2, _ in edges if v1 != v2]
        else:
            return [(v1, v2) if v1 == v else (v2, v1)
                    for v1, v2, _ in edges if v1 != v2]

    def vertex_weights(self, v):
        """
        Return a list of weights of edges incident to the vertex ``v``.
        """
        return [self._X.curve_weight_cohom(self.image(v), self.image(w),
                                           self.edge_degree(v, w))
                for v, w in self.edges(v)]

    def _rename_marked_points_in_place(self, f):
        """
        Rename the marking ``i`` to ``f(i)``, for all ``i``.

        This is an internal method and will always fail when called externally.
        Users should call :meth:`permute_marked_points` instead.
        """
        self._require_mutable()
        for v in self._G.vertices():
            g, S, p = self._G.edge_label(v, v)
            new_S = set(f(k) for k in S)
            self._G.set_edge_label(v, v, (g, new_S, p))

    def permute_marked_points(self, tau, check=True):
        """
        Return a new :class:`StableMapGKM` which is this stable map but with
        marked points permuted by the permutation ``tau``.
        """
        with self.clone(check=check) as new_sm:
            new_sm._rename_marked_points_in_place(tau)
        return new_sm

    def add_edge(self, v, w, d, check=True):
        """
        Return a new :class:`StableMapGKM` which is this stable map but with
        a new edge of degree ``d`` connecting vertices ``v`` and ``w``.
        """
        with self.clone(check=check) as new_sm:
            new_sm._G.add_edge(v, w, d)
        return new_sm

    def add_vertex_and_edge(self, vdata, w, d, m, check=True):
        r"""
        Return a new :class:`StableMapGKM` which is this stable map but with a
        new vertex ``vdata = (g, S, p)`` and a new edge of degree ``d`` connecting
        the new vertex and ``w``.

        Marked points `\{1, 2, ..., n\}` of this stable map are mapped
        to `\{1, 2, ..., m\} \setminus S` in ascending order.
        """
        S = vdata[1]
        if m - len(S) != self.marked_points():
            raise ValueError("current %s marked points with %s do not give %s marked points" % (self.marked_points(), S, m))
        new_marking = [i for i in range(1, m+1) if i not in S]
        with self.clone(check=check) as new_sm:
            new_sm._rename_marked_points_in_place(lambda k: new_marking[k-1])
            v = new_sm._G.add_vertex()
            new_sm._G.add_edge(v, v, vdata)
            new_sm._G.add_edge(v, w, d)
        return new_sm

    def localization_contribution(self, descendents=None, verbose=False):
        r"""
        Return the localization contribution of this stable map.

        INPUT:

        - ``descendents`` -- a list of pairs `(a, \gamma)`, one for each marked point,
          where the ``i``-th element means to take the descendent `\tau_a(\gamma)` at the
          ``i``-th marked point.

        OUTPUT: a rational function, in the fraction field of the coordinate
        ring of the torus acting on the target variety.
        """
        K = self._X._R.change_ring(QQ).fraction_field()
        result = K.one()

        def output(msg, f=None):
            if verbose:
                if f != None:
                    print("%s: %s" % (msg, f))
                else:
                    print("%s" % msg)
            return f

        if descendents is None:
            descendents = [(0, lambda f: self._X._R.one())] * self.marked_points()

        # Contribution of map deformations/obstructions from edges.
        for v, w in self.edges():
            output("Map contributions from edge (%s, %s)" % (v, w))
            p, q = self.image(v), self.image(w)
            d = self.edge_degree(v, w)
            we = self._X.curve_weight_cohom(p, q, d)
            result *= output(" Tangent bundle", (-1)**d / (factorial(d))**2 / we**(2*d))

            for p1, _, a in self._X.curve_normal_bundle(p, q):
                w1 = self._X.curve_weight_cohom(p, p1)
                if a >= 0:
                    result *= output(" Normal line %s" % p1,
                                     1 / prod(w1 - j*we for j in range(d*a + 1)))
                else:
                    result *= output(" Normal line %s" % p1,
                                     prod(w1 + j*we for j in range(1, -d*a)))

        # Contribution of map deformations/obstructions from vertices.
        for v in self.vertices():
            output("Map contributions from vertex %s" % v)
            Ev = self._X.fixed_curves(self.image(v))
            val = len(self.edges(v))
            result *= output(" Tangent normalization",
                             prod(self._X.curve_weight_cohom(p, q)**val for p, q in Ev))

        # Contribution of cohomology insertions (part of descendents).
        result *= output("Insertions", prod(f(self.marked_point_image(i+1))
                                            for i, (_, f) in enumerate(descendents)))

        # Contribution of deformations/obstructions of the source curve.
        descendent_numbers = [ai for ai, _ in descendents]
        for v in self.vertices():
            output("Source curve contributions from vertex %s" % v)
            v_weights = self.vertex_weights(v)
            v_target_weights = self._X.tangent_space_cohom(self.image(v))
            g = self.genus(v)
            n_edges = len(v_weights)
            v_descendents = [ai for i, ai in enumerate(descendent_numbers) if i + 1 in self.marked_points(v)]
            n_target_edges = len(v_target_weights)
            n = n_edges + len(self.marked_points(v))
            dim = 3*g - 3 + n
            if g == 0 and n == 1:
                result *= output(" Unstable vertex (g=0, n=1)", v_weights[0] / prod(v_target_weights))
            elif g == 0 and n_edges == 1 and n == 2:
                result *= output(" Unstable vertex (g=0, n=1, marking=1)",
                                 (-v_weights[0])**v_descendents[0] / prod(v_target_weights))
            elif g == 0 and n_edges == 2 and n == 2:
                result *= output(" Unstable vertex (g=0, n=2, marking=0)",
                                 1 / (v_weights[0] + v_weights[1])) / prod(v_target_weights)
            else:
                if sum(v_descendents) > dim:
                    return K.zero()
                integral_term = K.zero()
                for iv in integer_vectors_nk_fast_iter(dim - sum(v_descendents), n_target_edges + n_edges):
                    if any(li > g for li in iv[:n_target_edges]):
                        continue
                    integral_term += output(" Hodge integral (g=%s, n=%s)" % (g, n),
                                     hodge_integral(g, iv[:n_target_edges], v_descendents + iv[n_target_edges:]) *
                                     prod((-1)**(iv[i]) * w**(g - iv[i] - 1) for i, w in enumerate(v_target_weights)) *
                                     prod(w**(-iv[n_target_edges + i] - 1) for i, w in enumerate(v_weights)))
                result *= integral_term

        return self._X._R.fraction_field()(result / self.automorphism_group_size())

class StableMapGKMK(StableMapGKM):
    r"""
    A K-theoretic stable map.

    Edges are now labeled by pairs ``(d, k)`` where `d` is the degree of
    the stable map restricted to the edge, and `k \in \{0, 1, \ldots, d-1\}`
    is a choice of twisted sector for the `\mathbb{Z}/d`-stabilizer of the edge.
    """
    def check(self):
        """
        Check that this is a valid stable map.
        """
        StableMapGKM.check(self)
        if not all(0 <= self.edge_sector(v, w) < self.edge_degree(v, w)
                   for v, w in self.edges()):
            raise ValueError("edge sectors must lie in {0, 1, ..., deg-1}")

    def edge_degree(self, v, w):
        """
        Return the degree of the edge connecting vertices ``v`` and ``w``
        in this stable map.
        """
        return StableMapGKM.edge_degree(self, v, w)[0]

    def edge_sector(self, v, w):
        """
        Return the sector of the edge connecting vertices ``v`` and ``w``
        in this stable map.
        """
        return StableMapGKM.edge_degree(self, v, w)[1]

    def automorphism_group_size(self):
        r"""
        Return the cardinality of the automorphism group of this stable map.

        The usual `\mathbb{Z}/d` automorphisms for an edge of degree `d`` are
        not part of the automorphism group, because edges are labeled by sector.
        """
        return len(self._G.automorphism_group(edge_labels=True))

class StableMapsGKM(UniqueRepresentation, Parent):
    r"""
    Stable maps to a target ``X`` with torus action.

    INPUT:

    - ``X`` -- an instance of :class:`StableMapGKMTarget`.
    """
    Element = StableMapGKM

    def __init__(self, X):
        Parent.__init__(self, category=InfiniteEnumeratedSets())
        self._X = X

    def __repr__(self):
        return "Stable maps to %s" % self._X

    def _latex_(self):
        return "\\overline{\\mathcal{M}}_{*,*}(%s)" % self._X._latex_()

    def __hash__(self):
        return hash(self._X) ^ hash("StableMapsGKM")

    @cached_method
    def fixed_loci(self, g, n, beta):
        """
        Return a set of all torus-fixed stable maps in this moduli of genus
        ``g``, class ``beta``, and ``n`` marked points.
        """
        res = set()
        if g < 0 or n < 0 or not self._X.is_effective_curve_class(beta):
            return res
        elif beta.is_zero():
            # Must be a single vertex with no edges
            for p in self._X.fixed_points():
                res.add(StableMapGKM({1: {1: (g, set(range(1,n+1)), p)}},
                                     self._X, check=False))
        else:
            for (p, q) in self._X.fixed_curves():
                d, gamma = 1, beta - self._X.curve_class(p, q)
                while self._X.is_effective_curve_class(gamma):
                    # Add a new edge to a smaller graph without adding a new vertex
                    for sm in self.fixed_loci(g-1, n, gamma):
                        for vp in sm.vertices(mapping_to=p):
                            for vq in sm.vertices(mapping_to=q):
                                res.add(sm.add_edge(vp, vq, d, check=False))
                    # Add a new edge to a smaller graph connected to a new vertex w
                    for wg in range(g+1):
                        for wS in _powerset(range(1, n+1)):
                            for sm in self.fixed_loci(g - wg, n - len(wS), gamma):
                                for (pp, qq) in [(p, q), (q, p)]:
                                    for vqq in sm.vertices(mapping_to=qq): # w maps to pp
                                        res.add(sm.add_vertex_and_edge((wg, set(wS), pp), vqq, d, n, check=False))
                    d, gamma = d+1, gamma - self._X.curve_class(p, q)
        return res

    def integrate(self, g, n, beta, descendents, verbose=False):
        r"""
        Return the integral of ``integrand`` over the component of this
        moduli of genus ``g``, class ``beta``, and ``n`` marked points.

        At some point in the future we want to integrate over more general classes.

        INPUT:

        - ``descendents`` -- a list of pairs `(a, \gamma)`, one for each marked point,
          where the ``i``-th element means to take the descendent `\tau_a(\gamma)` at the
          ``i``-th marked point.

        EXAMPLES::

          sage: from admcycles.gromov_witten.stable_map_gkm import StableMapGKM
          sage: from admcycles.gromov_witten.stable_map_gkm_target import StableMapGKM
          sage:


        """
        result = 0
        for sm in self.fixed_loci(g, n, beta):
            if verbose:
                sm.show()
            result += sm.localization_contribution(descendents, verbose=verbose)
        return result
