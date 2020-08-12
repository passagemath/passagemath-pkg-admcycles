import itertools
import colorsys

from collections import defaultdict

from sage.misc.cachefunc import cached_function

from sage.all import Graph, DiGraph, gap, libgap, PermutationGroup
from sage.structure.sage_object import SageObject

from .stable_graph import StableGraph
stgraph = StableGraph


class UnlabelledStableGraph(SageObject):
    r"""
    Unlabelled Stable graph.

    An unlabelled stable graph is a graph (with allowed loops and multiple
    edges) that has "genus" and "leg" decorations at its vertices. It is
    represented as a sage Graph with edge multiplicity encoded in edge labels,
    a list of genera of its vertices and a list of number of markings at each
    vertex.

    INPUT:

    - ``data`` -- graph data passed to the Graph constructor.

    - ``genera`` -- list; List of genera of the vertices of length m.

    - ``markings`` -- list; List of length m, where the ith entry is the number
      of markings attached to vertex i.

    - ``immutable`` -- boolean (default: ``False``); whether this stable
      graph should be immutable.


    EXAMPLES::

    We create a stable graph with two vertices of genera 3,5 joined by an edge
    with a self-loop at the genus 3 vertex and a leg at the genus 5 vertex::

        sage: UnlabelledStableGraph([(0,1,1),(0,0,1)], [3,5], [0,1])
        [(0, 0, 1), (0, 1, 1)] [3, 5] [0, 1]
    """
    __slots__ = ['_graph', '_genera', '_num_markings', '_markings',
                 '_automorphism_group_cache', '_marked_sgs_cache',
                 '_hash', '_immutable']

    def __init__(self, data, genera=None, markings=None, immutable=False):
        graph = Graph(data, loops=True, multiedges=False,
                      weighted=True, immutable=immutable)

        if genera is None:
            genera = [0]*graph.num_verts()
        if markings is None:
            markings = [0]*graph.num_verts()
        self._graph = graph
        self._genera = genera
        self._markings = markings
        self._immutable = bool(immutable)
        self._automorphism_group_cache = None
        self._marked_sgs_cache = None
        self._hash = None

    def __repr__(self):
        return f'{self._graph.edges()} {self._genera} {self._markings}'

    def __eq__(self, other):
        if type(self) is not type(other):
            return False
        return self._graph == other._graph and \
            self._genera == other._genera and \
            self._markings == other._markings

    def __ne__(self, other):
        return not (self == other)

    def __hash__(self):
        if not self.is_immutable():
            raise TypeError("mutable stable graph are not hashable")
        if self._hash is None:
            self._hash = hash((self._graph,
                               tuple(self._genera),
                               tuple(self._markings)))
        return self._hash

    def copy(self, immutable=None):
        if immutable is None:
            immutable = self.is_immutable()
        if not self.is_immutable() and not immutable:
            return self
        sg = UnlabelledStableGraph.__new__(UnlabelledStableGraph)
        sg._graph = self._graph.copy(immutable=immutable)
        sg._genera = self._genera[:]
        sg._markings = self._markings[:]
        sg._immutable = immutable
        sg._automorphism_group_cache = None
        sg._marked_sgs_cache = None
        sg._hash = None
        return sg

    def to_stgraph(self, markings):
        r"""
        Return a StableGraph corresponding to this UnlabelledStableGraph with
        the given markings mapping.

        INPUT:

        - ``markings`` -- list; List of vertices of n, where the ith entry is
        the vertex to which the ith marking is attached.

        EXAMPLES:

        sage: usg = UnlabelledStableGraph([(0,1,1),(0,0,1)], [3,5], [0,1])
        sage: markings = [1]
        sage: usg.to_stgraph(markings)
        [3, 5] [[2, 3, 4], [1, 5]] [(2, 3), (4, 5)]
        """
        legs, legs_edges = self.legs(markings)
        stg = stgraph(self._genera, legs, legs_edges)
        return stg

    def from_stgraph(Gr, immutable=False):
        r"""
        Return an UnlabelledStableGraph and a mapping of markings corresponding
        to the StableGraph.

        EXAMPLES:

        sage: usg = UnlabelledStableGraph([(0,1,1),(0,0,1)], [3,5], [0,1])
        sage: markings = [1]
        sage: sg = usg.to_stgraph(markings)
        sage: (usg2, markings2), legs_mapping = UnlabelledStableGraph.from_stgraph(sg)
        sage: usg == usg2
        True
        sage: markings == markings2
        True
        sage: all(i == j for i, j in legs_mapping.items())
        True
        """
        num_verts = Gr.num_verts()
        num_legs = Gr.num_legs()

        genera = Gr.genera()
        legs = Gr.legs()
        edges = Gr.edges()
        list_markings = Gr.list_markings()
        num_markings = len(list_markings)
        inv_legs = [None]*(num_legs+1)
        u_markings = [0]*num_verts
        for v, l in enumerate(legs):
            for i in l:
                inv_legs[i] = v
                if i <= num_markings:
                    u_markings[v] += 1
        markings = inv_legs[1:num_markings+1]
        l_edges = defaultdict(list)
        for i, j in edges:
            u, v = inv_legs[i], inv_legs[j]
            if u > v:
                i, j = j, i
                u, v = v, u
            e = (u, v)
            l_edges[e].append((i, j))
        sorted_edges = sorted(l_edges.items())
        legs_mapping = {i: i for i in range(1, num_markings+1)}
        k = num_markings+1
        u_edges = []
        for e, l in sorted_edges:
            u_edges.append((*e, len(l)))
            for i, j in l:
                legs_mapping[i] = k
                legs_mapping[j] = k+1
                k += 2
        sg = UnlabelledStableGraph([list(range(num_verts)), u_edges],
                                   genera,
                                   u_markings,
                                   immutable=immutable)
        return (sg, markings), legs_mapping

    def g(self):
        r"""
        Return the genus of this graph.
        """
        return sum(self._genera) + self.num_edges() - self.num_verts() + 1

    def n(self):
        r"""
        Return the number of markings of this graph.
        """
        return self.num_markings()

    def r(self):
        r"""
        Return the number of edges of this graph.
        """
        return self.num_edges()

    def num_verts(self):
        return self._graph.num_verts()

    def num_markings(self):
        return sum(self._markings)

    def num_edges(self):
        return sum(self._graph.edge_labels())

    def marked_vertices(self):
        return [v for v in range(self.num_verts()) if self._markings[v]]

    def is_immutable(self):
        return self._immutable

    def set_immutable(self):
        if self.is_immutable():
            return
        self._immutable = True
        self._graph = self._graph.copy(immutable=True)

    def _vertex_features(self, v):
        markings = self._markings[v]
        genus = self._genera[v]
        loops = 0
        edges = 0
        for w1, w2, m in self._graph.edges_incident(v):
            if w1 == w2:
                loops += m
            else:
                edges += m
        return (markings, genus, loops, edges)

    def _vertex_partition(self):
        features = [self._vertex_features(v) for v in range(self.num_verts())]
        vertex_partition = defaultdict(list)
        for v, f in enumerate(features):
            vertex_partition[f].append(v)
        vertex_data = sorted(vertex_partition)
        partition = [vertex_partition[k] for k in vertex_data]
        return partition

    def automorphism_group(self):
        if self.is_immutable() and self._automorphism_group_cache is not None:
            return self._automorphism_group_cache
        partition = self._vertex_partition()
        group = self._graph.automorphism_group(partition=partition,
                                               edge_labels=True)
        if self.is_immutable():
            self._automorphism_group_cache = group
        return group

    def marked_sgs(self):
        r"""
        Return the stabilizer chain of the automorphism group along the marked
        vertices.
        """
        if self.is_immutable() and self._marked_sgs_cache is not None:
            return self._marked_sgs_cache
        group = self.automorphism_group()
        sgs = partial_stabilizer_chain(group, self.marked_vertices())
        if self.is_immutable():
            self._marked_sgs_cache = sgs
        return sgs

    def generate_canonical_markings(self):
        r"""
        Generate all canonical markings for this UnlabelledStableGraph.
        """
        n = self.num_markings()
        marked_vertices = self.marked_vertices()
        if not is_group_trivial(self.automorphism_group()):
            sgs = self.marked_sgs()
            orbits = {v: [p(v) for p in transversals[1:]]
                      for v, transversals in zip(marked_vertices, sgs)}
        else:
            orbits = {v: [] for v in marked_vertices}
        markings_list = []
        curr_markings = [None]*n
        min_marking = [-1]*self.num_verts()

        def aux(i):
            if i == len(marked_vertices):
                markings_list.append(curr_markings[:])
                return
            v = marked_vertices[i]
            remaining = [j for j in range(n)
                         if curr_markings[j] is None and j > min_marking[v]]
            for m in itertools.combinations(remaining, self._markings[v]):
                for j in m:
                    curr_markings[j] = v
                for w in orbits[v]:
                    min_marking[w] = m[0]
                aux(i+1)
                for j in m:
                    curr_markings[j] = None
        aux(0)
        return markings_list

    def canonical_marking_representative(self, markings,
                                         check=False, certificate=False):
        marked_vertices = self.marked_vertices()
        min_marking = [-1]*self.num_verts()
        for i, v in enumerate(markings):
            if min_marking[v] == -1:
                min_marking[v] = i
        group = self.automorphism_group()
        perm = group.one()
        sgs = self.marked_sgs()
        for i, v in enumerate(marked_vertices):
            transversals = sgs[i]
            p = min(transversals, key=lambda p: min_marking[(p*perm)(v)])
            if check and p != group.one():
                return False
            perm = p*perm
        if check:
            return True
        inv_perm = ~perm
        canonical_markings = [inv_perm(v) for v in markings]
        if certificate:
            return canonical_markings, perm
        return canonical_markings

    def _canonical_label(self):
        partition = self._vertex_partition()

        output = self._graph.canonical_label(partition=partition,
                                             edge_labels=True,
                                             certificate=True)
        return output

    def set_canonical_label(self, certificate=False):
        if self.is_immutable():
            raise ValueError("the graph must be mutable")

        new_graph, relabel = self._canonical_label()

        new_markings = [None]*self.num_verts()
        new_genera = [None]*self.num_verts()

        for v, (m, g) in enumerate(zip(self._markings, self._genera)):
            new_markings[relabel[v]] = m
            new_genera[relabel[v]] = g

        self._graph = new_graph
        self._genera = new_genera
        self._markings = new_markings

        if certificate:
            return relabel

    def relabel(self, perm, inplace=False, immutable=None):
        if self.is_immutable() and inplace:
            raise ValueError("the graph must be mutable if inplace")

        graph = self._graph.relabel(inplace=inplace, immutable=immutable)

        genera = [None]*self.num_verts()
        markings = [None]*self.num_verts()
        for v, (m, g) in enumerate(zip(self._markings, self._genera)):
            w = perm.get(v, v)
            markings[w] = m
            genera[w] = g

        if inplace:
            self._genera = genera
            self._markings = markings
        else:
            return UnlabelledStableGraph(graph, genera, markings, immutable)

    def show(self, coloring=None):
        graph = self._graph.copy(immutable=False)

        def vertex_name(v):
            return f'{v}({self._genera[v]},{self._markings[v]})'

        def leg_name(i):
            return f'l({i})'

        vertices = [vertex_name(v) for v in range(self.num_verts())]
        graph.relabel(vertex_name)
        if coloring is None:
            coloring = [vertices]
        else:
            coloring = [[vertex_name(v) for v in vl] for vl in coloring]
        colors = {colorsys.hsv_to_rgb(c/len(coloring), 1, 1): vl
                  for c, vl in enumerate(coloring)}
        graph.show(edge_labels=True, vertex_colors=colors)

    def edge_multiplicity(self, u, v):
        try:
            return self._graph.edge_label(u, v)
        except LookupError:
            return 0

    def neighbor_iterator(self, v):
        return self._graph.neighbor_iterator(v)

    def neighbor_iterator_with_multiplicity(self, v):
        for w1, w2, m in self._graph.edges_incident(v):
            yield (w2 if w1 == v else w1), m

    def valence(self, v):
        valence = self._markings[v]
        valence += 2*self._genera[v]
        for w, m in self.neighbor_iterator_with_multiplicity(v):
            if w == v:
                valence += 2*m
            else:
                valence += m
        return valence

    def is_stable(self):
        return all(self.valence(v) >= 3 for v in range(self.num_verts()))

    def contract_edge(self, e, certificate=False):
        if self.is_immutable():
            raise ValueError("the graph is not mutable; use a copy instead")
        u, v = e
        if u == v:
            m = self.edge_multiplicity(u, v)
            if m == 1:
                self._graph.delete_edge(e)
            else:
                self._graph.set_edge_label(u, v, m-1)
            self._genera[u] += 1
            if certificate:
                return {w: w for w in range(self.num_verts())}
        else:
            if u > v:
                u, v = v, u
            multiplicity = [0]*(self.num_verts())
            for w, m in self.neighbor_iterator_with_multiplicity(u):
                if w == v:
                    w = u
                multiplicity[w] += m
            for w, m in self.neighbor_iterator_with_multiplicity(v):
                if w == u:
                    continue
                if w == v:
                    w = u
                multiplicity[w] += m
            multiplicity[u] -= 1
            self._graph.delete_vertices((u, v))
            self._graph.add_vertex(u)
            for w, m in enumerate(multiplicity):
                if m == 0 or w == v:
                    continue
                self._graph.add_edge((u, w, m))
            self._markings[u] += self._markings[v]
            self._markings.pop(v)
            self._genera[u] += self._genera[v]
            self._genera.pop(v)
            relabel = {w: w if w < v else (w-1 if w > v else u)
                       for w in range(self.num_verts()+1)}
            self._graph.relabel()
            if certificate:
                return relabel

    def halfedges_partitions(self, v, canonical=True):
        markings = self._markings[v]
        genus = self._genera[v]
        loops = self.edge_multiplicity(v, v)
        edges = [(w, m) for w, m in self.neighbor_iterator_with_multiplicity(v)
                 if w != v]

        nv = markings + 2*genus + 2*loops + sum(m for v, m in edges)
        if nv <= 3:
            return []

        partitions = []

        def make_partition(edges0, markings0, genus0, loops0, links):
            nv0 = markings0 + 2*genus0 + 2*loops0 + links + sum(edges0)
            nv1 = nv - nv0 + 2
            if nv0 <= 2 or nv1 <= 2:
                return

            markings1 = markings - markings0
            genus1 = genus - genus0
            loops1 = loops - loops0 - links + 1
            edges0 = [(w, m0) for (w, m), m0 in zip(edges, edges0)]
            edges1 = [(w, m-m0) for (w, m), (_, m0) in zip(edges, edges0)]

            partitions.append(((markings0, markings1),
                               (genus0, genus1),
                               (loops0, loops1),
                               links,
                               (edges0, edges1)))

        if canonical:
            group = self.automorphism_group()
            one = group.one()
            support = [e[0] for e in edges]
            isupport = {v: i for i, v in enumerate(support)}
            if not is_group_trivial(group):
                sgs = partial_stabilizer_chain(group.stabilizer(v), support)
            else:
                sgs = None
        else:
            group = None
            one = None
            support = None
            isupport = None
            sgs = None
        max_part = [e[1] for e in edges]
        for edges0 in generate_canonical_vertex(sgs, one, support, max_part):
            edges0_complement = tuple((m-m0)
                                      for m, m0 in zip(max_part, edges0))
            edges0_complement = canonical_vector_representative(
                sgs, one, support, isupport, edges0_complement)
            if edges0 < edges0_complement:
                continue
            for markings0 in range(markings+1):
                for genus0 in range(genus+1):
                    for loops0 in range(loops+1):
                        for links in range(loops-loops0+1):
                            partition = (edges0,
                                         markings0,
                                         genus0,
                                         loops0,
                                         links+1)
                            complement = (edges0_complement,
                                          markings-markings0,
                                          genus-genus0,
                                          loops-loops0-links,
                                          links+1)
                            if partition >= complement:
                                make_partition(*partition)
        return partitions

    def canonical_degenerations(self):
        features = [self._vertex_features(v) for v in range(self.num_verts())]
        max_feature = max(features)
        v = features.index(max_feature)
        snd_feature = max((f for w, f in enumerate(features) if w != v),
                          default=(-1, -1, -1, -1))
        if snd_feature == max_feature:
            return []

        degenerations = []

        if self._genera[v]:
            new_feature = (max_feature[0],
                           max_feature[1]-1,
                           max_feature[2]+1,
                           *max_feature[3:])

            if new_feature >= snd_feature:
                sg = self.copy(immutable=False)
                sg.degenerate_nonsep(v)
                relabel = sg.set_canonical_label(certificate=True)
                sg.set_immutable()

                group = sg.automorphism_group()
                new_vert = relabel[v]
                max_vert = sg.num_verts()-1
                p = group.representative_action(new_vert, max_vert)
                if p(new_vert) == max_vert:
                    degenerations.append(sg)

        partitions = self.halfedges_partitions(v)
        for markings, genus, loops, links, edges in partitions:
            f0 = (markings[0], genus[0], loops[0],
                  links+sum(m for w, m in edges[0]))
            f1 = (markings[1], genus[1], loops[1],
                  links+sum(m for w, m in edges[1]))
            if max(f0, f1) < snd_feature:
                continue
            if f0 > f1:
                if loops[0] > 0:
                    continue
                if any(f1 < features[w] for w, m in edges[0] if m):
                    continue
            if f0 < f1:
                if loops[1] > 0:
                    continue
                if any(f0 < features[w] for w, m in edges[1] if m):
                    continue

            sg = self.copy(immutable=False)
            sg.degenerate_sep(v, markings, genus, loops, links, edges)
            new_vert = self.num_verts()
            relabel = sg.set_canonical_label(certificate=True)
            sg.set_immutable()
            group = sg.automorphism_group()

            new_edge = (relabel[v], relabel[new_vert])
            max_edge = (max(w for w in sg.neighbor_iterator(new_vert)),
                        new_vert)
            if max_edge[0] == max_edge[1]:
                continue

            orbit = sg.edge_orbit(new_edge)
            if max_edge not in orbit:
                continue

            degenerations.append(sg)

        return degenerations

    def pseudo_canonical_degenerations(self):
        features = [self._vertex_features(v) for v in range(self.num_verts())]
        max_feature = max(features)
        v = features.index(max_feature)
        snd_feature = max((f for w, f in enumerate(features) if w != v),
                          default=(-1, -1, -1, -1))
        if snd_feature == max_feature:
            return []

        degenerations = set()

        if self._genera[v]:
            new_feature = (max_feature[0],
                           max_feature[1]-1,
                           max_feature[2]+1,
                           *max_feature[3:])
            if new_feature >= snd_feature:
                sg = self.copy(immutable=False)
                sg.degenerate_nonsep(v)
                sg.set_canonical_label()
                sg.set_immutable()
                degenerations.add(sg)

        partitions = self.halfedges_partitions(v, canonical=False)
        for markings, genus, loops, links, edges in partitions:
            f0 = (markings[0], genus[0], loops[0],
                  links+sum(m for w, m in edges[0]))
            f1 = (markings[1], genus[1], loops[1],
                  links+sum(m for w, m in edges[1]))
            if max(f0, f1) < snd_feature:
                continue
            if f0 > f1:
                if loops[0] > 0:
                    continue
                if any(f1 < features[w] for w, m in edges[0] if m):
                    continue
            if f0 < f1:
                if loops[1] > 0:
                    continue
                if any(f0 < features[w] for w, m in edges[1] if m):
                    continue
            sg = self.copy(immutable=False)
            sg.degenerate_sep(v, markings, genus, loops, links, edges)
            sg.set_canonical_label()
            sg.set_immutable()
            degenerations.add(sg)

        return degenerations

    def degenerate_sep(self, v, markings, genus, loops, links, edges):
        if self.is_immutable():
            raise ValueError("the graph is not mutable; use a copy instead")
        new_vert = self.num_verts()
        self._graph.delete_vertex(v)
        self._graph.add_edge((v, new_vert, links))
        if loops[0]:
            self._graph.add_edge((v, v, loops[0]))
        if loops[1]:
            self._graph.add_edge((new_vert, new_vert, loops[1]))
        self._graph.add_edges((v, w, m) for w, m in edges[0] if m)
        self._graph.add_edges((new_vert, w, m) for w, m in edges[1] if m)
        self._genera[v] = genus[0]
        self._genera.append(genus[1])
        self._markings[v] = markings[0]
        self._markings.append(markings[1])

    def degenerate_nonsep(self, v):
        if self.is_immutable():
            raise ValueError("the graph is not mutable; use a copy instead")

        self._genera[v] -= 1
        loops = self.edge_multiplicity(v, v)
        if loops:
            self._graph.set_edge_label(v, v, loops+1)
        else:
            self._graph.add_edge((v, v, 1))

    def degenerations_vertex(self, v):
        degenerations = defaultdict(list)

        if self._genera[v]:
            sg = self.copy(immutable=False)
            sg.degenerate_nonsep(v)
            relabel = sg.set_canonical_label(certificate=True)
            sg.set_immutable()
            degenerations[sg].append((relabel, v))

        for partition in self.halfedges_partitions(v):
            sg = self.copy(immutable=False)
            sg.degenerate_sep(v, *partition)
            relabel = sg.set_canonical_label(certificate=True)
            sg.set_immutable()
            degenerations[sg].append((relabel, v))

        return degenerations

    def degenerations(self):
        group = self.automorphism_group()
        if is_group_trivial(group):
            representatives = list(range(self.num_verts()))
        else:
            representatives = group._libgap_().Orbits(
                libgap.eval(group._domain_gap())).sage()
            representatives = [group._domain_from_gap[orbit[0]]
                               for orbit in representatives]
        degenerations = defaultdict(list)
        for v in representatives:
            sgl = self.degenerations_vertex(v)
            for sg, l in sgl.items():
                degenerations[sg].extend(l)
        return degenerations

    def legs(self, markings=None):
        n = self.num_markings()
        edges = sorted(self._graph.edges())
        legs = [[] for _ in range(self.num_verts())]
        legs_edges = []
        if markings is None:
            k = 1
            for v, m in enumerate(self._markings):
                legs[v].extend(range(k, k+m))
                k += m
        else:
            for i, v in enumerate(markings):
                legs[v].append(i+1)
        k = n+1
        for u, v, m in edges:
            legs[u].extend(range(k, k+2*m, 2))
            legs[v].extend(range(k+1, k+2*m, 2))
            legs_edges.extend((i, i+1) for i in range(k, k+2*m, 2))
            k += 2*m
        return legs, legs_edges

    def leg_projection(self, proj):
        edges = sorted(self._graph.edges())
        num_edges = len(edges)
        num_markings = self.num_markings()
        proj_edges = []
        legs = [[] for _ in range(num_edges)]
        k = self.num_markings()+1
        for i, (u, v, m) in enumerate(edges):
            p_u, p_v = proj[u], proj[v]
            if p_u > p_v:
                p_u, p_v = p_v, p_u
                legs[i].extend(k+i-1 if i & 1 else k+i+1 for i in range(2*m))
            else:
                legs[i].extend(range(k, k+2*m))
            k += 2*m
            proj_edges.append((p_u, p_v))
        p = sorted(range(num_edges), key=lambda i: proj_edges[i])
        proj_legs = {i: i for i in range(1, num_markings+1)}
        k = self.num_markings()+1
        for i in p:
            for j, l in enumerate(legs[i]):
                proj_legs[l] = k+j
            k += len(legs[i])
        return proj_legs

    def morphisms(self, sg_cache=None):
        edges = sorted(self._graph.edges())
        morphisms = []
        contractions = self.marked_contractions(sg_cache)
        offsets = []
        k = self.num_markings()+1
        for _, _, m in edges:
            offsets.append(k)
            k += 2*m
        for markings, markings_contractions in contractions:
            markings_morphisms = []
            for sg, sg_markings, e, p in markings_contractions:
                edge_index = edges.index(e)
                m = e[2]
                legs_ofs = offsets[edge_index]
                leg_proj = self.leg_projection(p)
                i0 = leg_proj[legs_ofs]-1
                morphism = [None]*len(leg_proj)
                for i, j in leg_proj.items():
                    morphism[j-1] = i
                for i in range(m):
                    new_morphism = morphism[:i0+2*i]
                    new_morphism += morphism[i0+2*i+2:]
                    new_morphism = tuple(new_morphism)
                    markings_morphisms.append((sg,
                                               sg_markings,
                                               new_morphism))
            morphisms.append((markings, markings_morphisms))
        return morphisms

    def marked_contractions(self, sg_cache=None):
        markings_list = self.generate_canonical_markings()
        marked_contractions = []
        contractions = self.contractions(sg_cache)
        for markings in markings_list:
            markings_contractions = []
            for sg, e, p in contractions:
                sg_markings = [p[v] for v in markings]
                sg_markings, p_m = sg.canonical_marking_representative(
                    sg_markings, certificate=True)
                p = {v: p_m(pv) for v, pv in p.items()}
                markings_contractions.append((sg, sg_markings, e, p))
            marked_contractions.append((markings, markings_contractions))
        return marked_contractions

    def contractions(self, sg_cache=None):
        contractions = []
        num_verts = self.num_verts()
        orbits = self.edges_orbits()
        for orbit, m in orbits:
            e = orbit[0][0]
            sg = self.copy(immutable=False)
            p = sg.contract_edge(e, certificate=True)
            relabel = sg.set_canonical_label(certificate=True)
            sg.set_immutable()
            if sg_cache is not None:
                sg = sg_cache[0][sg_cache[1][sg]]
            p = {v: relabel[p[v]]
                 for v in range(num_verts)}
            contractions.append((sg, (*e, m), p))
            for ge, g in orbit[1:]:
                g = g.dict()
                g_p = {gv: p[v] for v, gv in g.items()}
                contractions.append((sg, (*ge, m), g_p))
        return contractions

    def edges_orbits(self):
        edges = [e[:2] for e in self._graph.edges()]
        group = self.automorphism_group()
        gens = group.gens()
        neighbours = defaultdict(dict)
        for g in gens:
            for e in edges:
                u, v = e
                gu, gv = g(u), g(v)
                if gu > gv:
                    gu, gv = gv, gu
                ge = (gu, gv)
                neighbours[e][ge] = g
        orbits = []
        visited = defaultdict(lambda: False)
        for u, v, m in self._graph.edges():
            e = (u, v)
            if visited[e]:
                continue
            visited[e] = True
            orbit = []
            q = [(e, group.one())]
            while q:
                (e1, g1) = q.pop()
                orbit.append((e1, g1))
                for e2, g2 in neighbours[e1].items():
                    if visited[e2]:
                        continue
                    visited[e2] = True
                    q.append((e2, g1*g2))
            orbits.append((orbit, m))
        return orbits

    def edge_orbit(self, edge):
        u, v = edge
        if u > v:
            u, v = v, u
            edge = (u, v)
        edges = [e[:2] for e in self._graph.edges()]
        group = self.automorphism_group()
        gens = group.gens()
        neighbours = defaultdict(set)
        for g in gens:
            for e in edges:
                u, v = e
                gu, gv = g(u), g(v)
                if gu > gv:
                    gu, gv = gv, gu
                ge = (gu, gv)
                neighbours[e].add(ge)
        visited = defaultdict(lambda: False)
        visited[edge] = True
        orbit = []
        q = [edge]
        while q:
            e1 = q.pop()
            orbit.append(e1)
            for e2 in neighbours[e1]:
                if visited[e2]:
                    continue
                visited[e2] = True
                q.append(e2)
        return orbit


def list_strata(g, n, r):
    r"""
    EXAMPLES::

    sage: graphs = list_strata(2,2,5)
    sage: len(graphs)
    10

    TESTS::

    sage: graphs = degeneration_graph(3,2,8) #long time
    sage: len(graphs) #long time
    66
    """
    sg0 = trivgraph(g, n, True)
    sgl = [sg0]
    for i in range(r):
        degenerations_set = set()
        for sg in sgl:
            degenerations = sg.pseudo_canonical_degenerations()
            degenerations_set.update(degenerations)
        sgl = list(degenerations_set)
    stgraphs = []
    for sg in sgl:
        for markings in sg.generate_canonical_markings():
            stgraphs.append(sg.to_stgraph(markings))
    return stgraphs


@cached_function
def degeneration_graph(g, n, rmax=None):
    r"""
    EXAMPLES::

    sage: deglist, invlist = degeneration_graph(2,2)
    sage: [len(l) for l in deglist]
    [1, 4, 13, 24, 23, 10]
    sage: all(len(sg[2]) == r for r, l in enumerate(deglist) for sg in l)
    True

    TESTS::

    sage: deglist, invlist = degeneration_graph(3,2) #long time
    sage: [len(l) for l in deglist] #long time
    [1, 6, 27, 91, 216, 350, 370, 228, 66]
    sage: all(len(sg[2]) == r for r, l in enumerate(deglist) for sg in l) #long time
    True
    """
    if rmax is None or rmax > 3*g + n - 3:
        rmax = 3*g + n - 3
    try:
        deglist, invlist = degeneration_graph.cached(g, n)
        r0 = 3*g - 3 + n
    except KeyError:
        for r0 in range(3*g - 3 + n, -2, -1):
            try:
                graphs, invlist = degeneration_graph.cached(g, n, r0)
                break
            except KeyError:
                pass
    if r0 == -1:
        r0 = 0
        graphs = [[[stgraph([g],
                            [list(range(1, n+1))],
                            []),
                    (),
                    set(),
                    set()]]]
        sg0 = trivgraph(g, n, True)
        levels = [[sg0]]
        markings0 = (0,)*n
        graph_index = [{sg0: 0}]
        markings_index = [[{markings0: 0}]]
        unlabelled_index = [[0]]
        invlist = (levels, graph_index, markings_index, unlabelled_index)
    levels, graph_index, markings_index, unlabelled_index = invlist
    for r in range(r0+1, rmax+1):
        degenerations_set = set()
        for sg in levels[r-1]:
            degenerations = sg.pseudo_canonical_degenerations()
            degenerations_set.update(degenerations)
        levels.append(list(degenerations_set))
    for level in levels[r0+1:]:
        graph_index.append({sg: i for i, sg in enumerate(level)})
    for r in range(r0+1, rmax+1):
        level = levels[r]
        graphs.append([])
        markings_index.append([])
        unlabelled_index.append([])
        k = 0
        for i, sg in enumerate(level):
            markings_index[r].append({})
            morphisms = sg.morphisms((levels[r-1], graph_index[r-1]))
            for markings, markings_morphisms in morphisms:
                contractions = []
                markings = tuple(markings)
                index = k
                markings_index[r][i][markings] = index
                unlabelled_index[r].append(i)
                k += 1
                for sg2, markings2, morphism in markings_morphisms:
                    sg2_index = graph_index[r-1][sg2]
                    markings2 = tuple(markings2)
                    index2 = markings_index[r-1][sg2_index][markings2]
                    contractions.append((index2, morphism))
                    sg2_degenerations = graphs[r-1][index2][3]
                    sg2_degenerations.add((index, morphism))
                stg = sg.to_stgraph(markings)
                legs, edges = sg.legs(markings)
                edges = tuple(edges)
                graphs[r].append((stg, edges, set(contractions), set()))
    return graphs, (levels, graph_index, markings_index, unlabelled_index)


def deggrfind(Gr, markdic=None):
    num_legs = Gr.num_legs()
    if markdic is not None:
        Gr_rename = Gr.copy(mutable=True)
        Gr_rename.rename_legs(markdic)
    else:
        markdic = {i: i for i in range(1, num_legs+1)}
        Gr_rename = Gr
    (sg, markings), dicl = UnlabelledStableGraph.from_stgraph(Gr_rename)
    dicl = {i: dicl[j] for i, j in markdic.items()}
    sg_p = sg.set_canonical_label(certificate=True)
    sg.set_immutable()
    markings = [sg_p[v] for v in markings]
    g, n, r = sg.g(), sg.n(), sg.r()
    graphs, (levels, graph_index, markings_index, unlabelled_index) = degeneration_graph(g, n, r)
    sg_index = graph_index[r][sg]
    sg = levels[r][sg_index]
    markings, m_p = sg.canonical_marking_representative(markings,
                                                        certificate=True)
    p = {m_p(pv): v for v, pv in sg_p.items()}
    l_p = sg.leg_projection(p)
    l_p = {j: i for i, j in l_p.items()}
    dicl = {i: l_p[j] for i, j in dicl.items()}
    dicv = p
    index = markings_index[r][sg_index][tuple(markings)]
    return r, index, dicv, dicl


def is_group_trivial(group):
    return len(group.gens()) == 1 and group.gens()[0] == group.one()


def partial_stabilizer_chain(group, base):
    sgs = []
    stabilizer = group
    for i, v in enumerate(base):
        if is_group_trivial(stabilizer):
            return sgs + [[group.one()]]*(len(base)-len(sgs))
        transversals = stabilizer.transversals(v)
        sgs.append(transversals)
        if i < len(base)-1 and len(transversals) > 1:
            stabilizer = stabilizer.stabilizer(v)
    return sgs


def generate_canonical_vertex(sgs, one, support, max_part):
    if sgs is None:
        return itertools.product(*(range(m+1)
                                   for m in max_part))

    isupport = {v: i for i, v in enumerate(support)}

    def all_children(vector):
        j = len(vector)-1
        while j >= 1 and vector[j] == 0:
            j -= 1
        for i in range(max(0, j), len(vector)):
            if vector[i] < max_part[i]:
                child = list(vector[:])
                child[i] += 1
                yield tuple(child)
        return

    def canonical_children(vector):
        for child in all_children(vector):
            if canonical_vector_representative(sgs,
                                               one,
                                               support,
                                               isupport,
                                               child,
                                               check=True):
                yield child
        return

    beg = 0
    canonical_vectors = [(0,)*len(support)]
    while beg < len(canonical_vectors):
        vector = canonical_vectors[beg]
        beg += 1
        canonical_vectors.extend(canonical_children(vector))
    return canonical_vectors


def canonical_vector_representative(sgs, one, support, isupport, vector,
                                    check=False, certificate=False):
    if sgs is None:
        if check:
            return True
        if certificate:
            return vector, one
        return vector
    n = len(support)
    representative = tuple(vector)
    to_analyse = {representative: None}
    for i in range(n-1):
        new_to_analyse = {}
        for list_test, perm in to_analyse.items():
            for p in sgs[i]:
                child = tuple(list_test[isupport[p(v)]] for v in support)
                if check and representative < child:
                    return False
                if representative[:i+1] <= child[:i+1]:
                    new_to_analyse[child] = p*perm if certificate else None
        to_analyse = new_to_analyse
        representative = max(to_analyse)
    if check:
        return True
    if certificate:
        return representative, to_analyse[representative]
    return representative


def trivgraph(g, n, immutable=False):
    """
    Return the trivial graph in genus `g` with `n` markings.

    EXAMPLES::

        sage: trivgraph(4, 2)
        [] [4] [2]
    """
    return UnlabelledStableGraph(1, [g], [n], immutable=immutable)


def canonical_generation(g, n, rmax=None):
    r"""
    Compute a data structure containing all isomorphism classes of stable
    graphs of genus g with n markings 1,...,n.

    A one-edge degeneration is canonical if the edge that is introduced is
    maximal for a canonical_labeling.
    The algorithm computes only the canonical one-edge degenerations.

    EXAMPLES::

    sage: levels = canonical_generation(2,2)
    sage: [len(level) for level in levels]
    [1, 4, 13, 24, 23, 10]

    TESTS::

    sage: levels = canonical_generation(3,2) #long time
    sage: [len(level) for level in levels] #long time
    [1, 6, 27, 91, 216, 350, 370, 228, 66]
    """
    if rmax is None:
        rmax = 3*g + n - 3
    sg0 = trivgraph(g, n, True)
    unlabelled_levels = [[sg0]]
    for r in range(rmax):
        unlabelled_levels.append([])
        for sg in unlabelled_levels[r]:
            degenerations = sg.canonical_degenerations()
            unlabelled_levels[r+1].extend(degenerations)
    levels = []
    for r in range(rmax+1):
        levels.append([])
        for sg in unlabelled_levels[r]:
            levels[r].extend((sg, p) for p in sg.generate_canonical_markings())
    return levels
