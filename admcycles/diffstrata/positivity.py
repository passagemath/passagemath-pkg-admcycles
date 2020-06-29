from collections import defaultdict
from itertools import product
from copy import deepcopy

from sage.combinat.integer_vector_weighted import WeightedIntegerVectors  # pylint: disable=import-error

from admcycles.diffstrata.levelstratum import Stratum, GeneralisedStratum, EmbeddedLevelGraph
from admcycles.diffstrata.levelgraph import LevelGraph

def grc_prduct(B):
    """
    Check if B splits with residue conditions, i.e. the graph
    (with level infty) is disconnected.

    Args:
        B (GeneralisedStratum): Stratum to be checked.

    Returns:
        bool: True if graph is disconnected, False if connected.
    """
    return not B.smooth_LG.LG.underlying_graph.is_connected()

def max_psi_stratum(B):
    """
    Find a psi-product that evaluates > 0.

    Args:
        B (GeneralisedStratum): input stratum

    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: from admcycles.diffstrata.positivity import max_psi_stratum

        sage: L=GeneralisedStratum([Signature((4,-2,-2,-2)),Signature((4,-2,-2,-2))], res_cond=[[(0,2),(1,2)]])
        sage: max_psi_stratum(L)
        {1: 1, 5: 1}

        Boring examples:

        sage: max_psi_stratum(Stratum((2,)))
        {1: 3}
        sage: L=GeneralisedStratum([Signature((4,-2,-2,-2)),Signature((4,-2,-2,-2))])
        sage: max_psi_stratum(L)
        0

    """
    if grc_prduct(B):
        # stratum splits with RC
        return 0
    d = B.dim()
    G = B.smooth_LG.LG
    # to find a monomial of top-degree, we distribute the dimension
    # between the components:
    # This cannot be non-zero if the degree is higher than the 'naive
    # dimension' on any component:
    def _naive_dim(sig):
        dim = 2*sig.g - 2 + sig.n 
        if sig.p > 0:
            return dim - 1
        return dim
    for v in WeightedIntegerVectors(d, [1]*B._h0):
        if any(v[i] > _naive_dim(B._sig_list[i]) for i in range(B._h0)):
            continue
        psis = {G.legs[i][0] : v[i] for i in range(B._h0)}
        # AG = B.additive_generator(((),0), psis)
        val = B.evaluate(psis=psis,quiet=True)
        if val < 0:
            print("NEGATIVE psi-power!!!")
            return psis
        if val > 0:
            return psis
    print("No non-negative psi-power found on %s!" % B)

# def stratum_from_subgraph(B, G):
#     H = B.smooth_LG.LG.underlying_graph
#     if not G.is_subgraph(H):
#         raise ValueError('%r must be a subgraph of the underlying graph of %r!' % (G, B))
#     # get the indices of the components that we want to extract
#     vertices = [v[0] for v in G.vertices() if v[2] == 'LG']

def partition_into_two(L):
    # generate a proper subset:
    for n in range(1,2**(len(L)-1)):
        v = []
        w = []
        for i in range(len(L)):
            if (n >> i) & 1:
                v.append(L[i])
            else:
                w.append(L[i])
        yield (v, w)

def independent_residues(B):
    # we build a dictionary component -> pole for faster lookup:
    comp_to_poles = defaultdict(list)
    for p in B._polelist:
        comp_to_poles[p[0]].append(p[1])
    if len(comp_to_poles) <= 1:
        # poles on at most one component
        return tuple()
    # "True" product
    if grc_prduct(B):
        G = B.smooth_LG.LG.underlying_graph
        # try to return a pole from each component:
        pole_list = []
        for comp in G.connected_components():
            poles = [v[0] for v in comp.vertices() if v[0] in comp_to_poles]
            if poles:
                p = poles[0]
                pole_list.append((p, comp_to_poles[p][0]))
                if len(pole_list) >= 2:
                    break
        if len(pole_list) < 2:
            return tuple()
        return tuple(pole_list[:2])
    # check if there are 'redundant' residue conditions that
    # still make a splitting possible:
    M = B.smooth_LG.full_residue_matrix
    for v, w in partition_into_two(list(comp_to_poles.keys())):
        poles_v = []
        poles_w = []
        for p in B._polelist:
            # p is a 'stratum point', i.e. (i,j)
            if p[0] in v:
                poles_v.append(p)
            else:
                assert p[0] in w
                poles_w.append(p)
        Mv = M.stack(B.matrix_from_res_conditions([[v] for v in poles_v]))
        Mw = M.stack(B.matrix_from_res_conditions([poles_w]))
        if Mv.right_kernel() or Mw.right_kernel():
            return (v, w)  # which poles??

# todo: split stratum: check for bics with no edges (and its counterpart!!!)
def split_stratum(B):
    """
    Check if a stratum splits, i.e. if a subset of vertices can be scaled
    independently.

    We do this by checking if BICs B, B' exist with:
        * no edges
        * the top vertices of B are the bottom vertices of B'
        * the bottom vertices of B' are the top vertices of B.

    Explicitly, we loop through all BICs with no edges, constructing for
    each one the BIC with the levels interchanged (as an EmbeddedLevelGraph)
    and check its legality.

    Args:
        B (GeneralisedStratum): The stratum whose splitting we are checking.

    Returns:
        tuple: tuple of strata (B.top, B.bot) describing the splitting or
            None if no splitting exists.
    
    EXAMPLES:

        sage: from admcycles.diffstrata import *
        sage: from admcycles.diffstrata.positivity import split_stratum
        sage: split_stratum(GeneralisedStratum([Signature((0,)),Signature((0,))]))
        (LevelStratum(sig_list=[Signature((0,))],res_cond=[],leg_dict={1: (0, 0)}),
        LevelStratum(sig_list=[Signature((0,))],res_cond=[],leg_dict={2: (0, 0)}))
        sage: split_stratum(GeneralisedStratum([Signature((2,))]))
        sage: split_stratum(GeneralisedStratum([Signature((4,-2,-2,-2)),Signature((4,-2,-2,-2))], res_cond=[[(0,2),(1,2)]]))
        (LevelStratum(sig_list=[Signature((4, -2, -2, -2))],res_cond=[[(0, 2)]],leg_dict={1: (0, 0), 2: (0, 1), 3: (0, 2), 4: (0, 3)}),
        LevelStratum(sig_list=[Signature((4, -2, -2, -2))],res_cond=[],leg_dict={5: (0, 0), 6: (0, 1), 7: (0, 2), 8: (0, 3)}))
    """
    bics_no_edges = [b for b in B.bics if not b.LG.edges]
    if not bics_no_edges:
        return None
    for b in bics_no_edges:
        internal_top = b.LG.internal_level_number(0)
        internal_bot = b.LG.internal_level_number(1)
        top_vertices = b.LG.verticesonlevel(internal_top)
        bot_vertices = b.LG.verticesonlevel(internal_bot)
        assert len(top_vertices) + len(bot_vertices) == len(b.LG.genera)
        # build graph levels exchanged:
        new_levels = [internal_top if v in top_vertices else internal_bot 
                        for v in range(len(b.LG.genera))]
        new_vertices = deepcopy(b.LG.genera)
        new_legs = deepcopy(b.LG.legs)
        new_edges = []
        new_poleorders = deepcopy(b.LG.poleorders)
        new_LG = LevelGraph(new_vertices,new_legs,new_edges,new_poleorders,new_levels)
        new_ELG = EmbeddedLevelGraph(B, new_LG, deepcopy(b.dmp), deepcopy(b.dlevels))
        # check if new graph is legal:
        if new_ELG.is_legal():
            return (b.top, b.bot)
    # no splitting found
    return None

def test_gen_0_meromorphic(bound=5):
    def _M(i):
        return abs(a[i]) if a[i] >= 0 else abs(a[i]) - 1 
    for a in product(range(-bound + 1, bound), repeat=4):
        a = list(a)
        a.append(-sum(a)-2)
        # reorder a:
        # make sure zeros are before poles:
        a = list(sorted(a))
        a = list(reversed(sorted(a, key=lambda x: abs(x))))
        # print(a)
        poles = len([x for x in a if x < 0])
        zeros = 5 - poles
        # print(a, _M(0), _M(1), _M(2))
        if poles == 1:
            rhs = _M(0)**2
        elif zeros == 1:
            rhs = _M(0) * (_M(0) - 1)
        else:
            rhs = _M(0) * (_M(1) + _M(2))
        lhs = Stratum(tuple(a)).top_xi_at_level(((), 0), 0)
        if lhs != rhs:
            print(a, lhs, rhs)



