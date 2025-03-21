from admcycles import *
from sage.all import *

import itertools

def aut_mu(mu):
    r"""
    Calculate the number of automorphisms of the partition mu.
    
    EXAMPLES::

        sage: from admcycles.gw_adm import aut_mu
        sage: aut_mu([1,1,2,2,2])
        12
        sage: [(P, aut_mu(P)) for P in Partitions(5)]
        [([5], 1),
         ([4, 1], 1),
         ([3, 2], 1),
         ([3, 1, 1], 2),
         ([2, 2, 1], 2),
         ([2, 1, 1, 1], 6),
         ([1, 1, 1, 1, 1], 120)]
    """
    return ZZ(prod(factorial(ei) for ei in Partition(sorted(mu, reverse=True)).to_exp()))

def ordered_set_decompositions(S, m):
    r"""
    Generate all lists
    
    [S1, ..., Sm]
    
    of ways to decompose the set S into m subsets.

    EXAMPLES::

        sage: from admcycles.gw_adm import ordered_set_decompositions
        sage: list(ordered_set_decompositions({2,4,7}, 2))
        [[{2, 4, 7}, set()],
         [{2, 4}, {7}],
         [{2, 7}, {4}],
         [{2}, {4, 7}],
         [{4, 7}, {2}],
         [{4}, {2, 7}],
         [{7}, {2, 4}],
         [set(), {2, 4, 7}]]
        sage: len(list(ordered_set_decompositions({-12,4,7,9}, 5))) == 5^4
        True
    """
    for di in itertools.product(*[range(m) for s in S]):
        yield [set([s for j, s in enumerate(S) if di[j] == i]) for i in range(m)]


def star_shaped_graphs(g,n,muvec,h=0,d=None):
    r"""
    Return list over star-shaped graphs of genus g with
    n free marked points, associated to degree d covers of curves
    of genus h with marked ramification profiles
    
    muvec = (mu_1, ..., mu_m)
    
    according to [NS25, Section 2.5] subject to the conditions from
    [NS25, Theorem 2.7].
    
    Output format:
    
    ((g0, muvec), (g1, eta1, N1), ..., (gk, etak, Nk))
    
    with the list of tuples (gi, etai, Ni) ordered.
    Here etai is a Partition and Ni is an ordered tuple.
    
    EXAMPLES::

        sage: from admcycles.gw_adm import star_shaped_graphs
        sage: star_shaped_graphs(2, 0, [[1], [1]], d=1)
        [((0, ((1,), (1,))), (2, [1], ())),
         ((0, ((1,), (1,))), (1, [1], ()), (1, [1], ()))]
        sage: [len(list(star_shaped_graphs(g, 0, [], d=1))) == len(Partitions(g)) for g in range(2,9)]
        [True, True, True, True, True, True, True]
        sage: star_shaped_graphs(2, 0, [[2], [2]])
        [((2, ((2,), (2,))), (0, [2], ()), (0, [2], ()), (0, [2], ()), (0, [2], ())),
         ((1, ((2,), (2,))), (0, [2], ()), (1, [2], ())),
         ((1, ((2,), (2,))), (0, [1, 1], ()), (0, [2], ()), (0, [2], ())),
         ((0, ((2,), (2,))), (1, [1, 1], ())),
         ((0, ((2,), (2,))), (0, [1, 1], ()), (0, [1, 1], ()))]
    """
    if d is None:
        if not muvec:
            raise ValueError('For empty vector of relative conditions, degree d must be specified manually')
        d = ZZ(sum(muvec[0]))
    etalist = [list(Partitions(d, length=ell)) for ell in range(d+1)]
    etanums = [len(Pi) for Pi in etalist]
    muvectuple = tuple([tuple(mui) for mui in muvec])
    resultlist = []
    
    for g0 in range(g+1):
        # g0 = euler char 2g_0 -2 + n(v_0) of root vertex
        g0 = ZZ(g0)
        b = ZZ(2)*g0-2-d*(2*h-2)-sum(d-len(mui) for mui in muvec)  # remaining degree of the branch divisor
        
        for bvec in Partitions(b, max_part=d-1):
            # bvec = vector of POSITIVE numbers d-ell(eta^i)
            evec = bvec.to_exp()
            evec = evec + [ZZ(0) for i in range(d-1-len(evec))]  # append some zeros for ensuring evec has d-1 entries
            # d=5, evec = (1,0,2,8) means that bvec = (1^1 3^2 4^8)
            
            # before continuing, we must also take into account how many additional
            # vectors eta_i we can add of the form eta_i = (1,1,...,1)
            if d == 1:
                eta0_max = g-g0+n  # for d = 1 the vector eta_i = (1) is only allowed if g_i >=1 or n_i >= 1
            else:
                eta0_max = floor( (g-g0-sum(d-bi-1 for bi in bvec)) / (d-ZZ(1)))  
                # maximum that can satisfy g = sum(g_i + ell(eta^i)-1) + g_0
            for eta0 in range(eta0_max+1):
                etilde = [eta0]+list(evec)
                # d=5, etilde = (3,1,0,2,8) means that bvec = (0^3 1^1 3^2 4^8)
                # etilde has length d
                assert len(etilde) == d
                for etaindices in itertools.product(*[IntegerVectors(ei, etanums[d-i]) for i, ei in enumerate(etilde)]):
                    # at this point g0 and eta_1, ..., eta_k are determined
                    # it remains to distribute the genera g_i and markings n_i to the outlying vertices
                    # we do this in a lazy way and use ordering and sets to eliminate duplicates
                    etavec = [etalist[d-i][j] for i, ei in enumerate(etaindices) for j, multj in enumerate(ei) for mi in range(multj)]
                    k = len(etavec)
                    g_remaining = g-g0-sum(len(etai)-1 for etai in etavec)  # = sum_{i=1}^k g_i
                    for gvec in IntegerVectors(g_remaining, k):
                        for Nvec in ordered_set_decompositions(set(range(1,n+1)), k):
                            cand_vect = tuple((gvec[i], etavec[i], tuple(sorted(Nvec[i]))) for i in range(k))
                            if not all(2*gi-2+d+len(etai)+len(Ni)>0 for gi, etai, Ni in cand_vect):
                                continue
                            resultlist.append(((g0, muvectuple), *sorted(cand_vect)))
    return sorted(set(resultlist), reverse=True)

def aut_star_shaped_graph(gamma):
    r"""
    Calculate number of automorphisms of tuple describing a star shaped graph
    (convention according to the function star_shaped_graphs).
    
    EXAMPLES::
    
        sage: from admcycles.gw_adm import star_shaped_graphs, aut_star_shaped_graph
        sage: for gamma in star_shaped_graphs(3, 0, [[2], [2]]):
        ....:     print(f'Graph partition: {gamma}')
        ....:     print(f'Automorphism number : {aut_star_shaped_graph(gamma)}')
        ....:
        Graph partition: ((3, ((2,), (2,))), (0, [2], ()), (0, [2], ()), (0, [2], ()), (0, [2], ()), (0, [2], ()), (0, [2], ()))
        Automorphism number : 720
        Graph partition: ((2, ((2,), (2,))), (0, [2], ()), (0, [2], ()), (0, [2], ()), (1, [2], ()))
        Automorphism number : 6
        Graph partition: ((2, ((2,), (2,))), (0, [1, 1], ()), (0, [2], ()), (0, [2], ()), (0, [2], ()), (0, [2], ()))
        Automorphism number : 48
        Graph partition: ((1, ((2,), (2,))), (1, [2], ()), (1, [2], ()))
        Automorphism number : 2
        Graph partition: ((1, ((2,), (2,))), (0, [2], ()), (2, [2], ()))
        Automorphism number : 1
        Graph partition: ((1, ((2,), (2,))), (0, [2], ()), (0, [2], ()), (1, [1, 1], ()))
        Automorphism number : 4
        Graph partition: ((1, ((2,), (2,))), (0, [1, 1], ()), (0, [2], ()), (1, [2], ()))
        Automorphism number : 2
        Graph partition: ((1, ((2,), (2,))), (0, [1, 1], ()), (0, [1, 1], ()), (0, [2], ()), (0, [2], ()))
        Automorphism number : 16
        Graph partition: ((0, ((2,), (2,))), (2, [1, 1], ()))
        Automorphism number : 2
        Graph partition: ((0, ((2,), (2,))), (0, [1, 1], ()), (1, [1, 1], ()))
        Automorphism number : 4
        Graph partition: ((0, ((2,), (2,))), (0, [1, 1], ()), (0, [1, 1], ()), (0, [1, 1], ()))
        Automorphism number : 48
    """
    aut = ZZ(1)
    m = len(gamma)
    if m == 1:
        return aut
    old = gamma[1]
    count = 1
    for j in range(2, m+1):
        if j < m and gamma[j] == old:
            count += 1
        else:
            aut *= factorial(count) * aut_mu(old[1])** count
            if j < m:
                old = gamma[j]
                count = 1
    return aut

def disconnected_partitions(g, e, n):
    r"""
    Enumerates data of all moduli spaces of possibly disconnected curves
    of arithmetic genus g with markings 1, ..., e associated to half-edges
    and markings e+1, ..., e+n associated to free markings.
    
    Here the genus condition is
    
    \sum_{i=1}^ell (g_i-1) + 1 = g.
    
    An additional condition is that each component must contain at least one of
    the markings 1, ..., e.
    
    EXAMPLES::

        sage: from admcycles.gw_adm import disconnected_partitions
        sage: disconnected_partitions(1, 2, 0)
        [[(1, (1, 2))],
         [(2, (1,)), (0, (2,))],
         [(1, (1,)), (1, (2,))],
         [(0, (1,)), (2, (2,))]]
    """
    N = set(range(1,e+n+1))
    result = []
    for Spart in SetPartitions(N):
        if any(all(si > e for si in Si) for Si in Spart):
            # one of the sets contains no half-edge, only free markings
            continue
        Spartlist = list(Spart)
        ell = len(Spartlist)
        gsum = g + ell - ZZ(1)
        for gvec in IntegerVectors(gsum, ell):
            result.append([(gi, tuple(sorted(Ni))) for gi, Ni in zip(gvec, Spartlist)])
    return result

def stable_star_graph(graph_partition, outlying_vertices):
    r"""
    Given a partition describing a star-shaped graph (as from ``star_shaped_graphs``)
    and a list of partitions for its outlying vertices (as from ``discnonected_partitions``)
    return a tuple:
    
      * gamma : Stable graph associated to these partitions; the 0-th vertex is the root
      * etadict : dictionary sending legs and half-edges of gamma to ramification orders
    """
    if len(graph_partition) != len(outlying_vertices) + 1:
        raise ValueError('length of graph_partition must be precisely one larger than length of outlying_vertices')
    markings = sum([Ni for _, _, Ni in graph_partition[1:] ], ())
    n = max(markings + (0,))  # edges can start at (n+1, n+2), ...
    genera = [graph_partition[0]]  # central vertex
    legs = [[]]
    edges = []
    
    gamma0 = StableGraph(genera, legs, edges)


def hurwitz_cycle(g, muvec, etavec, d=None, gamma=None, alpha=None):
    r"""
    Implement the Hurwitz cycle from [NS25, Section 2.3] in the cases
    where we know it.

        EXAMPLES::

        sage: from admcycles.gw_adm import hurwitz_cycle
    """
    if gamma is not None or alpha is not None:
        raise NotImplementedError('Insertions from the target are not implemented yet')
    if (not muvec) and (not etavec) and d is None:
        raise ValueError('For empty ramification lists the degree d must be specified manually')
    if d is None:
        d = sum((list(muvec) + list(etavec))[0])
        
    m = sum(len(mui) for mui in muvec)
    n = sum(len(etai) for etai in etavec)
    if d == 1:
        return fundclass(g, m+n) if g == 0 else TautologicalRing(g,m+n).zero()
    raise NotImplementedError('only small degrees are supported for now')