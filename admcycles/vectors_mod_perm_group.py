r"""
Generation of integer vectors up to permutation group actions.

The central function in this module is :func:`vectors_mod_perm_group`
which lists vectors up to the action of a permutation group. A similar
feature is available in sage with ``IntegerVectorsModPermutationGroup``.
However the function from this module is more general and faster
(even though the sage code is in Cython).
"""

import collections
import itertools

from sage.libs.gap.libgap import libgap


def is_trivial_group(group):
    r"""
    Return whether ``group`` is a trivial group.
    """
    return group is None or all(g.is_one() for g in group.gens())


def stabilizer_chain(group, domain_to_int=None):
    r"""
    Return an increasing stabilizer chain for the permutation ``group``
    together with an inverse list for quick lookup.

    This function is a central tool for :func:`vectors_mod_perm_group`.

    EXAMPLES::

        sage: from admcycles.vectors_mod_perm_group import stabilizer_chain
        sage: P = PermutationGroup(['(1,3)(2,4,6)', '(2,4)'])
        sage: t, p = stabilizer_chain(P)
        sage: t
        [[(0, ()), (2, (1,3)(2,6,4))],
         [(1, ()), (3, (2,4)), (5, (2,6,4))],
         [(3, ()), (5, (4,6))]]
        sage: p
        [[], [], [0], [1], [], [1, 3]]

        sage: P = PermutationGroup(['(1,3,5)', '(2,4,6)', '(1,3)', '(2,4)'])
        sage: t, p = stabilizer_chain(P)
        sage: t
        [[(0, ()), (2, (1,3)), (4, (1,5,3))],
         [(1, ()), (3, (2,4)), (5, (2,6,4))],
         [(2, ()), (4, (3,5))],
         [(3, ()), (5, (4,6))]]
        sage: p
        [[], [], [0], [1], [0, 2], [1, 3]]
    """
    domain = group.domain()
    if domain_to_int is None:
        domain_to_int = {j: i for i, j in enumerate(domain)}
    S = libgap(group)
    D = [group._domain_to_gap[p] for p in domain]
    transversals = []
    pre = [[] for _ in D]
    for i, P in enumerate(D):
        if libgap.IsTrivial(S):
            break
        elif all(P == libgap.OnPoints(P, g) for g in libgap.GeneratorsOfGroup(S)):
            continue
        else:
            SS = libgap.Stabilizer(S, P)
            T = libgap.RightTransversal(S, SS)
            transversals.append([(domain_to_int[group._domain_from_gap[int(libgap.OnPoints(P, perm))]], group(perm)) for perm in T])
            for j, _ in transversals[-1][1:]:
                pre[j].append(i)
            S = SS

    # check
    for transversal in transversals:
        i = transversal[0][0]
        assert transversal[0][1].is_one()
        for j, perm in transversal:
            assert perm(domain[i]) == domain[j]
    for i, antecedants in enumerate(pre):
        assert all(k < i for k in antecedants)

    return transversals, pre


def vector_canonical_representative(v, group, sgs=None, flag=0):
    r"""
    Return a max lex element in the orbit of ``v`` under ``group``.

    With the default ``flag=0`` option, it returns the max lex element.  If
    ``flag=1`` then return whether ``v`` is max lex (output is a boolean).
    This mode is usually faster. If ``flag=2`` then return a pair ``(vmax, p)``
    such that the action of ``p`` on ``v`` gives ``vmax``.

    EXAMPLES::

        sage: from admcycles.vectors_mod_perm_group import vector_canonical_representative
        sage: vector_canonical_representative((1, 2, 3, 1), SymmetricGroup(4))
        (3, 2, 1, 1)
        sage: t = [1, 4, 3, 2]
        sage: r, p = vector_canonical_representative(t, SymmetricGroup(4), flag=2)
        sage: p._act_on_list_on_position(t)
        [4, 3, 2, 1]
        sage: vector_canonical_representative((1, 2, 3, 1), SymmetricGroup(4), flag=1)
        False
        sage: vector_canonical_representative((3, 2, 1, 1), SymmetricGroup(4), flag=1)
        True
        sage: vector_canonical_representative((2, 2, 2, 1), SymmetricGroup(4), flag=1)
        True

    TESTS::

        sage: G1 = SymmetricGroup(8)
        sage: G2 = TransitiveGroup(8, 5)
        sage: G3 = PermutationGroup(['(1,3,5,7)(2,4,6,8)', '(1,3)(2,4)'])
        sage: for G in [G1, G2, G3]:
        ....:     l = [randint(0, 8) for _ in range(8)]
        ....:     r = vector_canonical_representative(l, G)
        ....:     assert vector_canonical_representative(r, G, flag=1)
        ....:     for _ in range(10):
        ....:         # TODO: G.random_element() is broken
        ....:         g = G(libgap(G).Random())
        ....:         ll = g._act_on_list_on_position(l)
        ....:         ans, p = vector_canonical_representative(ll, G, flag=2)
        ....:         assert ans == r, (G, l, g, ans)
        ....:         pll = p._act_on_list_on_position(ll)
        ....:         assert pll == list(r), (G, ll, p, pll, r)
    """
    if sgs is None:
        if not is_trivial_group(group):
            sgs = stabilizer_chain(group)

    v0 = tuple(v)
    if sgs is None:
        if flag == 0:
            return v0
        elif flag == 1:
            return True
        elif flag == 2:
            return v0, group.one()
        else:
            raise ValueError('invalid flag argument')
    if flag == 0 or flag == 1:
        todo = set([v0])
        new_todo = set()
    elif flag == 2:
        todo = {v0: group.one()}
        new_todo = {}
    else:
        raise ValueError('invalid flag argument')

    for transversal in sgs[0]:
        i = transversal[0][0]
        # test whether we can bring a smaller element at position i
        # using the stabilizer of {0, 1, ..., i-1}
        m = max(v[j] for j, _ in transversal for v in todo)
        if flag == 1 and m > v0[i]:
            # better representative
            return False
        for j, p in transversal:
            for v in todo:
                if m == v[j]:
                    child = tuple(p._act_on_list_on_position(list(v)))
                    if flag == 2:
                        new_todo[child] = p * todo[v]
                        assert tuple(new_todo[child]._act_on_list_on_position(list(v0))) == child
                    else:
                        new_todo.add(child)

        todo, new_todo = new_todo, todo
        new_todo.clear()

    representative = max(todo)
    if flag == 0:
        return representative
    if flag == 1:
        return representative == v0
    elif flag == 2:
        return representative, todo[representative]


def vectors_mod_perm_group(floor, ceiling, group=None, sgs=None):
    r"""
    Return an iterator through vectors with entries between ``floor`` and ``ceil``
    modulo the action of ``group``.

    More precisely, we consider the action of ``group`` on the product
    `\{floor[0], 1, ..., ceiling[0]\} \times \{floor[1], 1, ..., ceiling[1]\} \times ... \{floor[n-1], 1, ..., ceiling[n-1]\}`
    modulo the action of ``group``. This function iterate through representatives of the orbit.

    EXAMPLES::

        sage: from admcycles.vectors_mod_perm_group import vectors_mod_perm_group
        sage: P = PermutationGroup(['(1,3,4)', '(1,3)', '(2,5,6,7,8,9)'])
        sage: sum(1 for _ in vectors_mod_perm_group([0]*9, [3]*9, P))
        14000
        sage: IntegerVectorsModPermutationGroup(P, max_part=3).cardinality()
        14000

        sage: sum(1 for _ in vectors_mod_perm_group([0]*8, [3]*8, TransitiveGroup(8, 4)))
        8356
        sage: IntegerVectorsModPermutationGroup(TransitiveGroup(8,4), max_part=3).cardinality()
        8356

    This is something ``IntegerVectorsModPermutationGroup`` can not do::

        sage: P = PermutationGroup(['(1,3,5)(2,4,6)', '(1,3)(2,4)'])
        sage: list(vectors_mod_perm_group([0, 1, 0, 1, 0, 1], [1, 3, 1, 3, 1, 3], P))
        [(0, 1, 0, 1, 0, 1),
         (1, 1, 0, 1, 0, 1),
         (0, 2, 0, 1, 0, 1),
         (1, 2, 0, 1, 0, 1),
         (1, 1, 1, 1, 0, 1),
         (1, 1, 0, 2, 0, 1),
         ...
         (1, 3, 1, 2, 1, 2),
         (1, 3, 1, 2, 0, 3),
         (1, 3, 0, 3, 0, 3),
         (1, 3, 1, 3, 1, 2),
         (1, 3, 1, 3, 0, 3),
         (1, 3, 1, 3, 1, 3)]

    With no group provided, no symmetry is considered::

        sage: list(vectors_mod_perm_group([0, 1, 2], [3, 2, 2]))
        [(0, 1, 2),
         (0, 2, 2),
         (1, 1, 2),
         (1, 2, 2),
         (2, 1, 2),
         (2, 2, 2),
         (3, 1, 2),
         (3, 2, 2)]

    TESTS::

        sage: list(vectors_mod_perm_group([], [], None, None))
        [()]
    """
    if len(floor) != len(ceiling) or (group is not None and len(floor) != len(group.domain())):
        raise ValueError('invalid input')
    if sgs is None:
        if not is_trivial_group(group):
            sgs = stabilizer_chain(group)
        else:
            # NOTE: in Python >+ 3.3, the loop below could be replaced by a "yield from"
            for t in itertools.product(*(range(f, c + 1) for f, c in zip(floor, ceiling))):
                yield t
            return

    def canonical_children(v):
        j = len(v) - 1
        while j >= 1 and v[j] == floor[j]:
            j -= 1
        for i in range(max(0, j), len(v)):
            m = min([ceiling[i]] + [v[k] for k in sgs[1][i]])
            if v[i] < m:
                child = list(v[:])
                child[i] += 1
                if vector_canonical_representative(child, group, sgs, flag=1):
                    yield tuple(child)

    # NOTE: we could be a bit smarter with the memory footprint. But it
    # probably does not matter.
    todo = collections.deque()
    todo.append(tuple(floor))
    while todo:
        v = todo.popleft()
        yield v
        todo.extend(canonical_children(v))
