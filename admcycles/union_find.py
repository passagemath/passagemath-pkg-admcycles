
class UnionFind:
    r"""
    A classical union find structure on [0, 1, ..., n-1]

    EXAMPLES::

        sage: from admcycles.union_find import UnionFind
        sage: U = UnionFind(6)
        sage: U.partition()
        [[0], [1], [2], [3], [4], [5]]
        sage: U.roots()
        [0, 1, 2, 3, 4, 5]
        sage: U.union(1, 3)
        True
        sage: U.partition()
        [[0], [1, 3], [2], [4], [5]]
        sage: U.roots()
        [0, 1, 2, 4, 5]
        sage: U.union(0, 5)
        True
        sage: U.partition()
        [[0, 5], [1, 3], [2], [4]]
        sage: U.roots()
        [0, 1, 2, 4]

    TESTS::

        sage: U = UnionFind(10)
        sage: U.union(8, 9)
        True
        sage: U.union(6, 7)
        True
        sage: U.union(7, 8)
        True
        sage: U._roots
        [0, 1, 2, 3, 4, 5, 6, 6, 6, 8]
        sage: U.find(9)
        6
        sage: U._roots
        [0, 1, 2, 3, 4, 5, 6, 6, 6, 6]
        sage: U.union(6, 9)
        False
    """
    def __init__(self, n):
        self._roots = list(range(n))

    def find(self, i):
        r"""
        Return the root of the atom containing ``i``.
        """
        j = i
        while self._roots[j] != j:
            j = self._roots[j]
        ii = self._roots[i]
        while ii != j:
            self._roots[i] = j
            i, ii = ii, self._roots[ii]
        return j

    def union(self, i, j):
        r"""
        Make the union of the atoms containing ``i`` and ``j``.
        """
        ri = self.find(i)
        rj = self.find(j)
        if ri < rj:
            self._roots[rj] = ri
            return True
        elif rj < ri:
            self._roots[ri] = rj
            return True
        else:
            return False

    def roots(self):
        r"""
        Return the list of roots.
        """
        return [i for i in range(len(self._roots)) if self._roots[i] == i]

    def partition(self):
        r"""
        Return the partition.
        """
        n = len(self._roots)
        ans = [None] * n
        for i, r in enumerate(self._roots):
            if ans[r] is None:
                ans[r] = [i]
            else:
                ans[r].append(i)
        return [atom for atom in ans if atom is not None]
