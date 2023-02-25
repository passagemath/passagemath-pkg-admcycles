#*****************************************************************************
#       Copyright (C) 2023 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
#*****************************************************************************

import unittest

from admcycles.symmetric_functions import get_basis, VectorPartition, vector_partitions, partition_partitions

class TestVectorPartitions(unittest.TestCase):
    def test_comparison(self):
        vps = [VectorPartition('(0,1)^5'),
               VectorPartition('(4,0)'),
               VectorPartition('(3,0)(1,0)'),
               VectorPartition('(2,0)^2'),
               VectorPartition('(2,0)(1,0)^2'),
               VectorPartition('')]
        for i in range(1, len(vps)):
            self.assertTrue(vps[i] == vps[i])
            for j in range(i):
                self.assertTrue(vps[i] < vps[j])
                self.assertTrue(vps[j] > vps[i])
                self.assertTrue(vps[i] != vps[j])
            for j in range(i + 1):
                self.assertTrue(vps[i] <= vps[j])
                self.assertTrue(vps[j] >= vps[i])
        for i in range(len(vps)):
            for j in range(len(vps)):
                self.assertEqual(vps[i] <= vps[j], vps[i] < vps[j] or vps[i] == vps[j])
                self.assertEqual(vps[i] >= vps[j], vps[i] > vps[j] or vps[i] == vps[j])

    def test_vector_partitions(self):
        test_cases = [(1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)]
        for d, n in test_cases:
            for vp in vector_partitions(d, n):
                vp._check()
                self.assertTrue(vp.degree() == d)
                self.assertTrue(vp.sum_sum() == n)

    def test_partition_partitions(self):
        test_cases = [(1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)]
        for d, n in test_cases:
            for vp in partition_partitions(d, n):
                vp._check()
                self.assertTrue(vp.is_partition_partition())
                self.assertTrue(vp.degree() == d)
                self.assertTrue(vp.sum_sum() == n)

class TestMacMahon(unittest.TestCase):
    def test_expand_against_sage(self):
        from sage.all import SymmetricFunctions, QQ
        S = SymmetricFunctions(QQ)
        Sm = S.monomial()
        Sp = S.powersum()
        Sh = S.homogeneous()
        Se = S.elementary()
        R4 = QQ['x0,x1,x2,x3']
        vps = [VectorPartition('(4)')]
        for vp in vps:
            p = vp.sage_partition()
            self.assertEqual(vp.expand_monomial(R4), Sm(p).expand(4))
            self.assertEqual(vp.expand_powersum(R4), Sp(p).expand(4))
            self.assertEqual(vp.expand_elementary(R4), Se(p).expand(4))
            self.assertEqual(vp.expand_homogeneous(R4), Sh(p).expand(4))

    @staticmethod
    def base_change_matrix(d, n, basis1, basis2):
        r"""
        INPUT:

        d - dimension

        n - sum
        """
        from sage.matrix.constructor import matrix
        from sage.rings.rational_field import QQ
        vps = sorted(vector_partitions(d, n), reverse=True)
        indices = {vp: i for i, vp in enumerate(vps)}
        ans = matrix(QQ, len(vps))
        for vp1 in vps:
            for vp2, coeff in vp1.change_of_basis(basis1, basis2).items():
                ans[indices[vp1], indices[vp2]] = coeff
        return ans

    @staticmethod
    def wreath_base_change_matrix(d, n, basis1, basis2):
        r"""
        INPUT:

        d - dimension

        n - sum
        """
        from sage.matrix.constructor import matrix
        from sage.rings.rational_field import QQ
        vps = sorted(partition_partitions(d, n), reverse=True)
        indices = {vp: i for i, vp in enumerate(vps)}
        ans = matrix(QQ, len(vps))
        for vp1 in vps:
            for vp2, coeff in vp1.wreath_change_of_basis(basis1, basis2).items():
                ans[indices[vp1], indices[vp2]] = coeff
        return ans

    def test_change_of_basis(self):
        test_cases = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
        for d, n in test_cases:
            PM = self.base_change_matrix(d, n, 'p', 'm')
            EM = self.base_change_matrix(d, n, 'e', 'm')
            HM = self.base_change_matrix(d, n, 'h', 'm')
            PE = self.base_change_matrix(d, n, 'p', 'e')
            HE = self.base_change_matrix(d, n, 'h', 'e')
            MP = self.base_change_matrix(d, n, 'm', 'p')
            EP = self.base_change_matrix(d, n, 'e', 'p')
            HP = self.base_change_matrix(d, n, 'h', 'p')
            EH = self.base_change_matrix(d, n, 'e', 'h')
            PH = self.base_change_matrix(d, n, 'p', 'h')
            self.assertEqual(EM, EP * PM)
            self.assertEqual(HM, HP * PM)
            self.assertTrue((PH * HM * MP).is_one())
            self.assertTrue((PE * EM * MP).is_one())
            self.assertTrue((PE * EP).is_one())
            self.assertTrue((PH * HP).is_one())
            self.assertTrue((PM * MP).is_one())
            self.assertTrue((HE * EH).is_one())
            self.assertEqual(HE, HM * MP * PE)
            self.assertEqual(EH, EM * MP * PH)

    def test_wreath_change_of_basis(self):
        test_cases = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
        for d, n in test_cases:
            PM = self.wreath_base_change_matrix(d, n, 'p', 'm')
            EM = self.wreath_base_change_matrix(d, n, 'e', 'm')
            HM = self.wreath_base_change_matrix(d, n, 'h', 'm')
            PE = self.wreath_base_change_matrix(d, n, 'p', 'e')
            HE = self.wreath_base_change_matrix(d, n, 'h', 'e')
            MP = self.wreath_base_change_matrix(d, n, 'm', 'p')
            EP = self.wreath_base_change_matrix(d, n, 'e', 'p')
            HP = self.wreath_base_change_matrix(d, n, 'h', 'p')
            EH = self.wreath_base_change_matrix(d, n, 'e', 'h')
            PH = self.wreath_base_change_matrix(d, n, 'p', 'h')
            self.assertEqual(EM, EP * PM)
            self.assertEqual(HM, HP * PM)
            self.assertTrue((PH * HM * MP).is_one())
            self.assertTrue((PE * EM * MP).is_one())
            self.assertTrue((PE * EP).is_one())
            self.assertTrue((PH * HP).is_one())
            self.assertTrue((PM * MP).is_one())
            self.assertTrue((HE * EH).is_one())
            self.assertEqual(HE, HM * MP * PE)
            self.assertEqual(EH, EM * MP * PH)

if __name__ == '__main__':
    unittest.main(verbosity=2)
