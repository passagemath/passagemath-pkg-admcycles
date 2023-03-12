#*****************************************************************************
#       Copyright (C) 2023 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
#*****************************************************************************

import itertools
import unittest

from admcycles.symmetric_functions import (get_basis, VectorPartition,
        vector_partitions_d_n, vector_partitions_v, partition_partitions_d_n,
        strict_vector_partitions_d_n, dict_mul, base_change_matrix, powersum_projection,
        is_wreath_symmetric, reynolds_monomial)

class TestVectorPartitions(unittest.TestCase):
    def test_comparison2(self):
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

    def test_vector_partitions_v(self):
        for v in [(1,), (2,), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1)]:
            vps = list(vector_partitions_v(v))
            for vp in vps:
                vp.degree() == len(v)
                self.assertEqual(vp.sum(), v)
            self.assertEqual(len(set(vps)), len(vps))

    def test_vector_partitions_v_cardinality(self):
        test_cases = [((2, 1, 1), 11),
                      ((2, 2, 1), 26),
                      ((2, 1, 2), 26),
                      ((1, 2, 2), 26),
                      ((3, 3), 31),
                      ((1, 1, 1, 1, 1), 52),
                      ((4, 3), 57),
                      ((2, 2, 2), 66),
                      ((1, 2, 1, 2), 92),
                      ((2, 1, 1, 2), 92),
                      ((2, 2, 1, 1), 92),
                      ((1, 1, 3, 3), 444),
                      ((1, 3, 1, 3), 444),
                      ((1, 3, 3, 1), 444),
                      ((3, 3, 1, 1), 444),
                      ((2, 3, 4), 606),
                      ((3, 3, 3), 686),
                      ((2, 2, 2, 2), 712),
                      ((1, 2, 2, 2, 1), 1075),
                      ((2, 2, 2, 1, 1), 1075)]
        for v, card in test_cases:
            self.assertEqual(sum(1 for _ in vector_partitions_v(v)), card, 'v={}'.format(v))

    def test_vector_partitions_v_against_sage(self):
        from sage.combinat.partition import Partitions
        for n in range(1, 10):
            vps1 = list(vector_partitions_v((n,)))
            vps2 = list(map(VectorPartition.from_sage, Partitions(n)))
            self.assertListEqual(vps1, vps2)

    def test_vector_partitions_cardinality(self):
        # NOTE: the generating series is prod_{n >= 1} (1 / (1 - t^n))^binom(n+d-1,d-1)
        from sage.rings.rational_field import QQ
        from sage.arith.misc import binomial
        from sage.misc.misc_c import prod
        test_cases = [(d, n) for d in range(1, 5) for n in range(1, 5)]
        QQt = QQ['t']
        t = QQt.gen()
        P = {}
        for k in range(1, 5):
            P[k] = prod(((1 - t**n)**binomial(n + k - 1, k - 1)).inverse_series_trunc(5) for n in range(1, 5))
        for d, n in test_cases:
            self.assertEqual(sum(1 for _ in vector_partitions_d_n(d, n)), P[d][n])
                
    def test_vector_partitions_output(self):
        test_cases = [(1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)]
        for d, n in test_cases:
            vps = list(vector_partitions_d_n(d, n))
            for vp in vps:
                vp._check()
                self.assertTrue(vp.degree() == d)
                self.assertTrue(vp.sum_sum() == n)
            self.assertEqual(len(set(vps)), len(vps))

    def test_partition_partitions_output(self):
        test_cases = [(1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)]
        for d, n in test_cases:
            pps = list(partition_partitions_d_n(d, n))
            for vp in pps:
                vp._check()
                self.assertTrue(vp.is_partition_partition())
                self.assertTrue(vp.degree() == d)
                self.assertTrue(vp.sum_sum() == n)
            self.assertEqual(len(set(pps)), len(pps))

class TestMacMahon(unittest.TestCase):
    @staticmethod
    def polynomial_ring(d, n):
        from sage.rings.rational_field import QQ
        from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
        if isinstance(d, str):
            variable_names = d
        elif isinstance(d, int):
            assert d < 26
            variable_names = 'abcdefghijklmnopqrstuvwxyz'[:d]
        variables = [name + str(i) for i in range(n) for name in variable_names]
        return PolynomialRing(QQ, variables)

    def test_expand_against_sage(self):
        from sage.all import SymmetricFunctions, QQ
        S = SymmetricFunctions(QQ)
        Sm = S.monomial()
        Sp = S.powersum()
        Sh = S.homogeneous()
        Se = S.elementary()
        R4 = self.polynomial_ring('x', 4)
        vps = [VectorPartition('(4)'),
               VectorPartition('(1)^2(2)'),
               VectorPartition('(2)^3')]
        for vp in vps:
            p = vp.sage_partition()
            self.assertEqual(vp.expand_monomial(R4), Sm(p).expand(4))
            self.assertEqual(vp.expand_powersum(R4), Sp(p).expand(4))
            self.assertEqual(vp.expand_elementary(R4), Se(p).expand(4))
            self.assertEqual(vp.expand_homogeneous(R4), Sh(p).expand(4))

    def test_expand_algebra3(self):
        from sage.rings.rational_field import QQ
        R1 = self.polynomial_ring(3, 1)
        R2 = self.polynomial_ring(3, 2)
        R3 = self.polynomial_ring(3, 3)
        vps = [(VectorPartition('(2,1,0)'), VectorPartition('(1,1,1)')),
               (VectorPartition('(1,0,0)^2'), VectorPartition('(0,1,0)^2')),
               (VectorPartition('(1,0,0)(0,1,0)'), VectorPartition('(1,0,0)(0,0,1)'))]
        for vp1, vp2 in vps:
            for basis in 'peh':
                for R in [R1, R2, R3]:
                    self.assertEqual(vp1.expand(R, basis) * vp2.expand(R, basis),
                                     (vp1 + vp2).expand(R, basis))

    def test_change_of_basis_algebra(self):
        test_cases = [(VectorPartition('(1,0)'), VectorPartition('(0,1)')),
                      (VectorPartition('(1,0)^2(0,1)'), VectorPartition('(1,1)')),
                      (VectorPartition('(1,0,0)(0,1,0)(0,1,1)'), VectorPartition('(1,0,1)^2(2,0,0)'))]
        for basis1, basis2 in itertools.combinations('peh', 2):
            for vp1, vp2 in test_cases:
                ans1 = vp1.change_of_basis(basis1, basis2)
                ans2 = vp2.change_of_basis(basis1, basis2)
                ans = (vp1 + vp2).change_of_basis(basis1, basis2)
                self.assertEqual(dict_mul(ans1, ans2), ans)
 
    def test_change_of_basis_compatibilities(self):
        test_cases = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
        for d, n in test_cases:
            PM = base_change_matrix(d, n, 'p', 'm')
            MP = base_change_matrix(d, n, 'm', 'p')
            self.assertTrue((PM * MP).is_one())

            EM = base_change_matrix(d, n, 'e', 'm')

            HM = base_change_matrix(d, n, 'h', 'm')

            PE = base_change_matrix(d, n, 'p', 'e')
            EP = base_change_matrix(d, n, 'e', 'p')
            self.assertTrue((PE * EP).is_one())

            HE = base_change_matrix(d, n, 'h', 'e')
            EH = base_change_matrix(d, n, 'e', 'h')
            self.assertTrue((HE * EH).is_one())

            PH = base_change_matrix(d, n, 'p', 'h')
            HP = base_change_matrix(d, n, 'h', 'p')
            self.assertTrue((PH * HP).is_one())

            self.assertEqual(EM, EP * PM)
            self.assertEqual(HM, HP * PM)
            self.assertEqual(HE, HM * MP * PE)
            self.assertEqual(EH, EM * MP * PH)
            self.assertTrue((PH * HM * MP).is_one())
            self.assertTrue((PE * EM * MP).is_one())

    def test_wreath_monomial_expansion2(self):
        from sage.rings.rational_field import QQ
        R1 = self.polynomial_ring(2, 1)
        R2 = self.polynomial_ring(2, 2)
        R3 = self.polynomial_ring(2, 3)
        for n in range(1, 5):
            for R in [R1, R2, R3]:
                for pp in partition_partitions_d_n(2, n):
                    self.assertTrue(is_wreath_symmetric(pp.expand_wreath_monomial(R), 2))
                ans1 = R.sum(vp.expand_monomial(R) for vp in vector_partitions_d_n(2, n))
                ans2 = R.sum(pp.expand_wreath_monomial(R) for pp in partition_partitions_d_n(2, n))
                self.assertEqual(ans1, ans2)

    def test_monomial_product_against_sage(self):
        from sage.all import SymmetricFunctions, QQ, Partition
        test_cases = [([1], [2, 1]), ([2, 1], [1]), ([1, 1], [1, 1]), ([1, 1], [1, 1, 1, 1]),
                      ([1, 1, 1, 1], [1, 1]), ([2, 1], [2, 1]),
                      ([3, 3, 2, 2, 1, 1], [3, 3, 3, 2, 1, 1, 1, 1])]
        S = SymmetricFunctions(QQ).monomial()
        for p1, p2 in test_cases:
            p1 = Partition(p1)
            p2 = Partition(p2)
            vp1 = VectorPartition.from_sage(p1)
            vp2 = VectorPartition.from_sage(p2)
            ans1 = (S(p1) * S(p2)).monomial_coefficients()
            ans2 = {k.sage_partition(): v for k, v in vp1.monomial_product(vp2).items()}
            self.assertEqual(ans1, ans2, 'vp1={} vp2={}'.format(vp1, vp2))

    def test_monomial_restricted_product_against_expansion211(self):
        from sage.rings.all import QQ
        R = QQ['x0,x1,x2,x3']
        R1 = QQ['x0,x1,x2']
        R2 = QQ['x0,x1,x3']

        test_cases = [(VectorPartition(''), VectorPartition('(2)(1)^2')),
                      (VectorPartition('(3)(1)'), VectorPartition('')),
                      (VectorPartition('(1)'), VectorPartition('(1)')),
                      (VectorPartition('(1)^2'), VectorPartition('(1)')), 
                      (VectorPartition('(1)^3'), VectorPartition('(1)')), 
                      (VectorPartition('(1)^3'), VectorPartition('(1)^2')), 
                      (VectorPartition('(1)^3'), VectorPartition('(1)^3')), 
                      (VectorPartition('(1)^2'), VectorPartition('(2)(1)^2')),
                      (VectorPartition('(3)(2)(1)'), VectorPartition('(1)(1)(1)'))]

        for vp1, vp2 in test_cases:
            p1 = vp1.expand_monomial(R1)
            p2 = vp2.expand_monomial(R2)
            self.assertEqual(reynolds_monomial(R(p1) * R(p2)), vp1.monomial_restricted_product(vp2, 2, 1, 1), 'vp1={} vp2={}'.format(vp1, vp2))
            self.assertEqual(reynolds_monomial(R(p1) * R(p2)), vp2.monomial_restricted_product(vp1, 2, 1, 1), 'vp1={} vp2={}'.format(vp1, vp2))

    def test_monomial_restricted_product_against_expansion222(self):
        from sage.rings.all import QQ
        R = QQ['x0,x1,x2,x3,x4,x5']
        R1 = QQ['x0,x1,x2,x3']
        R2 = QQ['x0,x1,x4,x5']

        test_cases = [(VectorPartition(''), VectorPartition('(2)(1)^2')),
                      (VectorPartition('(3)(1)'), VectorPartition('')),
                      (VectorPartition('(1)^3'), VectorPartition('(1)^2')), 
                      (VectorPartition('(3)(2)(1)^2'), VectorPartition('(1)^3'))]

        for vp1, vp2 in test_cases:
            p1 = vp1.expand_monomial(R1)
            p2 = vp2.expand_monomial(R2)
            self.assertEqual(reynolds_monomial(R(p1) * R(p2)), vp1.monomial_restricted_product(vp2, 2, 2, 2), 'vp1={} vp2={}'.format(vp1, vp2))
            self.assertEqual(reynolds_monomial(R(p1) * R(p2)), vp2.monomial_restricted_product(vp1, 2, 2, 2), 'vp1={} vp2={}'.format(vp1, vp2))

    def test_wreath_monomial_product_against_expansion(self):
        from sage.rings.rational_field import QQ
        R = self.polynomial_ring(2, 4)
        pps = [p for n in range(1, 4) for p in partition_partitions_d_n(2, n)]
        for vp1, vp2 in itertools.product(pps, repeat=2):
            ans1 = vp1.expand_wreath_monomial(R) * vp2.expand_wreath_monomial(R)
            ans2 = sum(coeff * vp.expand_wreath_monomial(R) for vp, coeff in vp1.wreath_monomial_product(vp2).items()) 
            self.assertEqual(ans1, ans2)

    def test_powersum_projection1(self):
        from sage.rings.rational_field import QQ
        R1 = self.polynomial_ring(1, 1)
        R2 = self.polynomial_ring(1, 2)
        R3 = self.polynomial_ring(1, 3)
        R4 = self.polynomial_ring(1, 4)
        R = [None, R1, R2, R3, R4]
        vps = [VectorPartition('(4)(2)'), VectorPartition('(5)'), VectorPartition('(2)^2(1)')]
        for (a, b, c) in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 2, 3), (1, 1, 1)]:
            dic = {vps[0]: QQ(a), vps[1]: QQ(b), vps[2]: QQ(c)}
            for n in range(4, 0, -1):
                pp = powersum_projection(dic, n)
                self.assertTrue(all(sum(part) <= n for vp in pp for part, mult in vp.factored()))
                ans1 = sum(coeff * vp.expand_powersum(R[n]) for vp, coeff in dic.items())
                ans2 = sum(coeff * vp.expand_powersum(R[n]) for vp, coeff in pp.items())
                self.assertEqual(ans1, ans2, 'a={} b={} c={}'.format(a, b, c))

    def test_powersum_projection2(self):
        from sage.rings.rational_field import QQ
        R1 = self.polynomial_ring(2, 1)
        R2 = self.polynomial_ring(2, 2)
        R3 = self.polynomial_ring(2, 3)
        R = [None, R1, R2, R3]
        vps = [VectorPartition('(2,2)(1,0)'), VectorPartition('(4,3)'), VectorPartition('(2,1)(1,2)')]
        for (a, b, c) in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 2, 3), (1, 1, 1)]:
            dic = {vps[0]: QQ(a), vps[1]: QQ(b), vps[2]: QQ(c)}
            for n in range(3, 0, -1):
                pp = powersum_projection(dic, n)
                self.assertTrue(all(sum(part) <= n for vp in pp for part, mult in vp.factored()))
                ans1 = sum(coeff * vp.expand_powersum(R[n]) for vp, coeff in dic.items())
                ans2 = sum(coeff * vp.expand_powersum(R[n]) for vp, coeff in pp.items())
                self.assertEqual(ans1, ans2, 'a={} b={} c={}'.format(a, b, c))

if __name__ == '__main__':
    unittest.main(verbosity=2)
