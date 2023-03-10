r"""
TODO: turn this into proper unittest


sage: from admcycles.decorated_graph import DecoratedGraph, stable_graphs
sage: from admcycles.decorated_graph_polynomial import Exponent, exponents_mod_automorphism
sage: from admcycles.admcycles import Pixtongraph, Graphtodecstratum
sage: from admcycles.DR.graph import decorate
sage: from admcycles.moduli import get_moduli, MODULI_SM, MODULI_RT, MODULI_CT, MODULI_ST
sage: def pixton_exponents(g, d):
....:     pg = Pixtongraph(g.to_labelled())
....:     graph_list = [[], [], [], []]
....:     graph_list[get_moduli(g.moduli(), DRpy=True)].append(pg)
....:     ans = decorate(graph_list, d)
....:     for mod in range(len(ans)):
....:         for i in range(len(ans[mod])):
....:             ds = Graphtodecstratum(ans[mod][i])
....:             assert len(ds.poly.coeff) == len(ds.poly.monom) == 1
....:             ans[mod][i] = Exponent.from_kappa_psi_monomial(ds.gamma, ds.poly.monom[0])
....:     return ans

sage: for (g, n) in [(0, 3), (0, 4), (1, 1), (0, 5), (1, 2), (0, 6), (1, 3), (2, 0), (2, 1), (3, 0)]:
....:     for stg in flatten(stable_graphs(g, n)):
....:         for d in range(3*g - 3 + n + 1):
....:             ans1 = [len(list(exponents_mod_automorphism(stg, d, d, moduli=mod))) for mod in [MODULI_SM, MODULI_RT, MODULI_CT, MODULI_ST]]
....:             ans2 = list(map(len, pixton_exponents(stg, d)))
....:             ans2 = [sum(ans2[:i+1]) for i in range(4)]
....:             assert ans1 == ans2, (g, ans1, ans2)
"""

import unittest

from admcycles.decorated_graph_polynomial import Exponent, DecoratedGraphPolynomial, kappa_monomial, psi_edge_monomial

class TestExponent(unittest.TestCase):
    def test_kappa_psi_monomial(self):
        from admcycles.DR import all_strata
        from admcycles.admcycles import Graphtodecstratum
        for (g, n, r) in [(0, 5, 1), (0, 5, 2),
                          (0, 6, 1), (0, 6, 2), (0, 6, 3),
                          (1, 1, 1),
                          (1, 2, 1), (1, 2, 2),
                          (2, 0, 1), (2, 0, 2), (2, 0, 3),
                          (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4)]:
            for l in all_strata(g, r, tuple(range(1, n + 1))):
                ds = Graphtodecstratum(l)
                if not ds.poly.monom:
                    continue
                if len(ds.poly.monom) != 1 or len(ds.poly.coeff) != 1 or ds.poly.coeff[0] != 1:
                    raise RuntimeError
                stgraph = ds.gamma
                exp = Exponent.from_kappa_psi_monomial(ds.gamma, ds.poly.monom[0])
                kpmonom = exp.kappa_psi_monomial(stgraph)

                self.assertEqual(ds.poly.monom[0], kpmonom)

class TestDecoratedGraphPolynomial(unittest.TestCase):
    pass

if __name__ == '__main__':
    unittest.main(verbosity=2)
