from __future__ import print_function

from collections import defaultdict
from itertools import product
from copy import deepcopy

import sys

from sage.rings.rational_field import QQ # pylint: disable=import-error
from sage.combinat.integer_vector_weighted import WeightedIntegerVectors  # pylint: disable=import-error
from sage.geometry.polyhedron.constructor import Polyhedron  # pylint: disable=import-error
from sage.matrix.constructor import Matrix  # pylint: disable=import-error
from sage.modules.free_module_element import free_module_element  # pylint: disable=import-error

from admcycles.diffstrata.generalisedstratum import Stratum, GeneralisedStratum
from admcycles.diffstrata.embeddedlevelgraph import EmbeddedLevelGraph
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

def find_f_curves(B):
    """
    Search for potential f-curves in B.

    We start with lowest dimension graphs and check if we can
    add psi classes to obtain an f-curve.

    Args:
        B (GeneralisedStratum): Stratum we are searching

    Returns:
        list: list of tuples (ep, psi, G) where
            * ep is an enhanced profile in B
            * psi is a psi_list on ep
            * G is the ELG corresponding to ep
    """
    print('Searching Stratum %r of dimension %r' % (B, B.dim()))
    interesting = []
    for profiles in reversed(B.lookup_list):
        for ep in B.enhanced_profiles_of_length(len(profiles[0])):
            c = FCurveChecker(B, ep)
            if c.is_interesting:
                interesting.append((ep, c.psi_list, c.G))
                print('%r is interesting: %r on %r' % interesting[-1])
    return interesting

def f_matrix(B, f_curves=None):
    """
    The intersection matrix with rows f-curves and cols BICs.

    Args:
        B (GeneralisedStratum): Stratum we are in

    Returns:
        list: matrix as list of lists
    """
    if f_curves is None:
        f_curves = find_f_curves(B)
    ROWS = len(f_curves)
    COLS = len(B.bics)
    M = [[0 for _ in range(COLS)] for _ in range(ROWS)]
    print("Calculating entries ...", end=' ')
    sys.stdout.flush()
    for r in range(ROWS):
        for c in range(COLS):
            ep, psi, G = f_curves[r]
            FC = B.additive_generator(ep, psi)
            D = B.taut_from_graph((c,))
            print('(%r, %r)' % (r, c), end=' ')
            sys.stdout.flush()
            M[r][c] = (FC*D).evaluate()
    print()
    return M

def f_cone(B, M=None):
    """
    The f-cone of B, i.e. the cone of coefficients such that
    all BICs intersect all f-curves positively.

    Args:
        B (GeneralisedStratum): Stratum we are in

    Returns:
        Sage Polyhedron: solution of the system of inequalities
            determined by f_matrix
    """
    if M is None:
        M = f_matrix(B)
    M = deepcopy(M)
    # all positive:
    diag = [[1 if col == row else 0 for col in range(len(M[0]))] for row in range(len(M))]
    M.extend(diag)
    # add 0's:
    # sage inequalities are in the format [b, a_1,...,a_n] (-> a_1 x_1 + ... + a_n x_n >= b)
    newM = [[0] + row for row in M]
    return Polyhedron(ieqs=newM)

class FCurveChecker:
    """
    Class to check if a graph can give an F-curve (by appropriate
    distribution of psi monomials).
    """
    def __init__(self, B, enh_profile):
        """
        Check if enh_profile can give an F-curve.

        The result is stored in self.is_interesting.

        If a degeneration gives one, is_interesting is False.

        Args:
            B (GeneralisedStratum): Enveloping stratum
            enh_profile (tuple): enhanced profile in B.
        """
        self.B = B  # Stratum
        self.enh_profile = enh_profile
        self.G = B.lookup_graph(*enh_profile)
        self.is_interesting = None
        self.psi_list = {}
        self.is_f_contractable()
        # clean psis:
        self.psi_list = {k : v for k, v in self.psi_list.items() if v != 0}

    def is_f_contractable(self):
        """
        We go through the levels of self.G determining the
        maximum-degree psi-monomial on each level.

        If we determine that the graph is not interesting,
        we stop.
        """
        for l in range(self.G.number_of_levels):
            L = self.G.level(l)
            psis = self.split_psis_on_level(L)
            if self.is_interesting is False:
                return
            self.psi_list.update(self.convert_psis(psis, L))
        if self.is_interesting is None:
            self.is_interesting = False

    def split_psis_on_level(self, L):
        """
        Distribute the maximum psi powers onto L.

        In the process we anser is_interesting for this level.

        More precisely:
            * is_interesting is True if the level splits.
            * is_interesting is False if the level 'triple splits'
                or splitting occured on a higher level (it already
                was True), as a degeneration of this graph should
                already have been found.
            * is_interesting is untouched if the level does not split.

        Args:
            L (LevelStratum): level of self.G

        Returns:
            dict: maximal psi dict on L, None if splitting already
                occured on higher level.
        """
        splitting = split_stratum(L)
        if splitting is None:
            return max_psi_stratum(L)
        b, top, bot = splitting
        if self.is_interesting is True:
            # splitting on higher level: graph must have been seen before!
            self.is_interesting = False
            return
        if split_stratum(top) or split_stratum(bot):
            # at least triple split: graph must have been seen before!
            self.is_interesting = False
            return
        self.is_interesting = True
        top_psis = max_psi_stratum(top)
        psis = self.convert_psis(top_psis, top)
        bot_psis = max_psi_stratum(bot)
        psis.update(self.convert_psis(bot_psis, bot))
        # now psis is a dictionary of legs the edge-less bic in L
        # to be safe, we make sure the numbering of legs has not
        # changed with regard to smooth_LG:
        return {L.smooth_LG.dmp_inv[b.dmp[leg]] : exp
                for leg, exp in psis.items()}

    def convert_psis(self, psis, L):
        """
        Convert the psi dict on level L of some graph G into a psi dict on G.

        Args:
            psis (dict): dict L.smooth_LG legs -> exponents
            L (LevelStratum): Level of Graph G

        Returns:
            dict: dict legs of G -> exponents
        """
        return {L.inv_leg_dict[L.smooth_LG.dmp[leg]] : exp 
                for leg, exp in psis.items()}

class FSuite:
    def __init__(self, sig):
        self.B = Stratum(sig)
        self.l_vec = free_module_element([b.ell for b in self.B.bics])
        self.one_vec = free_module_element([1 for b in self.B.bics])
        self.f_curves = find_f_curves(self.B)
        self.f_curves_AG = [self.B.additive_generator(*self.f_curves[i][:2]) 
                                for i in range(len(self.f_curves))]
        self.M = f_matrix(self.B, self.f_curves)
        if not self.M:
            print("No curves found!")
        self.P = f_cone(self.B, self.M)
        self.matM = Matrix(self.M)
        self.ray_sum = sum(free_module_element(r) for r in self.P.rays_list())
    
    def print_zero_curves(self):
        zero_curves = []
        for i, val in enumerate(self.matM * self.l_vec):
            if val == 0:
                print('Curve from %r gives 0' % (self.f_curves[i][0],))
                zero_curves.append(self.f_curves[i])
        return zero_curves

    def L_intersections(self):
        values = self.matM * self.l_vec
        bad_count = 0
        for j, AG in enumerate(self.f_curves_AG):
            k = len(AG.enh_profile[0])  # level crossings = length of profile
            # find one-dimensional level
            for i in range(k + 1):
                if AG.level_dim(i) - AG.degree_on_level(i) == 1:
                    break
            else:
                raise RuntimeError('Curve %r has no 1-dim level!' % AG)
            val = values[j]
            if i == k or i == 0:
                if val > 0:
                    print('Good: ', end='')
                else:
                    print('Bad: ', end='')
                    bad_count += 1
            else:  # i != 0:
                if val == 0:
                    print('Good: ', end='')
                else:
                    print('Bad: ', end='')
                    bad_count += 1
            print('Curve %r with %r level-crossings: level %r is 1-dim, evaluates to %r' % (j, k, i, val))
        print('%r bad cases' % bad_count)
    
    def shared_bics(self):
        values = self.matM * self.l_vec
        zero_curves = [i for i, v in enumerate(values) if v == 0]
        for i in zero_curves:
            ag = self.f_curves_AG[i]
            # find one-dimensional level
            for i in range(len(ag.enh_profile[0]) + 1):
                if ag.level_dim(i) - ag.degree_on_level(i) == 1:
                    break
            else:
                raise RuntimeError('Curve %r has no 1-dim level!' % ag)
            # to find the degenerations, we glue calL into the graph
            # then pull back the psis to kill the components we are
            # not interested in:          
            deg = self.B.calL(ag.enh_profile, i)
            for c, a in deg.psi_list:
                # add the psis:
                pullback = ag.pull_back(a.enh_profile)
                if pullback == self.B.ZERO:
                    continue
                # choose first one, doesn't matter
                ep = pullback.psi_list[0][1].enh_profile
                bic_diff = set(ep[0]) - set(ag.enh_profile[0])
                if not bic_diff:
                    continue
                bic = bic_diff.pop()
                for j in zero_curves:
                    new_ag = self.f_curves_AG[j]
                    new_ep = new_ag.enh_profile
                    if bic in new_ep[0]:
                        print('BIC %r appears in product of %r and calL but also in profile of curve %r' % (bic, ag, new_ag))

                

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
        tuple: tuple the BIC and strata (B, B.top, B.bot) describing the splitting or
            None if no splitting exists.
    
    EXAMPLES:

        sage: from admcycles.diffstrata import *
        sage: from admcycles.diffstrata.positivity import split_stratum
        sage: split_stratum(GeneralisedStratum([Signature((0,)),Signature((0,))]))
        (EmbeddedLevelGraph(LG=LevelGraph([1, 1],[[1], [2]],[],{...},[0, -1],True),dmp={...},dlevels={...}),
        LevelStratum(sig_list=[Signature((0,))],res_cond=[],leg_dict={1: (0, 0)}),
        LevelStratum(sig_list=[Signature((0,))],res_cond=[],leg_dict={2: (0, 0)}))
        sage: split_stratum(GeneralisedStratum([Signature((2,))]))
        sage: split_stratum(GeneralisedStratum([Signature((4,-2,-2,-2)),Signature((4,-2,-2,-2))], res_cond=[[(0,2),(1,2)]]))
        (EmbeddedLevelGraph(LG=LevelGraph([0, 0],[[1, 2, 3, 4], [5, 6, 7, 8]],[],{...},[0, -1],True),dmp={...},dlevels={...}),
        LevelStratum(sig_list=[Signature((4, -2, -2, -2))],res_cond=[[(0, 2)]],leg_dict={...}),
        LevelStratum(sig_list=[Signature((4, -2, -2, -2))],res_cond=[],leg_dict={...}))
        sage: split_stratum(GeneralisedStratum([Signature((2, -2, -2)), Signature((1, 1, -2, -2))],[[(0, 2), (1, 2)], [(0, 1), (1, 3)]]))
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
        new_levels = [internal_bot if v in top_vertices else internal_top 
                        for v in range(len(b.LG.genera))]
        new_vertices = deepcopy(b.LG.genera)
        new_legs = deepcopy(b.LG.legs)
        new_edges = []
        new_poleorders = deepcopy(b.LG.poleorders)
        new_LG = LevelGraph(new_vertices,new_legs,new_edges,new_poleorders,new_levels)
        new_ELG = EmbeddedLevelGraph(B, new_LG, deepcopy(b.dmp), deepcopy(b.dlevels))
        # check if new graph is legal:
        if new_ELG.is_legal():
            return (b, b.top, b.bot)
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


def kappa_test(sig):
    from admcycles import kappaclass, psiclass, Strataclass
    X = Stratum(sig)
    psi_power = X.dim() - 1
    print('kappa_1: %r' % (X.kappa_1*X.psi(1)**psi_power).evaluate())
    print('kappa_1_dawei: %r' % (X.kappa_1_dawei*X.psi(1)**psi_power).evaluate())
    adm_kappa = kappaclass(1,sum(X._g),X._n) - sum(psiclass(i, sum(X._g), X._n) for i in range(1, X._n + 1))
    print('kappa_adm: %r' % (adm_kappa * psiclass(1, sum(X._g), X._n)**psi_power * Strataclass(sum(X._g), 1, list(sig))).evaluate())
    print('kappa_1_AC: %r'% (X.kappa_1_AC*X.psi(1)**psi_power).evaluate())
    print('kappa_adm: %r' % (kappaclass(1,sum(X._g),X._n) * psiclass(1, sum(X._g), X._n)**psi_power * Strataclass(sum(X._g), 1, list(sig))).evaluate())

def kappa_pushforward_test(sig):
    from admcycles import kappaclass, psiclass, Strataclass
    X = Stratum(sig)
    print("Calculating product of kappa and Stratumclass (in admcycles)...")
    adm_kappa = kappaclass(1,sum(X._g),X._n) - sum(psiclass(i, sum(X._g), X._n) for i in range(1, X._n + 1))
    LHS = adm_kappa * Strataclass(sum(X._g), 1, list(sig))
    for kappa in ['kappa_1', 'kappa_1_dawei', 'kappa_1_dawei_alt']:
        print("Pushing forward %s..." % kappa)
        sys.stdout.flush()
        dskappa = getattr(X, kappa)
        RHS = dskappa.to_prodtautclass().pushforward()
        print("Comparing to admcycles' kappa...", end=' ')
        sys.stdout.flush()
        print((LHS - RHS).is_zero())

def BN_test(sig):
    from admcycles import lambdaclass, Strataclass
    X = Stratum(sig)
    LHS = X.kappa_EKZ * X.xi
    BICsum = X.ELGsum(B.ell * B.bot.kappa_EKZ * X.taut_from_graph((b,)) for b, B in enumerate(X.bics))
    print("Pushing forward kappa_EKZ * xi + sum l * kappa_bot * D_Gamma....")
    sys.stdout.flush()
    ptc = (LHS + BICsum).to_prodtautclass()
    if ptc == 0:
        dLHS = 0
    else:
        dLHS = ptc.pushforward()
    print("Comparing to 12*lambda*stratum - pi_*(D_h)...", end=' ')
    sys.stdout.flush()
    dRHS = 12 * lambdaclass(1,sum(X._g),X._n) * Strataclass(sum(X._g), 1, list(sig)) - X.horizontal_pushforward()
    print((dRHS - dLHS).is_zero())
    LHS = QQ(X.kappa_EKZ)/QQ(X.N) * X.c1_E
    BICsum = X.ELGsum(B.c*X.taut_from_graph((b,)) for b, B in enumerate(X.bics))
    ptc = (LHS + BICsum).to_prodtautclass()
    if ptc == 0:
        dLHS = 0
    else:
        dLHS = ptc.pushforward()
    print("Pushing forward kappa_EKZ/N * omega_log + sum c*D_Gamma....")
    print("Comparing to 12*lambda*stratum - pi_*(D_h)...", end=' ')
    sys.stdout.flush()
    print((dRHS - dLHS).is_zero())

def BN_test2(sig):
    from admcycles import list_strata, irrbdiv, lambdaclass, Strataclass
    from admcycles.admcycles import tautclass
    X = Stratum(sig)
    g = sum(X._g)
    BICsum = X.ELGsum(-B.b * (g+3) * X.taut_from_graph((b,)) for b, B in enumerate(X.bics))
    print("Pushing forward sum b_Gamma * (g+3) D_Gamma....")
    sys.stdout.flush()
    ptc = BICsum.to_prodtautclass()
    if ptc == 0:
        dLHS = 0
    else:
        dLHS = ptc.pushforward()
    print("Comparing to (g+1) pi_*(D_h) - [(g+1) delta_irr - sum 6i(g-i) delta_i] * Strataclass ...", end=' ')
    sys.stdout.flush()
    bdry = 0
    if g > 0:
        bdry += -(g+1) * QQ(1)/QQ(2) * irrbdiv(g, X._n)
    for D in list_strata(g, X._n, 1):  # StableGraphs with 1 edge
        if len(D.genera()) == 1:
            continue
        i = min(D.genera())
        bdry += -6*i*(g-i) * D.to_tautclass()
    # horizontal pushforward needs to distinguish irreducible
    # from compact type (in the meromorphic case)
    terms = []
    for G, t in X._horizontal_pf_iter():
        if len(G.genera()) == 1:
            # irreducible
            terms.append((g+1) * t)
        else:
            assert len(G.genera()) == 2
            # compact type
            i = min(G.genera())
            terms.append(6*i*(g-i) * t)
    dRHS = bdry * Strataclass(sum(X._g), 1, list(sig)) + sum(terms)
    print((dRHS - dLHS).is_zero())




