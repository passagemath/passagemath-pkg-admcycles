from __future__ import print_function
from __future__ import print_function

from itertools import product

from sage.rings.rational_field import QQ # pylint: disable=import-error
from sage.arith.functions import lcm # pylint: disable=import-error
from sage.arith.misc import gcd # pylint: disable=import-error

from admcycles.diffstrata.levelstratum import GeneralisedStratum
from admcycles.diffstrata.sig import Signature

def exp_tests():
    """
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((4,))])
        sage: X.common_degenerations(((7,0),0),((5,0),1))
        []
        sage: X.cnb(((5, 0), 1),((5, 0), 1))  # broken: # doctest: +SKIP
        ELGTautClass(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[],xi_top=None),psi_list=[(1, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[],xi_top=None),enh_profile=((5, 0), 1),leg_dict={1: 1, 3: 1})), (-2, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[],xi_top=None),enh_profile=((5, 0), 1),leg_dict={3: 2}))])
    """
    pass

def meromorphic_tests():
    """
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((1,1,1,1,-6))])
        sage: x=X.cnb(((0,),0),((0,),0)); print(x)
        Tautological class on Stratum: (1, 1, 1, 1, -6)
        with residue conditions: []
        xi_top = None:
        -1 * Psi class 7 with exponent 1 on level 1 *
        Graph ((0,), 0) +

        sage: x.evaluate(quiet=True)
        -1
        sage: X.xi^2
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[],xi_top=None)...
        Choosing leg (0, 4) (of order -6) because it never appears on bottom level.
        ELGTautClass(X=GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[],xi_top=None),psi_list=[(25, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[],xi_top=None),enh_profile=((), 0),leg_dict={5: 2}))])
        sage: (X.xi^2).evaluate(quiet=True)
        25

        sage: X=GeneralisedStratum([Signature((-2,-2,-2,-2,6))])
        sage: (X.xi^X.dim()).evaluate(quiet=True)
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((-2, -2, -2, -2, 6))],res_cond=[],xi_top=None)...
        Choosing leg (0, 3) (of order -2), because it only appears on bottom 4 out of 13 times.
        30

        Testing normal bundles:

        sage: X=GeneralisedStratum([Signature((2,2,-2))])
        sage: td0 = X.taut_from_graph((0,))
        sage: td1 = X.taut_from_graph((1,))
        sage: td4 = X.taut_from_graph((4,))
        sage: td5 = X.taut_from_graph((5,))
        sage: td8 = X.taut_from_graph((8,))
        sage: assert td0^2*td1 == td0*td1*td0
        sage: assert td0^2*td5 == td0*td5*td0
        sage: assert td0^2*td8 == td0*td8*td0
        sage: assert td8^2*td4 == td8*td4*td8

    """
    pass

def gengenustwotests():
    """
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((2,))])
        sage: (X.xi^X.dim()).evaluate(quiet=True)
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((2,))],res_cond=[],xi_top=None)...
        Choosing leg (0, 0) (of order 2), because it only appears on bottom 2 out of 2 times.
        -1/640

        sage: X=GeneralisedStratum([Signature((1,1))])
        sage: at1 = X.taut_from_graph((1,))
        sage: at2 = X.taut_from_graph((2,))
        sage: at1^2*at2 == at1*at2*at1
        True
        sage: (at1+at2)^3*at2 == at1^3*at2 + 3*at1^2*at2*at2  + 3*at1*at2^2*at2 + at2^3*at2
        True
        sage: (at1+at2)^4 == at1^4 + 4*at1^3*at2 + 6*at1^2*at2^2 + 4*at1^1*at2^3 + at2^4
        True
        sage: (X.xi^X.dim()).evaluate(quiet=True)
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((1, 1))],res_cond=[],xi_top=None)...
        Choosing leg (0, 1) (of order 1), because it only appears on bottom 4 out of 4 times.
        0
        sage: psi1 = AdditiveGenerator(X,((),0),{1:1}).as_taut()
        sage: (X.xi^3*psi1).evaluate(quiet=True)
        -1/360
    """
    pass

def genusthreetests():
    """
    Testing Normal bundles in min stratum (4):

    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((4,))])

        sage: td0=X.taut_from_graph((0,))
        sage: td7=X.taut_from_graph((7,))

        sage: assert td7^2*td0 == td7*td0*td7
        sage: assert td0^2*td7 == td0*td7*td0

        sage: cnb1 = X.cnb(((2,),0),((2,),0),long_leg=1)
        sage: cnb2 = X.cnb(((2,),0),((2,),0),long_leg=0)
        sage: td4wp=AdditiveGenerator(X,((4,),0),{1:2}).as_taut()

        sage: assert (cnb1*td4wp).evaluate(quiet=True) == 0
        sage: assert (cnb2*td4wp).evaluate(quiet=True) == 0

        sage: (X.xi_with_leg(quiet=True)^X.dim()).evaluate(quiet=True)  # long time  # optional - local
        305/580608
    """
    pass

def genusfourtests():
    """
    Tests in H(6):

    EXAMPLES ::

        sage: from admcycles.diffstrata import *

        sage: X6=GeneralisedStratum([Signature((6,))])
        sage: AG3 =AdditiveGenerator(X6,((3,),0)).as_taut()
        sage: AG22=AdditiveGenerator(X6,((22,),0)).as_taut()
        sage: NB1 = X6.cnb(((3,),0),((3,),0),((),0),long_leg=1)
        sage: NB2 = X6.cnb(((3,),0),((3,),0),((),0),long_leg=2)

        sage: assert NB1*AG22 == NB2*AG22
    """
    pass

class BananaSuite(GeneralisedStratum):
    def __init__(self,k):
        self._k = k
        self._X = GeneralisedStratum([Signature((k,1,-k-1))])
    
    def D(self,i,a=1):
        if i == 1:
            for b,B in enumerate(self._X.bics):
                v = B.LG.verticesonlevel(0)[0]
                if (B.LG.genus(v) == 0 and 
                    len(B.LG.ordersonvertex(v)) == 3 and
                    len(B.LG.edges) == 2 and
                    a in B.LG.prongs.values()):
                    assert -self._k-1 in B.LG.ordersonvertex(v),\
                        "%r" % B
                    return self._X.taut_from_graph((b,))
        elif i == 2:
            for b,B in enumerate(self._X.bics):
                v = B.LG.verticesonlevel(0)[0]
                if (B.LG.genus(v) == 1 and len(B.LG.ordersonvertex(v)) == 2):
                    assert -self._k-1 in B.LG.ordersonvertex(v),\
                        "%r" % B
                    return self._X.taut_from_graph((b,))
        elif i == 3:
            for b,B in enumerate(self._X.bics):
                v = B.LG.verticesonlevel(0)[0]
                if (B.LG.genus(v) == 1 and len(B.LG.ordersonvertex(v)) == 1):
                    return self._X.taut_from_graph((b,))
        elif i == 4:
            for b,B in enumerate(self._X.bics):
                v = B.LG.verticesonlevel(-1)[0]
                if (B.LG.genus(v) == 1 and len(B.LG.ordersonvertex(v)) == 2):
                    return self._X.taut_from_graph((b,))
        elif i == 5:
            for b,B in enumerate(self._X.bics):
                v = B.LG.verticesonlevel(0)[0]
                if (B.LG.genus(v) == 0 and 
                    len(B.LG.ordersonvertex(v)) == 4 and 
                    len(B.LG.edges) == 2 and
                    a in B.LG.prongs.values()):
                    assert -self._k-1 in B.LG.ordersonvertex(v),\
                        "%r" % B
                    return self._X.taut_from_graph((b,))
        else:
            return None
    
    def check(self,quiet=False):
        # Check prop 11.1
        check_list = []
        def delta(k,a):
            if a == k/2:
                return QQ(1)/QQ(2)
            else:
                return 1
        for a in range(1,self._k+1):
            si = (self.D(1,a)**2).evaluate(quiet=True)
            rhs = -QQ(delta(self._k+1,a)*self._k*gcd(a,self._k+1-a))/QQ(lcm(a,self._k+1-a))
            check_list.append(si == rhs)
            if not quiet:
                print("D(1,%r)^2 = %r, RHS = %r" % (a,si,rhs))
            # print("Normal bundle:")
            # for ec_val in [None,'rat_auto','ge','delta_as_bic','added_edges','sf_quot']:
            #     if ec_val is None:
            #         print("error_coeff = best guess: ",end='')
            #     else:
            #         print(ec_val,end=' ')
            #     # ep = self.D(1,a).psi_list[0][1].enh_profile
            #     print(self._X.intersection(self.D(1,a),self.D(1,a),cnb_ec=ec_val).evaluate(quiet=True))
        for a in range(1,self._k):
            si = (self.D(5,a)**2).evaluate(quiet=True)
            rhs = -QQ(delta(self._k,a)*(self._k+1)*gcd(a,self._k-a))/QQ(lcm(a,self._k-a))
            check_list.append(si == rhs)
            if not quiet:
                print("D(5,%r)^2 = %r, RHS = %r" % (a,si,rhs))
            # print("Normal bundle:")
            # for ec_val in [None,'rat_auto','ge','delta_as_bic','added_edges','sf_quot']:
            #     if ec_val is None:
            #         print("error_coeff = best guess: ",end='')
            #     else:
            #         print(ec_val,end=' ')
            #     # ep = self.D(5,a).psi_list[0][1].enh_profile
            #     print(self._X.intersection(self.D(5,a),self.D(5,a),cnb_ec=ec_val).evaluate(quiet=True))
        return all(check_list)

    def banana_tests(self):
        """
        EXAMPLES ::

            sage: from admcycles.diffstrata.tests import BananaSuite
            sage: B=BananaSuite(2)
            sage: B.check(quiet=True)
            True
            sage: (B._X.xi**2).evaluate(quiet=True) == QQ(2**4 - 1)/QQ(24)
            Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((2, 1, -3))],res_cond=[],xi_top=None)...
            Choosing leg (0, 2) (of order -3), because it only appears on bottom 1 out of 5 times.
            True
            sage: assert((B._X.xi_with_leg(quiet=True)*B.D(5,1)).evaluate(quiet=True) == \
                          B._X.xi_at_level(0,((4,),0),quiet=True).evaluate(quiet=True) == -1)
            sage: assert(B._X.xi_at_level(0,((4,),0),leg=3,quiet=True).evaluate(quiet=True) == -1)

            sage: B=BananaSuite(5)
            sage: B.check(quiet=True)
            True
            sage: B=BananaSuite(5)
            sage: (B._X.xi**2).evaluate(quiet=True) == QQ(5**4 - 1)/QQ(24)
            Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((5, 1, -6))],res_cond=[],xi_top=None)...
            Choosing leg (0, 2) (of order -6), because it only appears on bottom 1 out of 8 times.
            True

            sage: B=BananaSuite(6)
            sage: assert((B._X.xi_with_leg(quiet=True)*B.D(5,2)).evaluate(quiet=True) == \
                          B._X.xi_at_level(0,((7,),0),leg=1,quiet=True).evaluate(quiet=True) == \
                          B._X.xi_at_level(0,((7,),0),leg=2,quiet=True).evaluate(quiet=True) == \
                          B._X.xi_at_level(0,((7,),0),leg=3,quiet=True).evaluate(quiet=True) == \
                          B._X.xi_at_level(0,((7,),0),leg=4,quiet=True).evaluate(quiet=True) == -12)

            sage: B=BananaSuite(10)
            sage: B.check(quiet=True)
            True
            sage: (B._X.xi**2).evaluate(quiet=True) == QQ(10**4 - 1)/QQ(24)
            Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((10, 1, -11))],res_cond=[],xi_top=None)...
            Choosing leg (0, 2) (of order -11), because it only appears on bottom 1 out of 13 times.
            True
        """
        pass

def rGRCtests():
    """
    Test the surjectivity of the _to_bic maps.

    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((2,2,-2))])
        sage: assert all(set(X.DG.top_to_bic(i).keys()) == set(range(len(X.bics[i].level(0).bics))) for i in range(len(X.bics)))
        sage: assert all(set(X.DG.bot_to_bic(i).keys()) == set(range(len(X.bics[i].level(1).bics))) for i in range(len(X.bics)))
    """
    pass

def middle_level_degeneration(sig):
    """
    Check if gluing in middle bics gives (at least as a set) all length three profiles.
    
    Maybe think of some more sophisticated test...

    Args:
        sig (tuple): Signature tuple.

    EXAMPLES ::

        sage: from admcycles.diffstrata.tests import middle_level_degeneration
        sage: middle_level_degeneration((1,1))
        sage: middle_level_degeneration((2,2,-2))
        sage: middle_level_degeneration((4,))
        sage: middle_level_degeneration((2,2,2,-6))
    """
    X = GeneralisedStratum([Signature(sig)])
    three_level_graphs = X.enhanced_profiles_of_length(2)
    four_level_profiles_set = set(X.lookup_list[3])
    seen = set()
    for ep in three_level_graphs:
        p, _i = ep
        for b in X.DG.middle_to_bic(ep).values():
            seen.add((p[0],b,p[1]))
    assert seen == four_level_profiles_set

def leg_test(sig,quiet=False):
    """
    Tests on each dimension 1 graphs of the stratum with signature sig:
    We test on each one-dimensional level if the evaluation of the xi glued in at
    that level is the same (for every leg!) as the product of the graph with xi on
    the whole stratum.
    
    Args:
        sig (tuple): Signature of a stratum.
        quiet (bool, optional): No output. Defaults to False.

    EXAMPLES ::

        sage: from admcycles.diffstrata.tests import leg_test
        sage: leg_test((6,1,-7),quiet=True)
        sage: leg_test((3,-1,-2),quiet=True)
        sage: leg_test((1,1),quiet=True)
        sage: leg_test((2,2,-2),quiet=True)  # long time
    """
    X=GeneralisedStratum([Signature(sig)])
    d = X.dim() - 1  # codim
    for p in X.lookup_list[d]:
        components = X.lookup(p)
        for i, B in enumerate(components):
            enh_profile = (p,i)
            global_xi_prod = (X.xi_with_leg(quiet=True)*X.taut_from_graph(p,i)).evaluate(quiet=True)
            top_dim = X.lookup_graph(*enh_profile).level(0).dim()
            if not quiet:
                print("Graph %r: xi evaluated: %r (dim of Level 0: %r)" % (enh_profile,global_xi_prod,top_dim))
            if top_dim == 0:
                assert global_xi_prod == 0
            for l in range(d):
                L = B.level(l)
                if L.dim() != 1:
                    continue
                first = None
                for leg in L.leg_dict:
                    level_xi_prod = X.xi_at_level(l,(p,i),leg=leg,quiet=True).evaluate(quiet=True)
                    if not first:
                        first = level_xi_prod
                    if not quiet:
                        print("level: %r, leg: %r, xi ev: %r" % (l, leg, level_xi_prod))
                    if quiet:
                        assert first == level_xi_prod
                        if l == 0:
                            assert global_xi_prod == level_xi_prod

def stratumclasstests():
    """
    Tests of stratum class calculations.

    EXAMPLES ::

        sage: from admcycles.diffstrata import *

        sage: X=GeneralisedStratum([Signature((23,5,-13,-17))])
        sage: assert X.res_stratum_class([(0,2)]).evaluate(quiet=True) == 5
    """
    pass

def commutativity_check(sig):
    X=GeneralisedStratum([Signature(sig)])
    n = X.dim()
    for T in product(range(len(X.bics)),repeat=n):
        print("Starting IPs")
        print(T)
        PR = X.taut_from_graph((T[0],))
        RP = X.taut_from_graph((T[-1],))
        for i in range(1,n):
            PR *= X.taut_from_graph((T[i],))
            RP *= X.taut_from_graph((T[-1-i],))
        print(T[0],T[1])
        RP = RP.evaluate(quiet=True)
        PR = PR.evaluate(quiet=True)
        if PR - RP != 0:
            print(T, " gives ",PR-RP)
            raise RuntimeError

def c2_banana_tests(k):
    X=GeneralisedStratum([Signature((-k-1,k,1))])
    assert (X.c2_E).evaluate(quiet=True) == QQ(k*(k+1))/QQ(6)
    return (X.c2_E).evaluate(quiet=True) - QQ(1)/QQ(2)*(X.c1_E**2 + (-2)*X.ch2_E).evaluate(quiet=True)

def c2_test(sig):
    X=GeneralisedStratum([Signature(sig)])
    return (X.c2_E).evaluate(quiet=True) - QQ(1)/QQ(2)*(X.c1_E**2 + (-2)*X.ch2_E).evaluate(quiet=True)