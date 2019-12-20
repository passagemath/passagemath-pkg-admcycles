def exp_tests():
    """
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((4,))])
        sage: X.common_degenerations(((7,0),0),((5,0),1))
        []
        sage: X.cnb(((5, 0), 1),((5, 0), 1))
        ELGTautClass(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[[]],xi_top=None),psi_list=[(1, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[[]],xi_top=None),enh_profile=((5, 0), 1),leg_dict={1: 1, 3: 1})), (-2, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((4,))],res_cond=[[]],xi_top=None),enh_profile=((5, 0), 1),leg_dict={3: 2}))])
    """
    pass

def meromorphic_tests():
    """
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((1,1,1,1,-6))])
        sage: x=X.cnb(((0,),0),((0,),0)); print(x)
        Tautological class on Stratum: (1, 1, 1, 1, -6)
        with residue conditions: [(0, 4)]
        xi_top = None:
        -1 * Psi class 7 with exponent 1 on level 1 *
        Graph ((0,), 0) +

        sage: x.evaluate()
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_4^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        -1
        sage: X.xi^2
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[[(0, 4)]],xi_top=None)...
        Choosing leg 4 (of order -6) because it never appears on bottom level.
        ELGTautClass(X=GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[[(0, 4)]],xi_top=None),psi_list=[(25, AdditiveGenerator(X=GeneralisedStratum(sig_list=[Signature((1, 1, 1, 1, -6))],res_cond=[[(0, 4)]],xi_top=None),enh_profile=((), 0),leg_dict={5: 2}))])
        sage: (X.xi^2).evaluate()
        DS: Graph :      [0] [[1, 2, 3, 4, 5]] []
        Polynomial : 1*psi_5^2
        Stratum_class: Graph :      [0] [[1, 2, 3, 4, 5]] []
        Polynomial : 1*
        Product: 1
        25

        sage: X=GeneralisedStratum([Signature((-2,-2,-2,-2,6))])
        sage: (X.xi^X.dim()).evaluate()
        Applying Adrien's relation to express xi for GeneralisedStratum(sig_list=[Signature((-2, -2, -2, -2, 6))],res_cond=[[(0, 0), (0, 1), (0, 2), (0, 3)]],xi_top=None)...
        Choosing leg 3 (of order -2), because it only appears on bottom 4 out of 13 times.
        DS: Graph :      [0] [[1, 2, 3, 4, 5]] []
        Polynomial : 1*psi_4^2
        Stratum_class: Graph :      [0] [[1, 2, 3, 4, 5]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_3^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_4^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_3^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_4^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_3^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_4^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*psi_4^1
        Stratum_class: Graph :      [0] [[1, 2, 3, 4]] []
        Polynomial : 1*
        Product: 1
        DS: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Stratum_class: Graph :      [0] [[1, 2, 3]] []
        Polynomial : 1*
        Product: 1
        30
    """
    pass