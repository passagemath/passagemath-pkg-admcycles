# Python 2.7 compatibility:
from __future__ import absolute_import
from __future__ import print_function

from copy import deepcopy

class ELGProdTautClass:
    """
    This is an intermediate object that should only be used to push forward 
    an AdditiveGenerator to admcycles.

    It consists of the individual levels together with the combinatorial
    clutching information (i.e. the edges).
    The residue conditions can then be removed from the levels, resulting
    in a class in a larger stratum. Note that these strata are *no longer*
    clutchable as a level graph, but each summand can be clutched in to
    give a stable graph.

    More precisely: at each level, there is an ELGTautClass in a stratum
    with possibly less residue conditions than the original level.

    We can expand this into a list of ELGProdTautClasses where each level
    has only one summand.

    Once there are no residue conditions remaining, we can convert it to
    an admcycles prodtautclass.
    """
    def __init__(self, AG):
        ELG = AG._G
        if not ELG.LG.underlying_graph.is_connected():
            raise ValueError('Graph %r is not connected!' % ELG)
        self._stgraph = ELG.LG.stgraph
        self.level_classes = [ELG.level(l).ONE for l in range(ELG.number_of_levels)]
        self.edges = ELG.LG.edges[:]
    
    @classmethod
    def fromLevelsEdges(cls, level_classes, edges):
        self._stgraph = None
        self.level_classes = level_classes
        self.edges = edges
    
    def is_zero(self):
        """
        Check if self will push forward to 0, i.e. if a level splits.

        Returns:
            boolean: checked by calling zeroStratumClass for each level.
        """
        return any(T._X.zeroStratumClass() for T in self.level_classes)

    def is_expanded(self):
        """
        Check if all levels are expanded, i.e. only consist of psi-products on the 
        whole stratum.

        Returns:
            boolean: False if any level contains a summand consisting of a 
                non-trivial graph.
        """
        return all(T.is_pure_psi() for T in self.level_classes)
    
    def is_res_cond_free(self):
        """
        Check if any level still has residue conditions.

        Note that we do not check if the residue condition is 'trivial' here
        (i.e. actually changes the dimension of the stratum).

        Returns:
            boolean: True if there are no residue conditions in any level.
                     False if any level has a residue condition.
        """
        return all(not T._X.res_cond for T in self.level_classes)
    
    @property
    def stgraph(self):
        """
        The underlying stable graph of self.

        If self was created from an AdditiveGenerator, this is the underlying stgraph
        of the underlying LevelGraph.

        If we expanded, this needs to be recalculated.
        """
        if self._stgraph is None:
            pass
        return self._stgraph
    
    def remove_res_cond_from_level(self, l):
        """
        Remove residue conditions until the rank drops (or there are none left).

        We replace the level by the stratum with fewer residue conditions and, in
        case the rank dropped, with the product of the stratum class.

        Note that this does *not* ensure that all residue conditions are removed!

        Unless self.level_classes[l] has no residue conditions, it is replaced.

        Args:
            l (int): level number (index of self.level_classes)
        """
        X = self.level_classes[l]._X

        if not X.res_cond:
            return

        if not self.level_classes[l].is_pure_psi():
            print('Cannot remove residue conditions from non-trivial tautclass! Please expand first.')
            return

        try:
            new_leg_dict = deepcopy(X._leg_dict)
        except AttributeError:
            new_leg_dict = {}

        if self.level_classes[l] == X.ZERO:
            new_stratum = LevelStratum(X._sig_list,[],new_leg_dict)
            self.level_classes[l] = new_stratum.ZERO
            return

        # the taut class is at most a psi-product on the level: we capture the exponents.
        psis = self.level_classes[l].psi_list[0][1].leg_dict
        # Create new stratum with one residue condition less:
        new_rc = deepcopy(X._res_cond)
        # conditions from RT:
        RT_M = X.smooth_LG.residue_matrix_from_RT
        # we remove conditions until the rank drops:
        while new_rc:
            lost_cond = new_rc.pop()
            new_M = X.matrix_from_res_conditions(new_rc)
            if new_M:
                full_M = new_M.stack(RT_M)
            else:
                full_M = RT_M
            if full_M.rank() == X.smooth_LG.full_residue_matrix.rank() - 1:
                # rank dropped
                break
        new_stratum = LevelStratum(X._sig_list,new_rc,new_leg_dict)
        # Because only the RCs changed, X.smooth_LG still lives inside this stratum
        # so we can use it to build our new AdditiveGenerator:
        new_AG = new_stratum.additive_generator(((),0),psis)
        if new_stratum.dim() == X.dim() + 1:
            new_class = new_AG.as_taut()*new_stratum.res_stratum_class(lost_cond)
        else:
            # rank did not drop so all residue conditions are gone:
            assert not new_rc
            new_class = new_AG.as_taut()

        self.level_classes[l] = new_class
    
    def expand_level(self, l):
        """
        Expand level l of self.

        Args:
            l (int): index of self.level_classes

        Returns:
            list: list of ELGProdTautClasses.
        """
        # TODO: How to deal with coefficients???
        if self.level_classes[l].is_pure_psi():
            # nothing to be done
            return [self]
        return_list = []
        #######
        return return_list
    
    def expand(self):
        """
        Expand all levels of self.

        Returns:
            ListELGProdTautClass: sum of expanded ELGProdTautClasses.
        """
        expanded = []
        unexpanded = [self]
        while unexpanded:
            curr = unexpanded.pop()
            if curr.is_expanded():
                expanded.append(curr)
                continue
            for l, T in enumerate(curr.level_classes):
                if not T.is_pure_psi():
                    unexpanded.extend(curr.expand_level(l))
                    break
        return ListELGProdTautClass(expanded)
    
    def to_prodtautclass(self):
        pass
    
    def pushforward(self):
        self.to_prodtautclass().pushforward()
    
    def as_list(self):
        return ListELGProdTautClass([self])

class ListELGProdTautClass:
    # better name?
    def __init__(self, prod_classes=None):
        if prod_classes is None:
            self.prod_classes = []
        else:
            self.prod_classes = prod_classes
    
    def pushforward(self):
        return sum([P.pushforward() for P in self.prod_classes])
