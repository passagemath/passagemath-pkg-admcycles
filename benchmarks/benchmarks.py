from sage.all import cached_function, PermutationGroup, Partitions, prod
from admcycles import *
from admcycles.admcycles import pullpushtest, deltapullpush, checkintnum, pullandidentify, pushpullcompat, lambdaintnumcheck 

# ASV forks before running a benchmark so all caches are empty when a benchmark
# function is first run. However, asv does not fork between repetitions of a
# benchmark so make sure to always run asv with --quick. We could fix this by
# decorating each benchmark or suite such that it forks again; wouldn't be hard
# if we believe that this makes sense.
@cached_function
def nothing_is_cached():
    return None

def to_exp_dict(p):
    d = {}
    for i in p:
        if i in d:
            d[i] += 1
        else:
            d[i] = 1
    return d

class SuiteThatShouldHaveABetterName:
    def setup(self, n=None):
        self.G = PermutationGroup([(1, 2)])
        self.H = HurData(self.G, [self.G[1], self.G[1]])

    def time_something(self):
        assert nothing_is_cached.cache == {}
        nothing_is_cached()
        pullpushtest(2, self.H, 2)

    def time_something_parametrized(self, n):
        assert nothing_is_cached.cache == {}
        nothing_is_cached()
        deltapullpush(2, self.H, n)

    time_something_parametrized.params = [1, 2]

class StrataGeneration:
    def time_list_strata(self, arg):
        g, n = arg
        list_strata(g, n, 3*g-3+n)

    time_list_strata.params = [(0,7), (1,5), (2,3), (2,4), (3,2), (4,0)]

class Evaluation:
    def time_psi_classes(self, arg):
        g, n = arg
        for p in Partitions(3*g-3+n, max_length=n):
            prod(psiclass(i+1, g, n)**j for i,j in enumerate(p)).evaluate()

    time_psi_classes.params = [(0,33), (1,18), (2,16), (6,10), (9,7), (13,5), (20,4)]

class AlgebraInTautologicalRing:
    def time_lambda_and_psi_product1(self):
        # from https://gitlab.com/jo314schmitt/admcycles/issues/28
        lambdaclass(3,3,3) * psiclass(1,3,3)**2 * psiclass(2,3,3)**2 * psiclass(3,3,3)**2

    def time_lambda_power(self, arg):
        d,g,n,p = arg
        lambdaclass(d,g,n)**p

    time_lambda_power.params = [(1,3,2,3), (2,4,0,2)]
