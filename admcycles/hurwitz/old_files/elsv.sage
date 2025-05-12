from admcycles import *
from admcycles.double_ramification_cycle import *
from admcycles.stratarecursion import classes
import itertools
#Computes evaluation of product of tautclasses (in list tautlist) in a memory-efficient way
def smart_prod_evaluate(tautlist):
    return sum(prod(terlis).evaluate() for terlis in itertools.product(*(t.terms for t in tautlist)))


#                            ELSV LIBRARY
#====================================================================



#INDEX:

#1. Omega-class Integrals
#2. r-spin q-orbifold Hurwitz numbers via ELSV (to be merged with Zekun's code)
#3. Monotone Hurwitz numbers via ELSV
#4. Strictly monotone Hurwitz numbers via Crocodile ELSV
#5. Hurwitz numbers via Frobenius formula?


#                            1. OMEGA-CLASS INTEGRALS
#====================================================================


def Omegaclass(g, r, k, A, x):
    r"""Returns the class epsilon_*c(-R^* \pi_* L) of Cor 4 in JPPZ (https://arxiv.org/pdf/1602.04705.pdf).
    
    The class is additionally weighted by the degree parameter x: the degree d of the class is multiplied by x**d. Setting x=1 recovers the class in JPPZ.
    
    Notice that the class is already push-forwarded on M_{g,n} bar, and that it is well defined only when sum(A) is congruent to k*(2*g-2+n) modulo r.
    
    For more details go to the 'chiodo_coeff=True' option of the 'DR_cycle' function.
    """
    n = len(A)
    return sum( (r^(2*g - 2*d - 1))*(x^d)*DR_cycle(g,A,d,k,chiodo_coeff=True,r_coeff=r) for d in [0 .. (3*g - 3 + n)]);


def WeightPsiMonomials(B,d,g,n):
    r"""
    Expansion of the degree d of the class 1/(prod_i (1 - B_i*psiclass(i,g,n))).
    """
    AAA = IntegerVectors(d,n);
    KK = AAA.cardinality() - 1;
    return sum( [prod( [(B[i]*psiclass(i+1,g,n))^(AAA[j][i])  for i in [0 .. n-1]]) for j in [0 .. KK]]);


def OmegaclassIntegral(g, n, r, k, A, B, x):
    r"""Returns the integral over M_{g,n} bar of the class epsilon_*c(-R^* \pi_* L) of Cor 4 in JPPZ (https://arxiv.org/pdf/1602.04705.pdf), weighted by the degree parameter x as above, and divided by prod_i (1 - B_i*psiclass(i,g,n))
    
    Both vectors A and B must be of length n.
    """
    return sum( (r^(2*g - 2*d - 1))*(x^d)*smart_prod_evaluate([DR_cycle(g,A,d,s,chiodo_coeff=True,r_coeff=r),WeightPsiMonomials(B, 3*g - 3 + n - d,g,n)]) for d in [0 .. (3*g - 3 + n)])


def expclass(X, g, n):
    r"""
    For a cohomology class X in M_{g,n} bar of degree at least one, returns its formal exponential class.
    """
    return fundclass(g,n) + sum([(X^k)*(1/gamma(k+1)) for k in [1..(3*g - 3 + n)]]);


#               2. q-ORBIFOLD r-SPIN HURWITZ NUMBERS
#====================================================================

def HurwitzNumber(g,mu,r,q):
    r"""
    Returns the connected q-orbifold r-spin Hurwitz number of genus g and ramification profile mu over zero. This means that the ramification profile over infinity is given by (q,q,...,q), for q dividing the degree d = |mu| of the Hurwitz covers, and that all other ramification profiles are (r+1)-completed cycles.
    
    As for the normalisation and the definition employed here, (the possibly disconnected counterpart of) the q-orbifold r-spin Hurwitz numbers computed here are the ones described in LPSZ (https://arxiv.org/pdf/1703.06725.pdf)[Def 3.1].
    
    The definition given there is equivalent to h_{g,mu}^{r,q} := (1/d!)*[C_{id}]^{connected}. C_{mu} (\overline{C}_{r+1})**b C_{(q,q,...,q)}, where:
    ---  C_{mu} is the formal sum of all permutations of cycle type mu,
    ---  \overline{C}_{r+1} are the completed cycles (see e.g. https://arxiv.org/pdf/1103.3120.pdf),
    ---  b = (2g - 2 + len(mu) + |mu|/q)/r,
    ---  [C_{id}]^{connected} is the operator that collects the coefficient of the id permutation given by all possible tuplas in the expansion of the product above which span a transitive subgroup of the symmetric group S_{|mu|}. [FOR US: divisions by factors of (r+1) to be double-checked]
    
    The ELSV formula appearing is the one given in KLPS (https://arxiv.org/pdf/1703.06725.pdf)[Conjecture 6.1.], now proved.
    """
    n = len(mu)
    if (-sum(mu) % (q*r))==(q*(2*g - 2 + n) % (q*r)):
        A = tuple(((-mui) % (r*q) for mui in mu));
        C = prod([ (((mui/(q*r))**floor(mui/(q*r))/(gamma(floor(mui/(q*r))+1)))*((q*r)**(mui/(q*r)))) for mui in mu])*(r**(2*g-2+n))*((q*r)**((2*g-2+n)/r));
        B = tuple(((mui/r/q) for mui in mu))
        print('For r=%s and q=%s, the q-orbifold r-spin Hurwitz number of genus %g for mu = %s is: '%(r,q,g,mu)+repr(C*OmegaclassIntegral(g,n,r*q,q,A,B,1)))
    else:
        print('This Hurwitz number does not exist: recall that (2g - 2 + n)q + sum_i mu_i should be zero mod qr.')
    return 0; 


def HurwitzNumbers(g,n,r,q,maxpart): 
    r"""
    Returns the entire list of q-orbifold r-spin Hurwitz numbers of genus g and ramification profile mu of length n with parts are not exceeding the parameter maxpart.
    """
    for mu in IntegerVectorsModPermutationGroup(SymmetricGroup(n), max_part=maxpart):
        if (-sum(mu) % (q*r))==(q*(2*g - 2 + n) % (q*r)):
            A = tuple(((-mui) % (r*q) for mui in mu))
            C = prod([ (((mui/(q*r))**floor(mui/(q*r))/(gamma(floor(mui/(q*r))+1)))*((q*r)**(mui/(q*r)))) for mui in mu])*(r**(2*g-2+n))*((q*r)**((2*g-2+n)/r));
            B = tuple(((mui/r/q) for mui in mu))
            print('For r=%s and q=%s, the q-orbifold r-spin Hurwitz number of genus %g for mu = %s is: '%(r,q,g,mu)+repr(C*OmegaclassIntegral(g,n,r*q,q,A,B,1)))



def HurwitzNumberPolynomialpart(g,mu,r,q):
    r"""
    Returns only the integral over the moduli space of curves appearing in the ELSV formula. This is known to be a polynomial in the parts mu_i after the reminder of the parts mu_i modulo q*r gets fixed.
    """
    n = len(mu)
    if (-sum(mu) % (q*r))==(q*(2*g - 2 + n) % (q*r)):
        A = tuple(((-mui) % (r*q) for mui in mu))
        B = tuple(((mui/r/q) for mui in mu))
        print('For r=%s and q=%s, the integral of the Omega class of genus %g for mu = %s is: '%(r,q,g,mu)+repr(OmegaclassIntegral(g,n,r*q,q,A,B,1)))
    else:
        print('This Hurwitz number does not exist: recall that (2g - 2 + n)q + sum_i mu_i should be zero mod qr.')
    return 0



#                         3. ELSV FOR MONOTONE HURWITZ
#==========================================================================


def partition_automorphism_number(part):
    return prod(factorial(len(s)) for s in classes(part))

def doublefactorial(n):
    if n % 2 == 0:
        return factorial(n/2)*2**(n/2);
    if (n + 1) % 2 == 0:
        return factorial(n)/2**((n - 1)/2)/factorial((n - 1)/2);

def expterm(g,n,d):
    r"""
    Returns the exponential of kappa classes appearing e.g. in ALS (https://arxiv.org/pdf/1512.07026.pdf)[Proposition 11.6].
    It can be adapted to produce exponential of kappa classes from generic formal power series, as it is at times needed from topological recursion.
    """
    R.<U> = PolynomialRing(QQ);
    M = 3*g - 3 + n;
    t = taylor( -log( 1 + sum( doublefactorial(2*k + 1)*U**k for k in [1 .. M])) , (U, 0), 3*g - 3 + n)
    return sum( 1/(partition_automorphism_number(lamb))*prod( t.coefficients()[lamb[i]-1][0]*kappaclass(lamb[i],g,n) for i in [0 .. len(lamb) - 1]) for lamb in Partitions(d))

def doublefactorialterm(g,n,d,mu):
    AAA = IntegerVectors(d,n);
    KK = AAA.cardinality() - 1;
    return sum( [prod( [ doublefactorial(2*(mu[i] + (AAA[j][i])) - 1)/doublefactorial(2*mu[i] - 1)*(psiclass(i+1,g,n))**(AAA[j][i])  for i in [0 .. n-1]]) for j in [0 .. KK]]);

def MonotoneHurwitzNumber(g,mu):
    r"""
    Returns the connected weakly monotone Hurwitz numbers h_{g,mu}^{\leq} of genus g, with one trivial ramification over zero and a ramification profile over infinity given by the partition mu.
    
    As for the normalisation employed here, (the possibly disconnected counterpart of) the Hurwitz number is the one described in ALS (https://arxiv.org/pdf/1512.07026.pdf), where the definition is given in equation (26) for the second block and trivial nu, and the ELSV formula for the connected Hurwitz numbers is given in Proposition 6.11.
    
    More precisely, we compute here h_{g,mu}^{\leq} := (1/d!)*[C_{id}]^{connected}. C_{mu}h_{2g - 2 + len(mu) + d}(J_2, ..., J_d), where d is the size of mu, J_i are the Jucys-Murphy elements, and the h_k are the complete homogeneous polynomials of degree k.
    """
    n = len(mu);
    P = prod(factorial(2*mu[i])/factorial(mu[i])/factorial(mu[i]) for i in [0 .. n-1]);
    AA = sum(expterm(g,n,d)*doublefactorialterm(g,n,3*g - 3 + n  - d,mu) for d in [0 .. 3*g - 3 + n]).evaluate();
    return P*AA






#                     4. CROCODILE ELSV FOR STRICTLY MONOTONE HURWITZ
#==========================================================================================


def partition_automorphism_number(part):
    return prod(factorial(len(s)) for s in classes(part))

def WeightPsiMonomials(B,d,g,n):
    AAA = IntegerVectors(d,n);
    KK = AAA.cardinality() - 1;
    return sum( [prod( [(B[i]*psiclass(i+1,g,n))^(AAA[j][i])  for i in [0 .. n-1]]) for j in [0 .. KK]]);

def expterm_strict(g,n,d):
    return sum( 1/(partition_automorphism_number(lamb))*prod( kappaclass(lamb[i],g,n)*(-1/lamb[i]) for i in [0 .. len(lamb) - 1]) for lamb in Partitions(d))

def TripleLambdaterm(d,g,n):
    r"""
    Returns the degree d of the class Lambda(-1)*Lambda(-1)*Lambda(1/2)*exp(kappa classes) appearing in https://arxiv.org/pdf/1710.07851.pdf)[Cor 12.3]
    """
    AA = IntegerVectors(d,4);
    KK = AA.cardinality() - 1;
    return sum((-1)**(AA[j][0])*lambdaclass(AA[j][0],g,n)*(-1)**(AA[j][1])*lambdaclass(AA[j][1],g,n)*(1/2)**(AA[j][2])*lambdaclass(AA[j][2],g,n)*expterm_strict(g,n,AA[j][3]) for j in [0 .. KK])

def Delta_h(h,g,n):
    if h < 0:
        print('The genus of the crocodile class cannot be negative');
    if h > g:
        return 0*fundclass(g,n)
    G = StableGraph([g-h],[list(range(1,n+2*h+1))], [(2*i-1+n,2*i+n) for i in range(1,h+1)])
    if h <=g:
        return G.to_tautclass()

def crocodile(h,g,n):
    return Delta_h(h,g,n)*(1/2**(3*h)/factorial(2*h))

def StrictlyMonotoneHurwitzNumber(g,mu):
    r"""
    Returns the ELSV formula in (https://arxiv.org/pdf/1710.07851.pdf)[Cor 12.3]
    """
    n = len(mu);
    P = prod(binomial(2*mu[i],mu[i])*mu[i] for i in [0 .. n-1])*(2**g);
    AA = IntegerVectors(3*g - 3 + n,3)
    KK = AA.cardinality() - 1
    BB = (sum( crocodile(AA[j][0],g,n)*TripleLambdaterm(AA[j][1],g,n)*WeightPsiMonomials(mu,AA[j][2],g,n) for j in [0 .. KK])).evaluate();
    return (P*BB)/partition_automorphism_number(mu)

#Checking the Crocodile ELSV formula via Harer-Zagier formula:

def doublefactorial(n):
    if n % 2 == 0:
        return factorial(n/2)*2**(n/2);
    if (n + 1) % 2 == 0:
        return factorial(n)/2**((n - 1)/2)/factorial((n - 1)/2);

def Hurwitz_from_epsilon(g,k):
    r"""Returns the number of ways of obtaining a genus g Riemann surface by identifying in pairs the sides of a (2k)-gon epsilon_g(k), divided by an extra factor of (2k) as in, e.g., https://arxiv.org/pdf/1807.11437.pdf.
    
    This number, for len(mu)=1, should correspond with the Strictly Monotone Hurwitz numbers of genus g and partition given by the only part 2mu.
    
    EXAMPLES:
    In genus g=2:
        StrictlyMonotoneHurwitzNumber(2,(7,)) = Hurwitz_from_epsilon(2,7) = 4719.
    In genus g=1:
        StrictlyMonotoneHurwitzNumber(1,(k,)) = Hurwitz_from_epsilon(1,k) = 1/24*binomial(2*k,k)*(k-1)
        for k in [2,20], where the actual values read:
        1/4
        5/3
        35/4
        42
        385/2
        858
        15015/4
        48620/3
        138567/2
        293930
        7436429/6
        5200300
        21729825
        90485220
        1502700975/4
        1555737480
        12856441675/2
        26508947850
        218257003965/2
    """
    R.<U> = PolynomialRing(QQ);
    t = taylor( ((U/sinh(U))**2)*(U/tanh(U))**(k) , (U, 0), 2*g + 2)
    return (2**(k - 2*g))*doublefactorial(2*k - 1)/(2*k)/factorial(k - 2*g + 1)*t.coefficients()[g][0]
