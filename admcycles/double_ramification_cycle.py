from __future__ import absolute_import, print_function
from six.moves import range
from admcycles.admcycles import Tautv_to_tautclass, Tautvb_to_tautclass, tautgens, psiclass, tautclass
from admcycles.stable_graph import StableGraph
import admcycles.DR as DR

import itertools
from copy import copy, deepcopy

from sage.combinat.subset import Subsets
from sage.arith.all import factorial, bernoulli, gcd, lcm
from sage.functions.other import floor, ceil, binomial
from sage.misc.misc_c import prod
from sage.rings.all import Integer, Rational, RealNumber, PolynomialRing, QQ
from sage.modules.free_module_element import vector
from sage.symbolic.ring import SR
from sage.matrix.constructor import matrix

_sage_const_3 = Integer(3); _sage_const_2 = Integer(2); _sage_const_1 = Integer(1); _sage_const_0 = Integer(0); _sage_const_10 = Integer(10); _sage_const_5 = Integer(5); _sage_const_4 = Integer(4); _sage_const_11 = Integer(11); _sage_const_0p2 = RealNumber('0.2'); _sage_const_0p4 = RealNumber('0.4'); _sage_const_0p7 = RealNumber('0.7'); _sage_const_20 = Integer(20); _sage_const_19 = Integer(19)


############
#
# Old DR-cycle implementation
#
############

# returns the Pixton cycle on genus g, with n markings with respect to the partition dvector of k*(2g-2+n)
# in the notation of the [JPPZ]-paper, this is P_g^{r,k}(dvector)
def DR_cycle(g,dvector,r=None,k=_sage_const_0 ):
  if r==None:
    r=g
  n=len(dvector)  
  v=DR.DR_compute(g,r,n,dvector,k)
  v1=vector([QQ(a) for a in DR.convert_vector_to_monomial_basis(v,g,r,tuple(range(_sage_const_1 ,n+_sage_const_1 )),DR.MODULI_ST)])
  return Tautv_to_tautclass(v1,g,n,r)


############
#
# New DR-cycle implementation
#
############

# returns the Pixton cycle on genus g, with n markings with respect to the partition dvector of k*(2g-2+n)
# in the notation of the [JPPZ]-paper, this is P_g^{r,k}(dvector)
def DR_cycle_new(g,dvector,r=None,k=_sage_const_0 ):
  r"""
  TESTS::
  
    sage: from admcycles import DR_cycle_new
    sage: from admcycles import DR_cycle
    sage: D2=DR_cycle(2,(3,4,-2),k=1)
    sage: D=DR_cycle_new(2,(3,4,-2),k=1)
    sage: D.toTautvect()==D2.toTautvect()
    True
    sage: D=DR_cycle_new(2,(1,4,5),k=2)
    sage: D2=DR_cycle(2,(1,4,5),k=2)
    sage: D.toTautvect()==D2.toTautvect()
    True
    sage: D=DR_cycle_new(3,(2,4),k=1)
    sage: D2=DR_cycle(3,(2,4),k=1)
    sage: D.toTautvect()==D2.toTautvect()
    True
  """
  if r==None:
    r=g
  n=len(dvector)  
  gens=tautgens(g,n,r,decst=True)
  numgen=len(gens)
  v=vector([DR_coeff_new(decs,g,n,r,dvector,k) for decs in gens])/_sage_const_2 **r
  #v1=vector([QQ(a) for a in DR.convert_vector_to_monomial_basis(v,g,r,tuple(range(_sage_const_1 ,n+_sage_const_1 )),DR.MODULI_ST)])
  return Tautv_to_tautclass(v,g,n,r)


def interpolate(A,B):
  r=SR.var('r')
  l = len(A)
  poly = _sage_const_0
  M = []
  for i in range(l):
    M.append(vector([a**i for a in A]))
  M.append(vector(B))
  ker = matrix(M).kernel().basis()[_sage_const_0 ]
  for i in range(l):
    poly += (QQ(-ker[i])/QQ(ker[-_sage_const_1 ]))*r**i
  return poly

def DR_coeff_setup(G,g,n,r,dvector,k):
  gamma=G.gamma
  kappa,psi=G.poly.monom[0]
  edge_list = []
  exp_list = []
  scalar_factor = _sage_const_1/G.automorphism_number()
  given_weights = [-k*(2*gv - 2 + len(gamma.legs[i])) for i,gv in enumerate(gamma.genera)]
  
  # contributions to scalar_factor from kappa-classes
  for v in range(len(gamma.genera)):
    if len(kappa[v])==1: # some kappa_1^e at this vertex
      scalar_factor *= (-k**2)**(kappa[v][0])/factorial(kappa[v][0])
      
  # contributions to scalar_factor and given_weights from markings
  for i in range(1,n+1):
    v=gamma.vertex(i)
    psipow=psi.get(i,0) # if i in dictionary, have psi_i^(psi[i]), otherwise have psi_i^0
    given_weights[v]+=dvector[i-1]
    scalar_factor*=(dvector[i-1])**(2*psipow)/factorial(psipow)
  
  # contributions to scalar_factor and explist from edges
  for (lu, lv) in gamma.edges:
    u=gamma.vertex(lu)
    v=gamma.vertex(lv)
    psipowu=psi.get(lu,0)
    psipowv=psi.get(lv,0)
    exp_list.append(psipowu+psipowv+1)
    scalar_factor*=((-1)**(psipowu+psipowv))/factorial(psipowv)/factorial(psipowu)/(psipowu+psipowv+1)
    
  return exp_list,given_weights,scalar_factor

def DR_coeff_new(G,g,n,r,dvector,k):
  gamma=G.gamma # underlying stable graph of decstratum G
  kappa,psi=G.poly.monom[0]
  # kappa is a list of lenght = # vertices, of entries like [3,0,2] meaning that at this vertex there is a kappa_1^3 * kappa_3^2
  # psi is a dictionary and psi[3]=4 means there is a decoration psi^4 at marking/half-edge 3
  
  if not all(len(kalist)<=1 for kalist in kappa):
    return 0  # vertices can only carry powers of kappa_1, no higher kappas allowed
  
  m0 = ceil(sum([abs(i) for i in dvector])/_sage_const_2 ) + g*abs(k) # value from which on the Pixton-sum below will be polynomial in m
  h0 = len(gamma.edges)-len(gamma.genera)+1 # first Betti number of the graph Gamma
  exp_list,given_weights,scalar_factor = DR_coeff_setup(G,g,n,r,dvector,k)
  
  deg = _sage_const_2 *sum(exp_list)  # degree of polynomial in m
  R=PolynomialRing(QQ,len(gamma.edges)+1,'d')
  d0=R.gens()[0]
  P=prod([(di*(d0-di))**exp_list[i] for i,di in enumerate(R.gens()[1:])])/(d0**h0)
  u=gamma.flow_solve(given_weights)
  Vbasis=gamma.cycle_basis()
  
  #mpoly = mpoly_affine_sum(P, u, Vbasis,m0+1,deg)
  mpoly = mpoly_special(exp_list,h0, u, Vbasis,m0+1,deg)

    
  # mpoly = interpolate(mrange, mvalues)
  return mpoly.subs(r = _sage_const_0 )*scalar_factor

def mpoly_special(exp_list, h0, u, Vbasis,start,degr):
  r"""
  Return the sum of the rational function in DR_coeff_new over the 
  affine space u + V modulo r in ZZ^n as a univariate polynomial in r.
  V is the lattice with basis Vbasis.
  Use that this sum is polynomial in r starting from r=start and the polynomial has
  degree degr (for now).
  """
  mrange = list(range(start , start + degr + _sage_const_2 ))
  mvalues = []
  rank=len(Vbasis)
  ulen=len(u)
  
  for m in mrange:
    total = _sage_const_0
    for coeff in itertools.product(*[list(range(m)) for i in range(rank)]):
      v=u+sum([coeff[i]*Vbasis[i] for i in range(rank)])
      v=[vi % m for vi in v]
      total+=prod([(v[i]*(m-v[i]))**exp_list[i] for i in range(ulen)])
    mvalues.append(total/QQ(m**h0))
  
  return interpolate(mrange, mvalues)


def mpoly_affine_sum(P, u, Vbasis,start,degr):
  r"""
  Return the sum of the polynomial P in variables r, d1, ..., dn over the 
  affine space u + V modulo r in ZZ^n as a univariate polynomial in r.
  V is the lattice with basis Vbasis.
  Use that this sum is polynomial in r starting from r=start and the polynomial has
  degree degr (for now).
  """
  mrange = list(range(start , start + degr + _sage_const_2 ))
  mvalues = []
  rank=len(Vbasis)
  
  for m in mrange:
    total = _sage_const_0
    for coeff in itertools.product(*[list(range(m)) for i in range(rank)]):
      v=u+sum([coeff[i]*Vbasis[i] for i in range(rank)])
      v=[vi % m for vi in v]
      total+=P(m,*v)
    mvalues.append(total)
  
  return interpolate(mrange, mvalues)  

############
#
# DR polynomial
#
############

# takes a vector/number-valued function f on n variables and returns the unique linear combination of monomial terms v_A X^A 
# [where v_A are vector-coefficients, A=(a1, ..., an) and max a_j <=d ] agreeing with f on the grid gridwidth*({0,1,...,d}^n)
# using brute-force Lagrangian interpolation 
# if R is given, it is supposed to be a polynomial ring in at least n variables
# with generator a collection of n variables in R can also be specified that should be used
def multivariate_interpolate(f,d,n,gridwidth=_sage_const_1 ,R=None,generator=None):
  if R==None:
    R=PolynomialRing(QQ,'z',n)
  if generator==None:  
    generator=R.gens()
  
  if n==_sage_const_0 : # return constant
    return R.one()*f()
  
  points=itertools.product(*[[j for j in range(d+_sage_const_1 )] for i in range(n)])
  result=_sage_const_0 
  
  for p in points:
    # compute Lagrange polynomial not vanishing exactly at gridwidth*p
    lagr=prod([prod([generator[i]-j*gridwidth for j in range(d+_sage_const_1 ) if j!=p[i]]) for i in range(n)])
    pval=[gridwidth*coord for coord in p]
    #global fex,lagrex, pvalex
    #fex=f
    #lagrex=lagr
    #pvalex=pval
    value=lagr.subs({generator[i]:pval[i] for i in range(n)})
    if n==_sage_const_1 : # avoid problems with multiplication of polynomial with vector
      mult=lagr/value
      result+=vector((e*mult for e in f(*pval)))
    else:  
      result+=f(*pval)/value*lagr
  return result  

# returns a tautclass with polynomial-valued coefficients, which evaluated at a point (d_1, ..., d_n) with sum d_i = k(2g-2) gives 
# DR_compute(g,r,n,(d_1, ..., d_n), k)
# this uses that the latter is a polynomial in the d_i of degree 2g
# if basis=true is set, the program will use FZ relations to give out the DR cycle in a basis of the tautological ring (the vector v1 will have fewer entries), possibly speeding up computations
# if tautout=false, it returns a polynomial-valued vector (in all generators for basis=false, in the basis of the ring for basis=true)
# so the function DRpoly returns a polynomial-valued vector which evaluated at a point (d_1, ..., d_n) returns Tautvecttobasis( DR_compute(g,r,n,(d_1, ..., d_n), k) , g,n,r)
# dplus can be used as a consistency check: the program uses more points to fit DR_compute to a degree 2g+dplus polynomial
# if result is the same, we have consistency
#
# Use the functions Tautv_to_tautclass(v,g,n,r) [basis=false] and Tautvb_to_tautclass(v,g,n,r) to convert values of the polynomial back to tautclasses
# if ring is given, it is supposed to be a polynomial ring in at least n variables
# with gens a collection of n variables in R can also be specified that should be used
def DRpoly(g,r,n,dplus=_sage_const_0 ,tautout=True,basis=False,ring=None,gens=None):
  def f(*dvector):
    k=floor(QQ(sum(dvector))/(_sage_const_2 *g-_sage_const_2 +n))      
    return vector([QQ(e) for e in DR_red(g,r,n,dvector, k, basis)])
    #return vector(DR_compute(g,r,n,dvector, k))
  
  gridwidth=_sage_const_2 *g-_sage_const_2 +n 
  interp=multivariate_interpolate(f,_sage_const_2 *g+dplus,n,gridwidth,R=ring,generator=gens)
  
  if tautout==False:
    return interp
  else:
    if basis==False:
      return Tautv_to_tautclass(interp,g,n,r)
    else:
      return Tautvb_to_tautclass(interp,g,n,r)   

def DR_red(g,r,n,dvector, k, basis=False):
  vec = DR.DR_compute(g,r,n,dvector,k)
  v1=vector([QQ(a) for a in DR.convert_vector_to_monomial_basis(vec,g,r,tuple(range(_sage_const_1 ,n+_sage_const_1 )),DR.MODULI_ST)])
  
  if basis:
    v1 = Tautvecttobasis(v1,g,n,r)
  
  return v1
  
#  rels = FZ_rels(g,r,tuple(range(1,n+1)),moduli_type)
#  vec2 = reduce_with_rels(rels,vec)
#  return vec2

# takes a vector of polynomials in several variables and returns a vector containing the (total) degree d part of these polynomials
def degree_filter(polyvec,d):
  resultvec=deepcopy(polyvec)
  for i in range(len(polyvec)):
    s=_sage_const_0 
    for (c,m) in polyvec[i]:
      if m.degree()==d:
        s+=c*m
    resultvec[i]=s
  return resultvec  


def Hain_divisor(g,A):
  r"""
  Returns a divisor class D extending the pullback of the theta-divisor under the Abel-Jacobi map (on compact type) given by partition A of zero.
  Note: D^g/g! agrees with the Double-Ramification cycle in compact type.
  
  EXAMPLES::

    sage: from admcycles import *

    sage: R=PolynomialRing(QQ,'z',3)
    sage: z0,z1,z2=R.gens()
    sage: u=Hain_divisor(2,(z0,z1,z2))
    sage: g=DRpoly(2,1,3) #u,g should agree inside compact type # long time
    sage: (u.toTautvect()-g.toTautvect()).subs({z0:-z1-z2}) # long time
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/24)
  """
  n=len(A)
  def delt(l,g,n,I):
    # takes genus l and subset I of markings 1,...,n and returns generalized boundary divisor Delta_{l,I}
    I=set(I)
    if l==_sage_const_0  and len(I)==_sage_const_1 :
      return -psiclass(list(I)[0],g,n)
    if l==g and len(I)==n-_sage_const_1 :
      i_set=set(range(_sage_const_1 ,n+_sage_const_1 ))-I  
      return -psiclass(list(i_set)[0],g,n)
    if (l==_sage_const_0  and len(I)==_sage_const_0 ) or (l==g and len(I)==n):
      return tautclass([])
    
    Icomp=set(range(_sage_const_1 ,n+_sage_const_1 ))-I  
    gra=StableGraph([l,g-l],[list(I)+[n+_sage_const_1 ],list(Icomp)+[n+_sage_const_2 ]],[(n+_sage_const_1 ,n+_sage_const_2 )]) 
    return (_sage_const_1 / gra.automorphism_number()) * gra.to_tautclass()
  
  result=(-_sage_const_1 /_sage_const_4 )*sum([sum([(sum([A[i-_sage_const_1 ] for i in I])**_sage_const_2 )*delt(l,g,n,I) for I in Subsets(list(range(_sage_const_1 ,n+_sage_const_1 )))]) for l in range(_sage_const_0 ,g+_sage_const_1 )])
  # note index i-1 since I subset {1,...,n} but array indices subset {0,...,n-1}
  
  return result


