# This file depends on DR.sage by Aaron Pixton
# The code is a modification of Pixton's code for computing DR cycles
# Authors: Felix Janda (main author), Aaron Pixton (code improvements), Johannes Schmitt (integration into admcycles)

# Computation of Witten's rspin class for large r

def rspin_leg_factor(d,a):
  if a < 0: a = X + a
  assert(d <= 4)
  if d == 0:
    result = 1+0*X
  elif d == 1:
    result = (-X^2/12 + (a/2+5/24)*X - a^2/2 - a/2 - 1/12)
  elif d == 2:
    result = (X^4/288 + (-a/8+7/288)*X^3 + (5/12*a^2-a/48-29/384)*X^2 + (-5/12*a^3-5/48*a^2+3/16*a+7/288)*X + a^4/8 + a^3/12 - a^2/12 - a/24 + 1/288)
  elif d == 3:
    result = (139/51840*X^6 + (5/576*a - 503/34560)*X^5 + (-91/576*a^2 + 31/144*a - 1489/69120)*X^4 + (7/18*a^3 - 161/288*a^2 - 11/256*a + 38953/414720)*X^3 + (-35/96*a^4 + 49/96*a^3 + 63/256*a^2 - 589/2304*a - 1489/69120)*X^2 + (7/48*a^5 - 35/192*a^4 - 7/32*a^3 + 49/288*a^2 + 5/72*a - 503/34560)*X - a^6/48 + 1/48*a^5 + 5/96*a^4 - 1/36*a^3 - 19/576*a^2 + 1/192*a + 139/51840)
  elif d == 4:
    result = -(571/2488320)*X^8+((973/103680)*a-13453/1244160)*X^7+((359/25920)*a^2-(13991/207360)*a+256951/4976640)*X^6+(-(647/3456)*a^3+(45653/69120)*a^2-(73837/138240)*a+155639/4976640)*X^5+((875/2304)*a^4-(4945/3456)*a^3+(83957/69120)*a^2+(30971/165888)*a-8204587/39813120)*X^4+(-(959/2880)*a^5+(1015/768)*a^4-(14453/13824)*a^3-(593353/829440)*a^2+(500081/829440)*a+155639/4976640)*X^3+((7/48)*a^6-(1141/1920)*a^5+(385/1024)*a^4+(9697/13824)*a^3-(34273/69120)*a^2-(22471/138240)*a+256951/4976640)*X^2+(-(1/32)*a^7+(49/384)*a^6-(91/1920)*a^5-(595/2304)*a^4+(473/3456)*a^3+(9533/69120)*a^2-(8617/207360)*a-13453/1244160)*X+(1/384)*a^8-(1/96)*a^7+(91/2880)*a^5-(7/768)*a^4-(101/3456)*a^3+(67/12960)*a^2+(139/20736)*a-571/2488320
  return result

def rspin_edge_factor(w1,m,d1,d2):
  R.<X>=PolynomialRing(QQ)
  d = d1+d2+1
  S = 0
  for i in range(d+1):
    S += R(capply(rspin_leg_factor,i, (w1 + i) % (m-1))(X=m)*capply(rspin_leg_factor,d-i, (m-2-i-w1) % (m-1))(X=m)*X^i)
  S /= X+1
  assert(S.denominator() == 1)
  S = S.numerator()
  return -S[d1]

def rspin_coeff_setup(num,g,r,n=0,dvector=(),moduli_type=MODULI_ST):
  markings = tuple(range(1,n+1))
  G = single_stratum(num,g,r,markings,moduli_type)
  nr = G.M.nrows()
  nc = G.M.ncols()
  edge_list = []
  exp_list = []
  scalar_factor = 1/capply(autom_count,num,g,r,markings,moduli_type)
  given_weights = [1 - G.M[i+1,0][0] for i in range(nr-1)]
  for i in range(1,nr):
    for j in range(1,G.M[i,0].degree()+1):
      scalar_factor /= factorial(G.M[i,0][j])
      scalar_factor *= (-1)^G.M[i,0][j]
      scalar_factor *= (capply(rspin_leg_factor,j, 0))^(G.M[i,0][j])
      given_weights[i-1] -= j*G.M[i,0][j]
  for j in range(1,nc):
    ilist = [i for i in range(1,nr) if G.M[i,j] != 0]
    if G.M[0,j] == 0:
      if len(ilist) == 1:
        i1 = ilist[0]
        i2 = ilist[0]
        exp1 = G.M[i1,j][1]
        exp2 = G.M[i1,j][2]
      else:
        i1 = ilist[0]
        i2 = ilist[1]
        exp1 = G.M[i1,j][1]
        exp2 = G.M[i2,j][1]
      edge_list.append([i1-1,i2-1])
      exp_list.append(exp1)
      exp_list.append(exp2)
    else:
      exp1 = G.M[ilist[0],j][1]
      scalar_factor *= capply(rspin_leg_factor,exp1, dvector[G.M[0,j][0]-1])
      given_weights[ilist[0] - 1] += dvector[G.M[0,j][0] - 1] - exp1
  return edge_list,exp_list,given_weights,scalar_factor

def rspin_coeff(num,g,r,n=0,dvector=(),step=1,m0given=-1,deggiven=-1,moduli_type=MODULI_ST):
  markings = tuple(range(1,n+1))
  G = single_stratum(num,g,r,markings,moduli_type)
  nr = G.M.nrows()
  nc = G.M.ncols()
  edge_list,exp_list,given_weights,scalar_factor = rspin_coeff_setup(num,g,r,n,dvector,moduli_type)
  if m0given == -1:
    m0 = (ceil(sum([abs(i.subs(X=0)) for i in dvector])/2) + g*1+1)*step
  else:
    m0 = m0given
  h0 = nc - nr - n + 1
  if deggiven == -1:
    deg = 2*sum(exp_list) + 2*len(edge_list)
  else:
    deg = deggiven
  mrange = list(range(m0 + step, m0 + step*deg + step + 1, step))
  mvalues = []
  for m in mrange:
    given_weights_m = [ZZ(i.subs(X=m)) for i in given_weights]
    total = 0
    for weight_data in itertools.product(*[list(range(m-1)) for i in range(len(edge_list))]):
      vertex_weights = copy(given_weights_m)
      for i in range(len(edge_list)):
        vertex_weights[edge_list[i][0]] += weight_data[i]
        vertex_weights[edge_list[i][1]] -= weight_data[i]+2+exp_list[2*i]+exp_list[2*i+1]
      if len([i for i in vertex_weights if i % (m-1) != 0]) > 0:
        continue
      term = 1
      for i in range(len(edge_list)):
        term *= capply(rspin_edge_factor,weight_data[i], m, exp_list[2*i], exp_list[2*i+1])
      total += term
    mvalues.append(total*(m-1)^(-h0))
  mpoly = interpolate(mrange, mvalues)
  return (mpoly*scalar_factor).simplify_rational()

def rspin_compute(g,r,n=0,dvector=(),step=1,m0=-1,deg=-1,moduli_type=MODULI_ST):
  answer = []
  markings = tuple(range(1,n+1))
  for i in range(num_strata(g,r,markings,moduli_type)):
    answer.append(rspin_coeff(i,g,r,n,dvector,step,m0,deg,moduli_type))
  return vector(answer)

def rspin_degree_test(g,r,n=0,dvector=(),step=1,m0=-1,deg=-1,moduli_type=MODULI_ST):
  answer = []
  markings = tuple(range(1,n+1))
  for i in range(num_strata(g,r,markings,moduli_type)):
    answer.append(rspin_coeff(i,g,r,n,dvector,step,m0,deg,moduli_type).degree(X))
  return answer

def rspin_constant(g,r,n=0,dvector=(),step=1,m0=-1,deg=-1,moduli_type=MODULI_ST):
  answer = []
  markings = tuple(range(1,n+1))
  for i in range(num_strata(g,r,markings,moduli_type)):
    answer.append(rspin_coeff(i,g,r,n,dvector,step,m0,deg,moduli_type).subs(X=0))
  return vector(answer)
