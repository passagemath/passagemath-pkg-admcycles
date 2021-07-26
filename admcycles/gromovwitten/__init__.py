from __future__ import absolute_import
from copy import deepcopy

from admcycles.gromovwitten import (n_point_correlation_function, invariants_elliptic_curve, tau_GW_invariants, recursive_correlation_function, invariants_k3_surface,qmod_forms)
from admcycles.gromovwitten.invariants_elliptic_curve import*
from admcycles.gromovwitten.n_point_correlation_function import* 
from admcycles.gromovwitten.tau_GW_invariants import*
from admcycles.gromovwitten.recursive_correlation_function import*
from admcycles.gromovwitten.invariants_k3_surface import*

from sage.calculus.var import*
var('alpha beta omega')
var('p,s,f,gamma1,gamma2,gamma3,gamma4,gamma5,gamma6,gamma7,gamma8,gamma9,gamma10')
var('gamma11,gamma12,gamma13,gamma14,gamma15,gamma16,gamma17,gamma18,gamma19,gamma20')
