#from Users.davidholmes1.Github_projects.admcycles.admcycles.logtaut.picgraph import FlowOnGraph
import importlib
import admcycles
from admcycles.logtaut import *
importlib.reload(admcycles.logtaut.picgraph)
importlib.reload(admcycles.logtaut)
from admcycles.logtaut import *

from admcycles.double_ramification_cycle import DR_coeff_new

# PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [6,-6])


# PPG = PicPhiGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [[1,-1], [(1,4), (2,5)]])

# V = GraphStabilitySpace(1,2)  
# phi = V(0,{(0,(1,2)):3, (1,):0.1, (2,):-0.1}) 
# PGs = PicGraph([0,0],[[1,3,4],[2, 5,6]],[(3,5),(4,6)], [0, 0])  
# print("Is phi a small stability condition?", PGs.is_vquasistable(phi))

# PGs = PicGraph([0,0],[[1,3,4],[2, 5,6]],[(3,5),(4,6)], [4,-4])  

# FPG = FlowOnGraph([0,0],[[1,3,4],[2, 5,6]],[(3,5),(4,6)], {1:1, 2:-1, 3:3, 5:-3, 4:1, 6:-1})


# valuelist = PGs.normalised_f2(phi)
# points = [a[0] + [a[1]] for a in valuelist]
# PP = Polyhedron(points)

# # 
# G = StableGraph([1,1],[[1,2],[3,4]], [(1,3), (2,4)])
# EG = StableGraph([1,1,0],[[1,2],[3,4],[5,6]], [(1,3), (2,5), (6,4)])
# dflow = {1:3, 3:-3, 2:1, 5:-1, 6:2, 4:-2}
# subdivided_edges_to_lin_combs_of_edges(G, EG, dflow)


# V = GraphStabilitySpace(1,2)
# phi = V(0,{(0,(1,2)):-0.3, (1,):-0.7, (2,):0.7})
# M = ModuliStableTropicalCurves(1,2)
# # M.second_PL_function([3,-3], phi)

# gamma = PicGraph([0,0], [[1,2,3],[4,5,6]], [(3,4), (5,6)],[0,0])
# gamma.complete_fan(phi)#.cones()
# gamma.list_relevant_flows()
# # gamma.complete_fan(phi, flows=True).cones()
# F = gamma.complete_fan(phi, flows=True)
# F[0].plot()

# A  =[2,-2]
# tpart, ppart = logDR(1,A,2,phi)

# f2 = M.second_PL_function(A, phi)

# DR_cycle(1, A, d=2).vector(2)

# V = GraphStabilitySpace(2,2)
# phi = V(0,{(0,(1,2)):0.3, (1,(1,2)):0.17, (1,(1,)):0.11, (1,):0.15, (2,):-0.1})
# M = ModuliStableTropicalCurves(2,2)
# gamma = StableGraph([0, 0, 0, 0], [[1, 3, 11], [4, 5, 6], [8, 9, 10], [2, 7, 12]], [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12)])
# Pgamma = M.DRPicGraph([2,-2],gamma)
# print(Pgamma)
# F = Pgamma.complete_fan(phi)
# print("decimal", F.cones())

# Zgamma = M.DRPicGraph([0,0],gamma)
# # Zgamma.is_vquasistable(phi)
# # phi2 = V(0,{(0,(1,2)):0.03, (1,(1,2)):0.017, (1,(1,)):0.011, (1,):0.015, (2,):-0.01})
# Zgamma.is_vquasistable(phi2)
# # True, so is small. 
# # F2 = Pgamma.complete_fan(phi2)
# # print(F2.cones())

# Qphi = V(0,{(0,(1,2)):3/10, (1,(1,2)):17/100, (1,(1,)):11/100, (1,):15/100, (2,):-1/10})
# FQ = Pgamma.complete_fan(Qphi)
# print("rational", FQ.cones())

# Zgamma.is_vquasistable(phi)
# Zgamma.is_vquasistable(Qphi)

# phi = V(0,{(0,(1,2)):1/245, (1,(1,2)):17/100, (1,(1,)):11/100, (1,):15/100, (2,):-1/10})
# A = [2,-2]
# gamma = StableGraph([0, 0, 0, 0], [[1, 3, 11], [4, 6, 7], [8, 9, 10], [2, 5, 12]], [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12)])
# Pgamma = M.DRPicGraph(A,gamma)
# F = Pgamma.complete_fan(phi)
# is_affine_complete(F)

# def is_point_of(FF, v):
#     for dim in FF.cones():
#         for C in dim:
#             if C.contains(v):
#                 return True
#     return False

# def point_test(FF, N):
#     d = FF.lattice_dim()
#     for v in IntegerVectors(N, d, min_part = 1):
#         v = [a for a in v]
#         # print(v, is_point_of(FF, v))
#         if not is_point_of(FF, v):
#             return v

# V1 = GraphStabilitySpace(1,3)
# phi1 = V1(0,{(0,(1,2)):1/245, (0,(1,3)):1/249, (0,(2,3)):1/246, (1,):15/100, (2,):-1/10, (3,):-1/100})
# M1 = ModuliStableTropicalCurves(1,3)

# A = [2,0,-2]
# gamma1 = StableGraph([0, 0, 0], [[1, 9, 11], [2, 4, 6], [3, 5, 12]], [(9, 4), (5, 6), (11, 12)])
# Pgamma1 = M1.DRPicGraph(A,gamma1)
# # Zgamma1 = M1.DRPicGraph([0,0],gamma1) # Is small
# F1 = Pgamma1.complete_fan(phi1)
# is_affine_complete(F1)

# V = GraphStabilitySpace(2,3)
# phi = V(0,{(0,(1,2)):0.3, (1,(1,2)):0.17, (0,(1,3)):0.1, (1,(1,3)):0.1, (0,(1,2,3)):0.1, (1,(1,2,3)):0.1, (1,(1,)):0.11, (1,):0.15, (2,):-0.1, (3,):-0.1})
# M = ModuliStableTropicalCurves(2,3)
# gamma = StableGraph([0, 0, 0, 0], [[1, 13, 11], [3, 4, 5, 6], [8, 9, 10], [2, 7, 12]], [(13, 4), (5, 6), (7, 8), (9, 10), (11, 12)])
# Zgamma = M.DRPicGraph([0,0,0],gamma)
# print(Zgamma.is_vquasistable(phi))
# Pgamma = M.DRPicGraph([1,2,-3],gamma)
# # print(Pgamma)
# F = Pgamma.complete_fan(phi)
# print("decimal", len(F.cones()))

# V = GraphStabilitySpace(2,3)
# phi = V(0,{(0,(1,2)):0.3, (1,(1,2)):0.17, (0,(1,3)):0.1, (1,(1,3)):0.1, (0,(1,2,3)):0.1, (1,(1,2,3)):0.1, (1,(1,)):0.11, (1,):0.15, (2,):-0.1, (3,):-0.1})
# M = ModuliStableTropicalCurves(2,3)
# gamma = StableGraph([0, 0], [[1, 2,4,5,6], [3, 7,8,9]], [(4,7), (5, 8), (6, 9)])
# Zgamma = M.DRPicGraph([0,0,0],gamma)
# print(Zgamma.is_vquasistable(phi))
# Pgamma = M.DRPicGraph([3,3,-6],gamma)
# # print(Pgamma)
# F = Pgamma.complete_fan(phi)
# print("decimal", len(F.cones()))

# V = GraphStabilitySpace(2,2)
# phi = V(0,{(0,(1,2)):1, (1,(1,2)):0.1, (1,(1,)):0.11, (1,):0.15, (2,):0.1})
# M = ModuliStableTropicalCurves(2,2)
# # gamma = StableGraph([0, 0, 0, 0], [[1, 3, 11], [4, 5, 6], [8, 9, 10], [2, 7, 12]], [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12)])
# gamma = StableGraph([0, 0], [[1,4,5,6], [2, 7,8,9]], [(4,7), (5, 8), (6, 9)])
# Pgamma = M.DRPicGraph([4,-4],gamma)
# Zgamma = M.DRPicGraph([0,0],gamma)
# print(Zgamma.is_vquasistable(phi))
# print(Pgamma)
# F = Pgamma.complete_fan(phi)
# print("decimal", F.cones())

# V = GraphStabilitySpace(2,2)
# phi = V(0,{(0,(1,2)):1, (1,(1,2)):0.1, (1,(1,)):0.11, (1,):0.15, (2,):0.1})
# PG = PicGraph([0,0],[[1,2,3],[4,5,6]],[(1,4),(2,5),(3,6)], [4,-4])
# FF = PG.complete_fan(phi)
# FF.rays()

(g,n) = (2,2)
V = GraphStabilitySpace(g,n)
phi = V(0,{(0,(1,2)):0.3, (1,(1,2)):0.17, (1,(1,)):0.11, (1,):0.15, (2,):-0.1})                
M = ModuliStableTropicalCurves(2,2)
A  =[2,-2]
f1 = M.first_PP_function(A, 2,phi)  
f2 = M.second_PL_function(A, phi) 
R = PiecewisePolynomialRing(M)
# M.tautological_class(f1,1)
# M.tautological_class(f2,2)


(g,n) = (1,2)
V = GraphStabilitySpace(g,n)
phi = V(0,{(0,(1,2)):3, (1,):0.1, (2,):-0.1}) 
M = ModuliStableTropicalCurves(g,n)
A  =[6,-6]
f1 = M.first_PP_function(A, 1,phi)  
f2 = M.second_PL_function(A, phi) 
R = PiecewisePolynomialRing(M)