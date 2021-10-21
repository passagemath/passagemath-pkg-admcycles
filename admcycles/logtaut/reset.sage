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


V = GraphStabilitySpace(1,2)
phi = V(0,{(0,(1,2)):3, (1,):0.1, (2,):-0.1})
# M = ModuliStableTropicalCurves(1,2)
# M.second_PL_function([3,-3], phi)

gamma = PicGraph([0,0], [[1,2,3],[4,5,6]], [(3,4), (5,6)],[0,0])
gamma.complete_fan(phi)#.cones()
gamma.list_relevant_flows()
# gamma.complete_fan(phi, flows=True).cones()