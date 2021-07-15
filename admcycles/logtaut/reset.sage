import importlib
import admcycles
from admcycles.logtaut import *
importlib.reload(admcycles.logtaut.picgraph)
importlib.reload(admcycles.logtaut)
from admcycles.logtaut import *



PG = PicGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [6,-6])


PPG = PicPhiGraph([0,0],[[1,2,3],[4,5,6,7]],[(1,4),(2,5),(3,6)], [[1,-1], [(1,4), (2,5)]])
