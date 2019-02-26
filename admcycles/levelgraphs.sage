#!  /usr/local/bin/sage

from admcycles import *

class LevelGraph(stgraph):
    def __init__(self,genera,legs,edges,poleorders,levels):
        stgraph.__init__(self,genera,legs,edges)
        self.poleorders = poleorders
        self.levels = levels # what is the best way to encode them??
