r"""
Old implementation of stable graph isomorphism and automorphism group
computation.

These are now available as methods of ``StableGraph``.
"""
#*****************************************************************************
#       Copyright (C) 2019 Johannes Schmitt <jo314schmitt@googlemail.com>
#                     2019 Jason van Zelm <jason.vanzelm@outlook.com>
#                     2019 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
#*****************************************************************************

from sage.combinat.permutation import Permutations
import itertools

#computes union of dictionaries
def dicunion(*dicts):
    return dict(itertools.chain.from_iterable(dct.items() for dct in dicts))

def GraphIsom(G,H,check=False):
    #TODO: Insert quick hash-check if G,H can be isomorphic at all
    if (G.invariant() != H.invariant()):
        return []

    Isomlist=[]    # list of isomorphisms that will be returned
    IsoV={} # working vertex-dictionary
    IsoL={j:j for j in G.list_markings()} # working leg-dictionary

    for j in G.list_markings():
        vG=G.vertex(j)
        vH=H.vertex(j)

        # if vertices containing j have different genera or degrees in G, there is no automorphism
        # also if the markings give contradictory information where the vertices go, there is no automorphism
        if (G.genera[vG] != H.genera[vH]) or (len(G.legs[vG]) != len(H.legs[vH])) or (vG in IsoV and IsoV[vG] != vH):
            return []
        # otherwise add known association of vertices to IsoV
        IsoV[vG]=vH
    # Now vG and vH contain all information prescribed by markings, proceed to assign markingless vertices
    # Create dictionaries gdG, gdH associating to tuples (genus, degree) the indices of markingless vertices in G,H with those data
    gdG={}
    gdH={}


    for v in range(len(G.genera)):
        if v not in IsoV:
            gd=(G.genera[v],len(G.legs[v]))
            if gd in gdG:
                gdG[gd]+=[v]
            else:
                gdG[gd]=[v]
    for v in range(len(H.genera)):
        if not v in IsoV.values():
            gd=(H.genera[v],len(H.legs[v]))
            if gd in gdH:
                gdH[gd]+=[v]
            else:
                gdH[gd]=[v]


    if set(gdG) != set(gdH):
        return []

    VertIm=[]    # list (for all keys (g,d) of gdG) of lists of all possible dictionary-bijections from gdG(gd) to gdH(gd)


    for gd in gdG:
        if len(gdG[gd]) != len(gdH[gd]):
            return []
        P=Permutations(len(gdG[gd]))
        ind=list(range(len(gdG[gd])))
        VertIm+=[ [ {gdG[gd][i]:gdH[gd][p[i]-1 ] for i in ind} for p in P] ]

    # Now VertIm is a list of the form [[{0:0, 1:1},{0:1, 1:0}], [{2:2}]]
    # Iterate over all possible combinations
    for VI in itertools.product(*VertIm):
        continueloop=False
        IsoV2=dicunion(IsoV,*VI)    #IsoV2 is now complete dictionary of vertices

        LegIm=[] # list (for all (ordered) pairs of vertices of G) of lists of dictionaries associating legs of edges connecting the pair to legs in H connecting the image pair

        #TODO: possibly want quick check that now graphs are actually isomorphic

        # first look at loops of G
        for v in range(len(G.genera)):
            EdG=G.edges_between(v,v)

            EdH=H.edges_between(IsoV2[v],IsoV2[v])
            if len(EdG) != len(EdH):
                continueloop=True
                break

            LegImvv=[]

            # P gives the ways to biject from EdG to EdH, but additionally for each edge we have to decide to which of the two legs of the target edge it goes
            P=Permutations(len(EdG))
            ran=list(range(len(EdG)))
            choic=len(EdG)*[[0 ,1 ]]
            for p in P:
                for o in itertools.product(*choic):
                    #Example: EdG=[(1,2),(3,4)], EdH=[(6,7),(9,11)], p=[2,1], o=[0,1] -> {1:9, 2:11, 3:7, 4:6}
                    di=dicunion({EdG[i][0 ] : EdH[p[i]-1 ][o[i]] for i in ran},{EdG[i][1 ] : EdH[p[i]-1 ][1 -o[i]] for i in ran})
                    LegImvv+=[di]
            LegIm+=[LegImvv]
        if continueloop:
            continue

        # now look at edges from v to w
        for v in range(len(G.genera)):
            if continueloop:
                break
            for w in range(v+1 ,len(G.genera)):
                EdG=G.edges_between(v,w)
                EdH=H.edges_between(IsoV2[v],IsoV2[w])
                if len(EdG) != len(EdH):
                    continueloop=True
                    break


                LegImvw=[]

                # P gives the ways to biject from EdG to EdH
                P=Permutations(len(EdG))
                ran=list(range(len(EdG)))
                for p in P:
                    #Example: EdG=[(1,2),(3,4)], EdH=[(6,7),(9,11)], p=[2,1] -> {1:9, 2:11, 3:6, 4:7}
                    di=dicunion({EdG[i][0 ] : EdH[p[i]-1 ][0 ] for i in ran},{EdG[i][1 ] : EdH[p[i]-1 ][1 ] for i in ran})
                    LegImvw+=[di]
                LegIm+=[LegImvw]

        if continueloop:
            continue

        # if program runs to here, then IsoV2 is a bijection of vertices respecting the markings,
        # LegIm is a list of lists of dictionaries giving bijections of non-marking legs that respect
        # the map of vertices and edges; it remains to add the various elements to IsoL and return them
        Isomlist += [[IsoV2, dicunion(IsoL,*LegDics)] for LegDics in itertools.product(*LegIm)]

        if check and Isomlist:
            return Isomlist

    return Isomlist
