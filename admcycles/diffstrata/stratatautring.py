from __future__ import absolute_import
from __future__ import print_function

# pylint does not know sage
from sage.structure.sage_object import SageObject # pylint: disable=import-error
from sage.rings.rational_field import QQ # pylint: disable=import-error
from sage.misc.cachefunc import cached_function # pylint: disable=import-error
from sage.misc.flatten import flatten # pylint: disable=import-error

import admcycles.diffstrata.stratum

from copy import deepcopy

#######################################################################
#######################################################################
###### Point Dictionaries
#######################################################################
## * Points on generalised strata are of the form (i,j) where i is the
##      index of the component and j is the index in the signature of
##      the component.
## * An EmbeddedLevelGraph is a LevelGraph together with a dictionary
##      mapping all non-half-edges (i.e. marked points) to the the points
##      of the associated stratum.
##      Note that the numbering of points starts with 1 while the indices
##      of the signatures start with 0. I.e. in the case of a gen. stratum
##      with only one component, the dictionary is i -> (0,i-1).
## * For clutching, we need dictionaries that map points of strata to
##      points of other strata. This allows us to embed clutched LevelGraphs
##      by composition.
## * When splitting a BIC into top and bottom, we consequently need to
##      remember the dictionary that maps marked points of the top and
##      bottom  gen. stratum into the points of stratum the BIC was
##      embedded into.
##
## Thus, a splitting of a BIC inside stratum X must result in two generalised 
## strata, top and bottom, as well as three dictionaries:
##      * emb_top: points of top -> points of X
##      * emb_bot: points of bottom -> points of X
##      * clutching: points of top -> points of bottom
## All of these dictionaries are injective, the keys of emp_top and clutching
## give a partition of the points of top, the keys of emb_bot and the values
## of clutching give a partition of the points of bottom and the values of
## emb_top and emb_bot give a partition of the points of X.
#######################################################################
#######################################################################

def clutch(X, top, bottom, clutch_dict, emb_dict_top, emb_dict_bot, adddata=False,
            middle=None, clutch_dict_lower={}, clutch_dict_long={}, emb_dict_mid={}):
    """
    Clutch EmbeddedLevelGraphs top and bottom to get a new EmbeddedLevelGraph.

    If middle is specified, we do a "double clutching" top - middle - bottom to
    give a graph in X.
    NOTE: 
        * this cannot be split into two steps, as the intermediate graph is
            not a graph in X!
        * We include the possibility to clutch points in the top component *past*
            the middle to the bottom component (long edges!)

    This is the inverse procedure to EmbeddedLevelGraph.split() and .doublesplit().

    Note that if top or bottom is None, we return None.
    
    Args:
        X (GeneralisedStratum): Stratum that the clutched graph will live in
        top (EmbeddedLevelGraph): Top component to be clutched
        bottom (EmbeddedLevelGraph): Bottom component to be clutched
        middle (EmbeddedLevelGraph, optional, defaults to None): Middle component to
            be clutched.
        clutch_dict (dict): The dictionary giving the clutching information,
            (i.e. the edges that will be inserted).
            In the case of a "simple clutch", i.e. top to bottom with no middle,
            a dictionary:
                point on top stratum -> point on bottom stratum
            In the case of a middle graph, i.e. a "double clutching":
                point on top stratum -> point on middle stratum.
            In this case, we also need clutch_dict_lower for the other clutching
            and clutch_dict_long for the long edges.
        clutch_dict_lower (dict, optional): In the case of a "double clutching", the
            info for the "lower" clutching, i.e. a dictionary
                point on middle stratum -> point on bottom stratum
        clutch_dict_long (dict, optional): In the case of a "double clutching", the
            info for the "long edges", i.e. a dictionary
                point on top stratum -> point on bottom stratum
        emb_dict_top (dict): dictionary giving the embedding of the resulting
            EmbeddedLevelGraph, i.e. points on top stratum -> point on
            enveloping stratum.
        emb_dict_bot (dict): dictionary giving the embedding of the resulting
            EmbeddedLevelGraph, i.e. points on bottom stratum -> point on
            enveloping stratum.
        emb_dict_mid (dict, optional): dictionary giving the embedding of the 
            resulting EmbeddedLevelGraph, i.e. points on middle stratum -> point on
            enveloping stratum.
        adddata (bool, optional): Return leg dictionary (see below for details).
            Defaults to False.
  
    Returns:
        EmbeddedLevelGraph: Clutched LevelGraph together with embedding.
    
    If adddata=True:

    Returns:
        tuple: EmbeddedLevelGraph: as above
            leg_dictionaries: tuple consisting of two 
            NO!!! TRY TO ONLY WORK WITH STRATA POINTS and top/bot_to_bic...
    
    EXAMPLES ::

        sage: from admcycles.diffstrata import *
        sage: X=GeneralisedStratum([Signature((1,1))])
        sage: X.bics[1]
        EmbeddedLevelGraph(LG=LevelGraph([1, 1, 0],[[1], [2], [3, 4, 5, 6]],[(2, 5), (1, 6)],{1: 0, 2: 0, 3: 1, 4: 1, 5: -2, 6: -2},[0, 0, -1],True),dmp={3: (0, 0), 4: (0, 1)},dlevels={0: 0, -1: -1})
        sage: X.bics[1].split()
        (LevelStratum(sig_list=[Signature((0,)), Signature((0,))],res_cond=[],leg_dict={1: (0, 0), 2: (1, 0)},xi_top=None),
        LevelStratum(sig_list=[Signature((1, 1, -2, -2))],res_cond=[[(0, 3)], [(0, 2)]],leg_dict={3: (0, 0), 4: (0, 1), 5: (0, 2), 6: (0, 3)},xi_top=None),
        {(0, 0): (0, 3), (1, 0): (0, 2)},
        {},
        {(0, 0): (0, 0), (0, 1): (0, 1)})
        sage: clutch(X,*X.bics[1].split())
        EmbeddedLevelGraph(LG=LevelGraph([1, 1, 0],[[1], [2], [3, 4, 5, 6]],[(2, 5), (1, 6)],{1: 0, 2: 0, 3: 1, 4: 1, 5: -2, 6: -2},[0, 0, -1],True),dmp={3: (0, 0), 4: (0, 1)},dlevels={0: 0, -1: -1})

        sage: all(clutch(X,*B.split()).is_isomorphic(B) for B in X.bics)
        True

        The same works for 3-level graphs and doublesplit:

        sage: X=GeneralisedStratum([Signature((1,1))])
        sage: assert all(G.is_isomorphic(clutch(**G.doublesplit())) for G in X.all_graphs[2])
        sage: X=GeneralisedStratum([Signature((2,2,-2))])
        sage: assert all(G.is_isomorphic(clutch(**G.doublesplit())) for G in X.all_graphs[2])  # long time (4 seconds)
    """
    if top is None or bottom is None:
        return None
    ## Build new EmbeddedLevelGraph:
    ## This is somewhat similar to levelstratum's unite_embedded_graphs
    ## but here the result is embedded into a _different_ stratum!
    # In case top, middle or bottom are LevelStrata, we replace them by their smooth
    # component (this is mainly to allow clutch to eat the output of split...)
    if isinstance(top, admcycles.diffstrata.levelstratum.LevelStratum):
        top = top.smooth_LG
    if isinstance(bottom, admcycles.diffstrata.levelstratum.LevelStratum):
        bottom = bottom.smooth_LG
    if isinstance(middle, admcycles.diffstrata.levelstratum.LevelStratum):
        # in particular, middle is not None!
        middle = middle.smooth_LG
    # genera simply get combined
    if middle is None:
        newgenera = top.LG.genera + bottom.LG.genera
    else:
        newgenera = top.LG.genera + middle.LG.genera + bottom.LG.genera
    # We renumber the levels consecutively starting at 0.
    top_levels = top.LG.numberoflevels()
    top_level_dict = {top.LG.internal_level_number(l) : -l for l in range(top_levels)}
    newlevels = [top_level_dict[l] for l in top.LG.levels]
    if middle is None:
        mid_levels = 0
        mid_level_dict = {}
    else:
        # the levels of the middle component have to be shifted:
        mid_levels = middle.LG.numberoflevels()
        mid_level_dict = {middle.LG.internal_level_number(l) : -l - top_levels
                                for l in range(mid_levels)}
        newlevels += [mid_level_dict[l] for l in middle.LG.levels]
    bot_levels = bottom.LG.numberoflevels()
    # The levels of the bottom component have to be shifted by both top and middle:
    bot_level_dict = {bottom.LG.internal_level_number(l) : -l - top_levels - mid_levels
                                for l in range(bot_levels)}
    newlevels += [bot_level_dict[l] for l in bottom.LG.levels]
    # TODO: What is a sensible level dictionary?
    # At the moment, we choose the identity.
    newdlevels = {-l : -l for l in range(top_levels + mid_levels + bot_levels)}
    # The legs have to be renumbered in analogy to levelstratum's unite_embedded_graphs:
    newlegs = []
    newedges = []
    newpoleorders = {}
    newdmp = {}  # the new embedding is given by the emb_dicts
    # For adding the new edges, we have to record the new leg numbers and this will
    # happen at different stages (on each component).
    # The idea is, for each set of edges, to create a list of the form
    # [(starting leg 1, starting leg 2,....), (ending leg 1, ending leg 2,...)]
    # and then zip these lists to create the edges.
    # The points are currently stored (as points on the respective stratum) in the 
    # various clutching dictionaries.
    # We want to move them to lists of the form described above.
    if middle is None:
        # If this is a "simple clutch", we only have to add edges between top
        # and bottom.
        clutch_edges = []  # the new edges to be added
    else:
        # Otherwise, we have to distinguish between:
        # * edges from top to middle:
        clutch_edges_tm = []
        # * edges from middle to bottom:
        clutch_edges_mb = []
        # * and edges from top to bottom (going past middle):
        clutch_edges_tb = []
    leg_number_shift = 0  # the shift for renumbering legs
    legs = 0  # leg counter
    # we remember the leg dictionary if required:
    if adddata:
        leg_dictionaries = []
    # We now go through the components, starting with the top:
    #
    # Note that we also have to choose the appropriate embedding dictionary.
    # We will also have to record the clutching information, as the points are all 
    # going to be renamed, so we have to remember who will be clutched.
    #
    if middle is None:
        # in the "simple clutch" case, it makes sense to also pass
        # the clutch points to each component; these are stored in clutch_dict
        comp_data = ((top,emb_dict_top,clutch_dict.keys()), 
                     (bottom, emb_dict_bot, clutch_dict.values()))
    else:
        # We have to sort out the clutching in the loop anyway, so we just pass a dummy.
        comp_data = ((top, emb_dict_top, {}),
                     (middle, emb_dict_mid, {}),
                     (bottom, emb_dict_bot, {}))
    # emb_g: graph to be clutched
    # emb_dict: dictionary 
    #   marked points of the enveloping stratum of emb_g -> points of X
    for emb_g, emb_dict, clutch_points in comp_data:
        leg_dict = {}  # old number -> new number
        for i, l in enumerate(flatten(emb_g.LG.legs)):
            # the point numbers on bottom component are shifted by the top number
            newlegnumber = leg_number_shift + i + 1
            leg_dict[l] = newlegnumber
            # while we're at it, we add the pole orders:
            newpoleorders[newlegnumber] = emb_g.LG.poleorders[l]
            legs += 1
            # For the dictionary of marked points (for the embedding), we
            # must distinguish if this is a marked point or a half-edge.
            # Marked points are simply the ones for which we have a key
            # in emb_dict :-)
            # The newdmp must then map this point to the image of its dmp in
            # the new stratum, i.e. the image under emb_dict:
            # Note that emb_dict eats stratum points, i.e. the image of the 
            # leg under dmp.
            try:
                newdmp[newlegnumber] = emb_dict[emb_g.dmp[l]]
            except KeyError:
                pass
        leg_number_shift += legs
        # build (nested) list of legs:
        newlegs += [[leg_dict[l] for l in comp] for comp in emb_g.LG.legs]
        # finally, the edges are renumbered accordingly:
        newedges += [(leg_dict[e[0]], leg_dict[e[1]]) for e in emb_g.LG.edges]
        # We now record the clutching information:
        # Note that the points to be clutched are points on the Stratum!
        #
        # Because everything was renamed with leg_dict, we need to *now* remember
        # the edges to clutch (see discussion above).
        #
        # For this, we now have to distinguish if we're working with
        # two or three components: 
        # * In the two component case, the points to be clutched are
        #   the keys (top) and values (bottom) of clutch_dict.
        #   Said differently: clutch_dict encodes the edges that will be added.
        if middle is None:
            # We save "half" of the clutch points in each step, afterwards we just
            # have to combine these lists to obtain all new edges.
            clutch_edges.append(tuple(leg_dict[emb_g.dmp_inv[p]] for p in clutch_points))
        # * In the three component case, 
        #       * the *keys* of clutch_dict are points of the *top* component
        #       * the *values* clutch_dict are those points on the *middle* component that
        #           are clutched to the *top* component
        #       * the *keys* of clutch_dict_lower are points of the *middle* component
        #       * the *values* of clutch_dict_lower are points of the *bottom* component that
        #           are clutched to the *middle* component
        #       * the *keys* of clutch_dict_long are points of the *top* component
        #       * the *values* of clutch_dict_long are points of the *bottom* component that
        #           are clutched to the *top* component (long edges going past the middle)
        #   Said differently:
        #       * clutch_dict encodes edges top - middle
        #       * clutch_dict_lower encodes edges middle - bottom
        #       * clutch_dict_long encodes edges top - bottom (long edges going past middle)
        else:
            # We save the tuple of legs on the current component:
            if emb_g is top:
                clutch_edges_tm.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict.keys()
                ))
                clutch_edges_tb.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict_long.keys()
                ))
            elif emb_g is middle:
                clutch_edges_tm.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict.values()
                ))
                clutch_edges_mb.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict_lower.keys()
                ))
            else:
                assert emb_g is bottom
                clutch_edges_tb.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict_long.values()
                ))
                clutch_edges_mb.append(tuple(
                    leg_dict[emb_g.dmp_inv[p]] for p in clutch_dict_lower.values()
                ))
        # save leg dictionary:
        if adddata:
            leg_dictionaries.append(leg_dict.copy())
    # Now the actual clutching happens, i.e. adding in the extra edges between  
    # the points of clutch_dict:
    if middle is None:
        assert len(clutch_edges) == 2
        newedges += zip(*clutch_edges)
    else:
        assert len(clutch_edges_tm) == 2
        assert len(clutch_edges_tb) == 2
        assert len(clutch_edges_mb) == 2
        newedges += zip(*clutch_edges_tm) + zip(*clutch_edges_tb) + zip(*clutch_edges_mb)

    LG = admcycles.diffstrata.levelgraph.LevelGraph(
        newgenera, newlegs, newedges, newpoleorders, newlevels
    )

    ELG = admcycles.diffstrata.levelstratum.EmbeddedLevelGraph(X, LG, newdmp, newdlevels)

    if not ELG.is_legal():
        # This should not happen if R-GRC is checked!
        # print("Illegal clutch attempted: %r, %r" % (top,bottom))
        raise RuntimeError("Illegal clutch, this should not happen anymore!")

    if adddata:
        return ELG, leg_dictionaries
    else:
        return ELG

class GenDegenerationGraph(SageObject):
    """
    The degeneration graph of the Generalised Stratum X.

    A degeneration graph of a (generalised) stratum is built recursively.
    For that we need to know:
        * The BICs inside X
        * For each BIC its top and bottom component (generalised strata)
        * For each BIC the clutching map of these components
        * For each top and bottom component of each BIC an embedding of their 
            respective BICs into BIC(X)
    This allows us to translate products of BICs on X into clutchings of
    products of BICs on top and bottom components and gives a recursive
    procedure to compute the LevelGraph(s) for any product of BICs in X.
    
    Args:
        X (GeneralisedStratum): The GeneralisedStratum we give the degeneration
            graph of.
    """
    def __init__(self,X):
        self.X = X
        self.n = len(self.X.bics)  # possibly generates all bics of X (!)
        self._top_to_bic = [None for _ in range(self.n)]  # initialise on demand
        self._bot_to_bic = [None for _ in range(self.n)]  # initialise on demand
        self._middle_to_bic = {}  # initialise on demand
        self._top_to_bic_inv = [None for _ in range(self.n)]  # initialise on demand
        self._bot_to_bic_inv = [None for _ in range(self.n)]  # initialise on demand
        self._middle_to_bic_inv = {}  # initialise on demand
        # Note that while top_to_bic and bot_to_bic aren't injective, their
        # images are disjoint, i.e. we can remove the guys we found for top
        # from the ones we're searching through for bot (and vice versa).
        # This happens for every bic, though.
        self._unused_bics_top = [[i for i in range(self.n)] for _ in range(self.n)]
        self._unused_bics_bot = [[i for i in range(self.n)] for _ in range(self.n)]
        # To build all LevelGraphs inside a (generalised) stratum, we store all
        # tuples of indices of bics that give a (non-empty!) 3-level graph:
        # Note that the multiplicities tell us something about automorphisms
        # so we keep track of them and the set in parallel (use _append_tripe_prod() !!)
        self._triple_prods = []
        self._triple_prod_set = set()
        self._triple_prod_set_list = None

    def __repr__(self):
        return "GenDegenerationGraph(X=%r)" % self.X
    
    def _append_triple_prod(self,t):
        ## append the tuple t to _triple_prods (both the list and the set...)
        self._triple_prods.append(t)
        self._triple_prod_set.add(t)
    
    @property
    def triple_prods(self):
        """
        A list of profiles of the 3-level graphs in X.

        Note that this is generated on first call.
        
        Returns:
            list: list of tuples of length two of indices of X.bics.
        """
        if self._triple_prod_set_list is None:
            # the easiest way to initialise is to initialise all bic maps:
            for i in range(self.n):
                self.top_to_bic(i)
                self.bot_to_bic(i)
            self._triple_prod_set_list = list(self._triple_prod_set)
        return self._triple_prod_set_list
    
    def top_to_bic(self,i):
        """
        A dictionary indices of BICs of X.bic[i].top -> indices of X.bics.

        Note that this is created once and then reused.
        
        Args:
            i (int): Index of X.bics
        
        Raises:
            RuntimeError: Raised if the squish of the clutching of a degeneration of 
                the top component with X.bic[i].bot is not found in X.bics.
        
        Returns:
            dict: Dictionary mapping BICs of X.bic[i].top to indices of X.bics.
        """
        if self._top_to_bic[i] is None:
            B = self.X.bics[i]
            top_to_bic = {}  # index of B.top.bics -> index of X.bics
            for j, Bt in enumerate(B.top.bics):
                # Note that Bt is embedded (as a Graph) into B.top
                # B.top is embedded (as a stratum) into B (via B.emb_top)
                G = clutch(self.X,Bt,B.bot,B.clutch_dict,B.emb_top,B.emb_bot)
                if G is None:
                    # illegal clutch:
                    raise RuntimeError("Illegal clutch, this should not happen anymore!")
                # Because the degeneration is clutched on top, squishing the
                # bottom level gives a new divisor (i.e. delta(1))
                squished_bic = G.delta(1)
                for im_j in self._unused_bics_top[i]:
                    if im_j == i: 
                        continue  # B^2 is empty
                    if squished_bic.is_isomorphic(self.X.bics[im_j]):
                        top_to_bic[j] = im_j
                        # Record profile of the 3-level graph:
                        self._append_triple_prod((im_j,i))
                        if self._bot_to_bic[i] is None:
                            # otherwise bot_to_bic has already been constructed and
                            # this is futile...
                            try:
                                self._unused_bics_bot[i].remove(im_j)
                            except ValueError:
                                # this is a case where the map is non-injective
                                pass
                        break
                else:  # no break
                    raise RuntimeError("delta(1) of %s, %s, not found in list of BICs of %s"
                        % (G,squished_bic,self.X)
                    )
            self._top_to_bic[i] = top_to_bic.copy()
        return self._top_to_bic[i]

    def bot_to_bic(self,i):
        """
        A dictionary indices of BICs of X.bic[i].bot -> indices of X.bics.

        Note that this is created once and then reused.
        
        Args:
            i (int): Index of X.bics
        
        Raises:
            RuntimeError: Raised if the squish of the clutching of a degeneration of 
                the bottom component with X.bic[i].top is not found in X.bics.
        
        Returns:
            dict: Dictionary mapping BICs of X.bic[i].bot to indices of X.bics.
        """
        if self._bot_to_bic[i] is None:
            B = self.X.bics[i]
            bot_to_bic = {}  # index of B.top.bics -> index of X.bics
            for j, Bb in enumerate(B.bot.bics):
                # Note that Bb is embedded (as a Graph) into B.bot
                # B.bot is embedded (as a stratum) into B (via B.emb_bot)
                G = clutch(self.X,B.top,Bb,B.clutch_dict,B.emb_top,B.emb_bot)
                if G is None:
                    # illegal clutch:
                    raise RuntimeError("Illegal clutch, this should not happen anymore!")
                # Because the degeneration is clutched on bottom, squishing the
                # top level gives a new divisor (i.e. delta(2))
                squished_bic = G.delta(2)
                for im_j in self._unused_bics_bot[i]:
                    if im_j == i: 
                        continue  # B^2 is empty
                    if squished_bic.is_isomorphic(self.X.bics[im_j]):
                        bot_to_bic[j] = im_j
                        # Record profile of the 3-level graph:
                        self._append_triple_prod((i,im_j))
                        if self._top_to_bic[i] is None:
                            # otherwise top_to_bic has already been constructed and
                            # this is futile...
                            try:
                                self._unused_bics_top[i].remove(im_j)
                            except ValueError:
                                # this is a case where the map is non-injective
                                pass
                        break
                else:  # no break
                    raise RuntimeError("delta(2) of %s, %s, not found in list of BICs of %s"
                        % (G,squished_bic,self.X)
                    )
            self._bot_to_bic[i] = bot_to_bic.copy()
        return self._bot_to_bic[i]
    
    def middle_to_bic(self,enh_profile):
        """
        A dictionary for each 3-level graph mapping (indiced of) BICs of the middle level
        to (indices of) BICs of the enveloping stratum.
        
        Args:
            enh_profile (tuple): Enhanced profile of a 3-level graph.
        
        Raises:
            RuntimeError: Raised if enh_profile is not a 3-level graph.
            RuntimeError: Raised if a degeneration of the middle level is isomorphic
                    (after squishing) to more than one BIC of X.
            RuntimeError: Raised if no isomorphic BIC of X is found.
        
        Returns:
            dict: dictionary: indices of bics of the middle level -> indices of X.bics
        
        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])
            sage: X.DG.middle_to_bic(((7,2),0))
            {0: 4}
            sage: X.DG.middle_to_bic(((7,2),1))
            {0: 4, 1: 6, 2: 4}
            sage: len(X.lookup((7,4,2)))
            2
            sage: len(X.lookup((7,6,2)))
            1
        """
        if enh_profile not in self._middle_to_bic:
            p, i = enh_profile
            if len(p) != 2:
                raise RuntimeError("Only 3-level graphs have a well-defined middle! %r" % enh_profile)
            # The dictionary we want to create:
            mid_to_bic = {}
            G = self.X.lookup_graph(p,i)
            # The easiest thing is to split the graph and reuse all the clutching
            # info this yields, replacing the middle level by one of its BICs:
            clutching_info = G.doublesplit()
            L = clutching_info['middle']
            # candidates are those BICs that appear as bottom degenerations
            # of the top level *and* as top degenerations of the bottom level:
            candidates = set()
            top_deg = set(self.top_to_bic(p[1]).values())
            for b in self.bot_to_bic(p[0]).values():
                if b in top_deg:
                    candidates.add(b)
            # We now clutch in degenerations of the middle level:
            for i, B in enumerate(L.bics):
                clutching_info['middle'] = B
                H = clutch(**clutching_info)
                # We now apply to delta to find the new BIC.
                # Note that delta is shifted with regard to the profile numbering.
                # It also allows us to recover p:
                assert H.delta(1).is_isomorphic(self.X.bics[p[0]])
                assert H.delta(3).is_isomorphic(self.X.bics[p[1]])
                # delta(2) is the one we are interested in:
                XB = H.delta(2)
                for b in candidates:
                    if XB.is_isomorphic(self.X.bics[b]):
                        # check if more than one is found
                        if i in mid_to_bic:
                            raise RuntimeError("BIC %r of %r seems to be isomorphic to several BICs of %r!" % (i,L,self.X))
                        mid_to_bic[i] = b
                if i not in mid_to_bic:
                    raise RuntimeError("BIC %r of %r not found in BICs of %r!" % (i,L,self.X))
            self._middle_to_bic[enh_profile] = mid_to_bic.copy()
        return self._middle_to_bic[enh_profile]
    
    def top_to_bic_inv(self,i):
        """
        Inverse of top_to_bic.

        More Precisely: A dictionary assigning indices of X.bics a list of indices of
        X.top.bics. Note that this can be more than one (if the intersection is not
        irreducible).

        Note also that not all indices of X.bics are keys (but if not, they should be
        keys of bot_to_bic_inv)!
        
        Args:
            i (int): index of X.bics
        
        Returns:
            dict: index of X.bics -> list of indices of X.top.bics.
        """
        if self._top_to_bic_inv[i] is None:
            self._top_to_bic_inv[i] = {}
            d = self.top_to_bic(i)  # possibly built here (!)
            for j, im_j in d.items():
                try: 
                    self._top_to_bic_inv[i][im_j].append(j)
                except KeyError:
                    self._top_to_bic_inv[i][im_j] = [j]
        return self._top_to_bic_inv[i]

    def bot_to_bic_inv(self,i):
        """
        Inverse of bot_to_bic.

        More Precisely: A dictionary assigning indices of X.bics a list of indices of
        X.bot.bics. Note that this can be more than one (if the intersection is not
        irreducible).

        Note also that not all indices of X.bics are keys (but if not, they should be
        keys of top_to_bic_inv)!
        
        Args:
            i (int): index of X.bics
        
        Returns:
            dict: index of X.bics -> list of indices of X.bot.bics.
        """
        if self._bot_to_bic_inv[i] is None:
            self._bot_to_bic_inv[i] = {}
            d = self.bot_to_bic(i)  # possibly built here (!)
            for j, im_j in d.items():
                try: 
                    self._bot_to_bic_inv[i][im_j].append(j)
                except KeyError:
                    self._bot_to_bic_inv[i][im_j] = [j]
        return self._bot_to_bic_inv[i]

    def middle_to_bic_inv(self,enh_profile):
        """
        Inverse of middle_to_bic.

        More Precisely: A dictionary assigning indices of X.bics a list of indices of
        {middle level of enh_profile}.bics. 
        Note that this can be more than one (if the intersection is not
        irreducible).

        Args:
            enh_profile (tuple): enhanced profile of a 3-level graph.
        
        Returns:
            dict: index of X.bics -> list of indices of {middle level of enh_profile}.bics.
        
        EXAMPLES ::

            sage: from admcycles.diffstrata import *
            sage: X=GeneralisedStratum([Signature((4,))])
            sage: X.DG.middle_to_bic(((7,2),1))
            {0: 4, 1: 6, 2: 4}
            sage: X.DG.middle_to_bic_inv(((7,2),1))
            {4: [0, 2], 6: [1]}
        """
        if enh_profile not in self._middle_to_bic_inv:
            self._middle_to_bic_inv[enh_profile] = {}
            d = self.middle_to_bic(enh_profile)  # possibly built here (!)
            for j, im_j in d.items():
                try: 
                    self._middle_to_bic_inv[enh_profile][im_j].append(j)
                except KeyError:
                    self._middle_to_bic_inv[enh_profile][im_j] = [j]
        return self._middle_to_bic_inv[enh_profile]

############
### DEPRECATED!!!!!

# class DegenerationGraph (SageObject):
#     """
#     The degeneration graph of the Stratum X.

#     This class will contain objects DegLG for every graph in X together with the graph morphisms that give the (un)degenerations.

#     INPUT:

#     * X : Stratum

#     Note that we implicitly assume that X knows all its non-horizontal divisors, i.e. that X.nh_graphs() has been generated!

#     The main reason to have this as a separate class is that we don't care how nh_graphs() was calculated and can extract once and for all the stuff we need to calculate with the DegLGes.

#     EXAMPLES ::

#         sage: from admcycles.diffstrata import *
#         sage: X=Stratum((1,1),bare=True); X.find_all(quiet=True)
#         Projective stratum of signature (1, 1)
#         All preimages calculated!
#         Stratum (1, 1)
#         Total graphs found: 37
#         More precisely, we now have
#         1 graphs of codimension 0 ; of these 0 have a horizontal edge.
#         5 graphs of codimension 1 ; of these 1 have a horizontal edge.
#         11 graphs of codimension 2 ; of these 7 have a horizontal edge.
#         14 graphs of codimension 3 ; of these 13 have a horizontal edge.
#         6 graphs of codimension 4 ; of these 6 have a horizontal edge.
#         Total graphs: 37
#         All graphs found are stored in .graph_list()
#         Adopting graphs....
#     """

#     ### old test:
#         # sage: R=DegenerationGraph(X)
#         # Setting up Degeneration graph for Projective stratum of signature (1, 1)
#         # We have 4 (non-horizontal) divisors.
#         # Writing each level graph as a product of divisors...
#         # Done.
#         # Recomputing undegenerations...
#         # Done.
#         # Initialsing all psi classes
#         # 60 psi classes created.

#     def __init__(self,X):
#         self._X = X
#         print("Setting up", self)
#         # data of X that we need in DegLGes
#         self._BIC_list = [[g,g.invariant()] for g in X.nh_graphs()[1]] # maybe do this through caching like in admcycles?
#         # We number the Divisors sorted by their invariants:
#         self._BIC_list = sorted(self._BIC_list,key=lambda k: k[1])
#         self._BIC = [g for g,inv in self._BIC_list]
#         self._BIC_inv = [inv for g,inv in self._BIC_list]
#         self._n = X.dim()
#         self._N = len(self._BIC)
#         print("We have", self._N, "(non-horizontal) divisors.")
#         print("Writing each level graph as a product of divisors...")
#         self._graphs = [] # only nh graphs considered!
#         self._graph_prods = [] # record [indices of BIC,uniqueness]
#         self._setup_graph_lists()
#         print("Done.")
#         print("Recomputing undegenerations...")
#         for gl in self._graphs:
#             for g in gl:
#                 g._find_undegenerations()
#         print("Done.")
#         print("Initialsing all psi classes")
#         print(self._init_psis(), "psi classes created.")

#     def __repr__(self):
#         return "DegenerationGraph(X=%r)" % self._X
#     def __str__(self):
#         return "Degeneration graph for %s" % self._X

#     def _find_in_BICs(self,G):
#         """
#         Find index of G in BIC.

#         Returns a tuple (i,iso), where i is the index in _BIC and iso is the isomorphism G -> _BIC[i], or False (+ printed warning) if graph not found.

#         This is a reimplementation of admcycles deggrfind; as we don't have caching yet, this lives inside this class where the invariants of BIC were computed once in the constructor.

#         TODO : sort out isomorphisms!
#         """
#         Ginv = G.invariant()
#         for i,inv in enumerate(self._BIC_inv):
#             if Ginv == inv:
#                 (isobool,isos) = G.is_isomorphic(self._BIC[i],adddata=True)
#                 if isobool:
#                     return (i,isos[0])
#         # none found:
#         print("Oops,", G, "does not seem to be in BIC!")
#         return False

#     def _setup_graph_lists(self):
#         """
#         To each element of X.nh_graphs(), we create and save an DegLG object as well as a list of their product representations. We flag these, if they are not unique (i.e. if the product of divisors has several irreducible components).
#         """
#         ## generate and save DegLGes for all graphs
#         ## we use the coordinates in the list as a hash
#         # first element is smooth stratum:
#         self._graphs = [[DegLG.hashable(self._X.graph_list()[0][0],self,(0,0))]]
#         # for divisors we use ordering of BIC, not of _X.graph_list() !!!
#         self._graphs += [[DegLG.hashable(g,self,(1,i))
#                                 for i,g in enumerate(self._BIC)]]
#         for l in range(2,len(self._X.nh_graphs())):
#             self._graphs += [[DegLG.hashable(g,self,(l,i))
#                                 for i,g in enumerate(self._X.nh_graphs()[l])]]
#         ## generate nested list of prod_lists
#         # note that here the prod_lists are sorted, as we only want them for lookup purposes.
#         self._graph_prods = [[[sorted(g._prod_list),True] for g in gl] for gl in self._graphs]
#         ## mark those as False that appear multiple times
#         for pl in self._graph_prods:
#             n = len(pl)
#             for i in range(n):
#                 if pl[i][1] == False:
#                     continue
#                 for j in range(i+1,n):
#                     if pl[j][1] == True and pl[j][0] == pl[i][0]:
#                         pl[i][1] = False
#                         pl[j][1] = False

#     def _init_psis(self):
#         """
#         Create psi classes for all levels of all graphs in _graphs.

#         Return the total number of classes created.
#         """
#         tot = 0
#         for gl in self._graphs:
#             for g in gl:
#                 tot += g.init_psi_list()
#         return tot

#     def find_graph_as_prod(self,prod):
#         """
#         Given a list/set of indices of BIC, return a (possibly empty) list of the indices where to find the product of these in _graphs
#         """
#         prod = sorted(list(prod))
#         codim = len(prod)
#         # search for graphs with _prod_set==union
#         iter = ([i,[pr,unique]] for i,[pr,unique] in enumerate(self._graph_prods[codim]) if pr == prod)
#         try:
#             [i,[pr,unique]] = next(iter)
#         except StopIteration:
#             # none found
#             return []
#         if unique:
#             return [(codim,i)]
#         else:
#             # pick up rest:
#             components = [[i,[pr,unique]]] + list(iter)
#             return [(codim,i) for i,[pr,unique] in components]

# #################################################################
# #################################################################
# #################################################################
# #################################################################

# class DegLG (SageObject):
#     """
#     DEPRECATED!!! ESSENTIALLY REPLACED BY EmbeddedLevelGraph!!!

#     This is essentially just a wrapper for a LevelGraph but knows about the
#     degeneration graph of the Stratum (in R)

#     INPUT:

#       * G : LevelGraph
#       * DG : DegenerationGraph ring of some stratum (preferably the _paren_stratum of G)

#     Alternatively, we can call DegLG.hashable to add a hash (default are the coordinates inside the degeneration graph).
#     """
#     def __init__(self, G, DG):
#         self._G = G
#         self._DG = DG
#         self._l = G.numberoflevels()
#         self._levels = [] # initialised later
#         self._prod_list = []
#         self._prod_isoms = []
#         self._compute_prod()
#         self._prod_set = set(self._prod_list)
#         self._undegenerations = [] # initialised later
#         self._leg_maps = [] # initialised later
#         self._hash = (0,0)
#     @classmethod
#     def hashable(cls,G,DG,hash):
#         g = cls(G,DG)
#         g._hash = hash
#         return g

#     def __hash__(self):
#         return hash(self._hash)

#     def __repr__(self):
#         return "DegLG(G=%r,DG=%r)" % (self._G,self._DG)
#     def __str__(self):
#         return ''.join([str(self._G), " as class in the Tautological Ring ", str(self._DG)])

#     ## comparisons are based on _prod_set, i.e. writing G as a product of divisors
#     ## Note that these are "inverted", as Gamma_1 < Gamma_2 if Gamma_2 is over Gamma_1, i.e. is the product of a subset of divisors
#     def __le__(self,other):
#         # overload <=
#         if isinstance(other,DegLG):
#             return self._prod_set >= other._prod_set
#         else:
#             return NotImplemented
#     def __lt__(self,other):
#         # overload <
#         if isinstance(other,DegLG):
#             return self._prod_set > other._prod_set
#         else:
#             return NotImplemented
#     def __ge__(self,other):
#         # overload >=
#         if isinstance(other,DegLG):
#             return self._prod_set <= other._prod_set
#         else:
#             return NotImplemented
#     def __gt__(self,other):
#         # overload >
#         if isinstance(other,DegLG):
#             return self._prod_set < other._prod_set
#         else:
#             return NotImplemented
#     def __eq__(self,other):
#         # overload ==
#         if isinstance(other,DegLG):
#             return self._prod_set == other._prod_set
#         else:
#             return NotImplemented

#     ## Multiplication
#     def __mul__(self,other):
#         if isinstance(other,DegLG) and self._DG == other._DG:
#             # this should be a coercion to DecLGTautClass
#             # the actual work of finding the product is in self.find_common_degenerations()
#             pass

#         else:
#             prod = deepcopy(self)
#             prod._coefficient *= other
#             return prod
#     def __rmul__(self,other):
#         return self.__mul__(other)

#     def _compute_prod(self):
#         """
#         Find the indices of delta(i) in BIC and the appropriate isomorphisms.
#         """
#         for i in range(1,self._l):
#             D = self._G.delta(i,quiet=True)
#             try:
#                 (index,isom) = self._DG._find_in_BICs(D)
#             except TypeError:
#                 raise RuntimeError("delta(%i) of"%i, self._G, "is not in BIC!")
#             self._prod_list += [index]
#             self._prod_isoms += [isom]

#     def _find_undegenerations(self):
#         """
#         Initialise the list _undegenerations consisting of the l-1 codimension l-1 graphs obtained by squish_vertical and _und_isoms consisting of the isomorphisms

#         More precisely:
#         _undegenerations = [x_0,...,x_l-1]
#         where x_i is the tuple (c,j) such that the graph of R._graphs[c][j] is isomorphic to self._G.squish_vertical(internal_level_number(i))
#         _leg_maps = [f_0,...,f_l-1]
#         where f_i is the leg map of the (first) isomorphism squish_vertical(i) -> R._graphs[x_i] with all squished legs of self._G assigned None
#         """
#         self._undegenerations = []
#         self._leg_maps = []
#         for l in range(self._l-1):
#             # squish
#             (G,_success,legs_lost) = self._G.squish_vertical(self._G.internal_level_number(l),quiet=True,adddata=True)
#             # record squished edges
#             leg_map = dict(zip(legs_lost,len(legs_lost)*[None]))
#             # find candidates:
#             # the prod_list of squish_horizontal(l) is the prod_list of self with the l-th item removed (this is the only divisor that's obtained by NOT squishing the l-th level)
#             prod_list = deepcopy(self._prod_list)
#             prod_list.pop(l)
#             candidates = self._DG.find_graph_as_prod(prod_list)
#             found = False
#             for cand in candidates:
#                 candidate = self._DG._graphs[cand[0]][cand[1]]._G
#                 if candidate == G:
#                     # leg_map is the identity
#                     leg_map.update([(n,n) for n in G.leglist])
#                     found = True
#                     break
#                 # calculate isomorphisms
#                 (iso,isos) = G.is_isomorphic(candidate,adddata=True)
#                 if iso:
#                     # isomorphisms consist of a dictionary of vertices, legs and levels
#                     # pick first
#                     (_dV,dL,_dLev) = isos[0]
#                     leg_map.update(dL)
#                     found = True
#                     break
#             if not found:
#                 raise RuntimeError("Oops, squishing level", l, "of", self, "does not seem to yield a known level graph, but", G)
#             self._undegenerations += [cand]
#             self._leg_maps += [leg_map]

#     def as_product(self):
#         """
#         Write G as a product of divisors.

#         Returns a list of indices of self._BIC.
#         Note that these are not sorted, but correspond to the delta(i) that was applied (so essentially [delta(i) for i in levels])
#         """
#         return self._prod_list

#     def _init_level_list(self):
#         """
#         Initialise the level list with the LevelStrata for all levels.
#         """
#         self._levels = [self._G.stratum_from_level(l) for l in range(self._l)]

#     def init_psi_list(self):
#         """
#         Create psi classes for all LevelStrata in _levels.

#         Return number of classes created.
#         """
#         self._init_level_list()
#         tot = 0
#         # for ls in self._levels:
#         #     tot += ls.init_psi_classes(self)
#         return tot

#     def find_common_degenerations(self,other):
#         """
#         Find the common degenerations of self and other.

#         INPUT :

#             other : DegLG

#         Returns a list of DegLGs and graph morphisms?
#         """
#         # Multiplication of two graphs works by combining their prod_sets and adding normal bundles for divisors that appear in both graphs
#         # Note that we have to be more careful in case the product of divisors consists of several graphs (i.e. the prod_list is not unique)
#         union = self._prod_set.union(other._prod_set)
#         isec = self._prod_set.intersection(other._prod_set)
#         # sort these
#         union = sorted(list(union))
#         isec = sorted(list(isec))
#         # the underlying graph is (almost) determined by union:
#         graph_coords = self._DG.find_graph_as_prod(union)
#         if graph_coords == []:
#             raise RuntimeError("No graph corresponding to divisor product %s found!" % union)
#         intersection_graphs = [self._DG._graphs[c[0]][c[1]]
#                                     for c in graph_coords]
#         # TODO : Graph morphisms...
#         return intersection_graphs

#     def get_undegeneration_maps(self,other):
#         """
#         Returns a list of undegeneration maps (leg_maps) from other to self (where self is a degeneration of other)

#         THE LEGMAP SHOULD GO FROM other TO self!!!

#         TODO : Implement

#         Q : What should happen if self is not a degeneration of other?
#         """
#         return []


# #################################################################
# #################################################################
# #################################################################
# #################################################################

# class LGPsiClass (SageObject):
#     """
#     A Psi class on a LevelStratum of a LevelGraph G for the marked point n.

#     INPUT :

#       * X : LevelStratum Psi lives on
#       * G : DegLG associated to some LevelGraph
#       * n : Marked point of the LevelStratum
#     """
#     def __init__(self,X,G,n):
#         self._X = X
#         self._LG = G
#         self._G = G._G # LevelGraph
#         self._n = n # note that this will usually be a tuple (!)
#         self._DG = G._DG # DegenerationGraph
#         self._l = self._G.levelofleg(n)

#     def __repr__(self):
#         return "LGPsiClass(X=%r,G=%r,n=%r)" % (self._X,self._G, self._n)
#     def __str__(self):
#         return "Psi class of point %s on %s of Graph %s" % (self._n,self._X,self._G)

#     def get_prod(self):
#         """
#         Return associated level graph as a product of BICs.
#         """
#         return self._LG.as_product()

# #################################################################
# #################################################################
# #################################################################
# #################################################################

# @cached_function
# def gen_DG_from_file(filename):
#     X=admcycles.diffstrata.stratum.Stratum.from_file(filename)
#     return DegenerationGraph(X)

# #################################################################
# #################################################################
# #################################################################
# #################################################################

# # class TautRing (FormalSums):
# #     """
# #     The Tautological Ring for the stratum with degeneration graph DG.

# #     Elements are formal sums of DecLGTautClasses.
# #     """
# #     def __init__(self,filename):
# #         FormalSums.__init__(self,QQ)
# #         self._DG = gen_DG_from_file(filename)

# #     def __repr__(self):
# #         return "TautRing(DG=%r)" % self._DG

# #     def dec_class(self,cG,Psis=[],coefficient=1):
# #         return DecLGTautClass(self,cG,Psis,coefficient)

# # #################################################################
# # #################################################################
# # #################################################################
# # #################################################################

# # class DecLGTautClass (FormalSum):
# #     """
# #     A (formal) product of Psi classes on an DegLG.

# #     INPUT :

# #       * cG : the DegLG that we live on
# #       * Psis : List of LGPsiClass objects in R
# #       * coefficient (default = 1)
# #     """
# #     def __init__(self,parent,cG,Psis=[],coefficient=1):
# #         # parent is TautRing of DegenerationGraph of cG
# #         # "summand" is hash of cG
# #         FormalSum.__init__(self,[(coefficient,cG._hash)],parent=parent)
# #         self._hash = cG._hash
# #         self._cG = cG
# #         self._Psis = Psis
# #         self._coefficient = coefficient

# #     def __repr__(self):
# #         return "DecLGTautClass(cG=%r,Psis=%r,coefficient=%r)" % (self._cG,self._Psis,self._coefficient)
# #     def __str__(self):
# #         str = "Product of Psi classes on %s: %s" % (self._cG,self._coefficient)
# #         for psi in self._Psis:
# #             str += "*" + str(psi)
# #         return str

# #     def _add_(self,other):
# #         return DecLGTautClass(self.parent(), self + other)

# #     def pull_back(self,other):
# #         """
# #         Pull back the decoration to the DegLG other (which should be a degeneration of self!)
# #         """
# #         leg_maps = other.get_undegeneration_maps(self)
# #         psi_pullbacks = []
# #         for leg_map in leg_maps:
# #             psi_pullback = {leg_map[i]:self._Psis[i]
# #                                         for i in self._Psis.keys()}
# #             psi_pullbacks.append(psi_pullback)
# #         # Todo: return sum?
# #         return sum([self.parent().dec_class(other,psi) for psi in psi_pullbacks])
