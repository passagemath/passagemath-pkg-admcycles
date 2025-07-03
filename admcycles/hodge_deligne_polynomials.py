from admcycles import *
from admcycles.logtaut.picgraph import *
from admcycles.class_functions import FGClassFunctions
from random import randint
from sage.all import *

from sage.parallel.decorate import parallel

def stable_multidegrees(gamma, d):
    r"""
    Return list of stable multidegrees on gamma for Phi_can^d.
    """
    g = gamma.g()
    n = gamma.n()
    V = GraphStabilitySpace(g, n)
    di = defaultdict(QQ)
    phi = V(d, di)
    U = quasi_stable_multidegree_list(gamma, phi, td=d)
    # print(U)
    U0 = [u for u in U if not u.gen_multideg[1]]
    return [u.gen_multideg[0] for u in U0]

def random_vector(ell, s, max_modulus=3, denom_bound=1000, max_attempts=10000):
    """
    Return a random QQ-vector of length ell with total s and
    |entry| ≤ max_modulus.

    Parameters
    ----------
    ell : int
        Desired length (ell ≥ 2).
    max_modulus : int, optional (default 3)
        The inclusive bound on |v_i|.
    denom_bound : int, optional (default 6)
        Random denominators are chosen in [1, denom_bound].
    max_attempts : int, optional (default 10_000)
        Number of tries before giving up.

    Examples
    --------
    sage: from admcycles.hodge_deligne_polynomials import random_vector
    sage: random_vector(5, 0) # random
    ( 7/6, -2, -5/3,  1/2,  23/6)

    sage: random_vector(8, 2, max_modulus=1)  # random
    (1,  1, -1/2,  3/2, -1,  1/2, 1,  0)
    """
    for _ in range(max_attempts):
        # Pick ell-1 random rationals in range
        entries = []
        for _ in range(ell - 1):
            num = randint(-max_modulus * denom_bound, max_modulus * denom_bound)
            den = randint(1, denom_bound)
            entries.append(QQ(num)/den)

        # Force the sum to zero
        last = s-sum(entries)
        if abs(last) <= max_modulus:
            return vector(QQ, entries + [last])

    raise RuntimeError(
        f"Failed after {max_attempts} attempts. "
        "Try increasing max_modulus or denom_bound."
    )



def quasi_stable_multidegrees(gamma, d, phi=None):
    r"""
    Return list of quasi-stable multidegrees on gamma for a stability
    condition phi in degree d. If phi is not specified, generate a random
    stability condition.
    """
    g, n = gamma.g(), gamma.n()
    if phi is None:
        V = GraphStabilitySpace(g, n)
        B = V.basis(d)
        if not B:
            phi = V.zero(d)
        else:
            cv = random_vector(len(B), 1)
            phi = sum([cvi * bi for cvi, bi in zip(cv, B)], V.zero())
    g = gamma.g()
    n = gamma.n()
    U = quasi_stable_multidegree_list(gamma, phi, td=d)
    # print(U)
    return U

from sage.interfaces.gap import gap

def permute_list(g, x):
    """
    Action of permutation g on a list x of length m:
    new_x[i] = x[g^-1(i)].
    """
    m = len(x)
    new_x = [None]*m
    g_inv = ~g  # inverse of g
    for i in range(m):
        new_x[i] = x[g_inv(i)]
    return tuple(new_x)  # return as an immutable tuple

def orbits_custom(G, X, action):
    """
    Compute the orbits of the set/list X under the group G, 
    using the given action(g, x) -> 'g*x'.
    
    X is an iterable of objects (in this case, lists or tuples).
    We return a list of orbits, each orbit being a list of representatives.
    """
    # Convert X to a set of tuples (immutable) if not already
    X_set = set(tuple(x) for x in X)
    visited = set()
    orbits = []
    
    def apply(g, x):
        return action(g, x)
    
    for x0 in X_set:
        if x0 in visited:
            continue
        # Build the orbit of x0 by BFS/DFS:
        stack = [x0]
        orbit = []
        visited.add(x0)
        while stack:
            x = stack.pop()
            orbit.append(x)
            # Apply every g in G to x
            for g in G:
                y = apply(g, x)
                if y not in visited and y in X_set:
                    visited.add(y)
                    stack.append(y)
        orbits.append(orbit)
    return orbits

def stabilizer_custom(G, x, action):
    """
    Return the subgroup of G consisting of elements that stabilize x 
    under the given action. i.e. all g in G for which action(g, x) == x.
    """
    fixers = []
    for g in G:
        if action(g, x) == x:
            fixers.append(g)
    return G.subgroup(fixers)

def is_conjugate_in_G(G, H1, H2):
    """
    Return True if subgroups H1, H2 of G are conjugate in G, otherwise False.
    Uses GAP’s RepresentativeAction.
    """
    r = gap.RepresentativeAction(gap(G), gap(H1), gap(H2))
    return str(r) != "fail"

def equiclass(G, L):
    """
    G: a permutation group on {0,1,...,m-1}.
    L: a list (or set) of lists of length m. (G acts by permuting indices)
    
    Return a dictionary:
      { subgroup_rep : count }
    where 'subgroup_rep' ranges over representatives of subgroups 
    of G up to conjugacy (from G.conjugacy_classes_subgroups()),
    and 'count' is the number of distinct G-orbits in L whose stabilizer 
    is in that conjugacy class.
    """
    # Step 1: gather all subgroup representatives up to conjugacy
    subgroup_reps = G.conjugacy_classes_subgroups()
    
    # Initialize the dictionary
    eq_dict = { Hrep: 0 for Hrep in subgroup_reps }
    
    # Step 2: compute orbits of L under the custom action
    orb_list = orbits_custom(G, L, permute_list)
    
    # Step 3: for each orbit, pick a representative, find its stabilizer,
    #         then see which subgroup-rep it is conjugate to.
    for orbit in orb_list:
        rep = orbit[0]  # pick first as representative
        stab = stabilizer_custom(G, rep, permute_list)
        
        # Compare stab with each subgroup representative
        for Hrep in subgroup_reps:
            if is_conjugate_in_G(G, stab, Hrep):
                eq_dict[Hrep] += 1
                break
    
    return eq_dict

def possible_total_degrees(g, maximum=None):
    if maximum is None:
        maximum = g-1
    return [d for d in range(maximum) if gcd(d-g+1,2*g-2)==1]

def check_conjecture(g, D=None, maximum=None, quiet=True):
    if D is None:
        D = possible_total_degrees(g, maximum)
    for e in range(3*g-2):
        print(f'Starting check for g={g}, number of edges e={e}, degrees={D}')
        for gamma in list_strata(g,0,e):
            G = gamma.vertex_automorphism_group()
            L = [equiclass(G, stable_multidegrees(gamma, d)) for d in D]
            bo = all(l==L[0] for l in L[1:])
            assert bo, gamma
            if not quiet:
                print(gamma)
                print(bo, L[0])

# parallel implementation

@parallel(7)
def gamma_check(gamma, D):
    #gamma, D = arg
    G = gamma.vertex_automorphism_group()
    if len(G) == 1:
        return True
    L = [equiclass(G, stable_multidegrees(gamma, d)) for d in D]
    bo = all(l==L[0] for l in L[1:])
    return bo

def parallel_check_conjecture(g, D=None, maximum=None, quiet=True):
    if D is None:
        D = possible_total_degrees(g, maximum)
    for e in range(3*g-2):
        print(f'Starting check for g={g}, number of edges e={e}, degrees={D}')
        U = list(gamma_check([(gamma, D) for gamma in list_strata(g,0,e)]))
        worked = all(bo for _, bo in U)
        print(worked)
        if not worked:
            return U

def invariant_check(g):
    for e in range(1,3*g-2):
        for gamma in list_strata(g,0,e):
            A = gamma.vertex_automorphism_group()
            for d in possible_total_degrees(g):
                E = equiclass(A, stable_multidegrees(gamma, d))
                # print(stable_multidegrees(gamma, d))
                # show(gamma)
                # print(E)
                for k, v in E.items():
                    if len(k) == len(A):
                        print(v)
                        if v == 0:
                            print(gamma, d, E)
                        break

def picphi_action(g, gamma, picphi):
    """
    Action of a leg automorphism g on a PicPhiGraph object.
    
    Given:
    - g: a leg automorphism (permutation of legs)
    - gamma: the stable graph 
    - picphi: a PicPhiGraph object
    
    Returns:
    - A tuple representing the transformed PicPhiGraph data: (vertex_multideg, divided_edges)
    
    EXAMPLES::
    
        sage: from admcycles.hodge_deligne_polynomials import picphi_action, quasi_stable_multidegrees
        sage: from admcycles import StableGraph
        
        # Simple case: two genus 1 vertices connected by one edge
        sage: gamma = StableGraph([1,1],[[1],[2]],[(1,2)])
        sage: qsm = quasi_stable_multidegrees(gamma, 0)
        sage: picphi = qsm[0]
        sage: picphi.vertex_multideg(), picphi.divided_edges()
        ([0, 0], [])
        
        # Get the leg automorphism group and test the action
        sage: GL = gamma.leg_automorphism_group()
        sage: g = [g for g in GL if g != GL.identity()][0]  # The swap (1,2)
        sage: g
        (1,2)
        sage: result = picphi_action(g, gamma, picphi)
        sage: result
        ((0, 0), ())
        
        # Since both vertices have the same multidegree, swapping gives the same result
        sage: result == ((0, 0), ())
        True
        
        # Test case with divided edges: self-loop
        sage: gamma2 = StableGraph([1],[[1,2]],[(1,2)])
        sage: qsm2 = quasi_stable_multidegrees(gamma2, 0)
        sage: len(qsm2)
        2
        sage: picphi_no_div = qsm2[0]  # No divided edges
        sage: picphi_div = qsm2[1]     # With divided edge
        sage: picphi_no_div.vertex_multideg(), picphi_no_div.divided_edges()
        ([0], [])
        sage: picphi_div.vertex_multideg(), picphi_div.divided_edges()
        ([1], [(1, 2)])
        
        # Test action on the case with divided edges
        sage: GL2 = gamma2.leg_automorphism_group()
        sage: g2 = [g for g in GL2 if g != GL2.identity()][0]  # The swap (1,2)
        sage: g2
        (1,2)
        sage: result_no_div = picphi_action(g2, gamma2, picphi_no_div)
        sage: result_div = picphi_action(g2, gamma2, picphi_div)
        sage: result_no_div
        ((0,), ())
        sage: result_div
        ((1,), ((1, 2),))
        
        # The divided edge (1,2) maps to itself under the swap since it's canonical
        sage: result_div[1] == ((1, 2),)
        True
        
        # Test with different vertex multidegrees
        sage: from admcycles.logtaut.picgraph import PicPhiGraph
        sage: gamma3 = StableGraph([1,1],[[1],[2]],[(1,2)])
        sage: # Create a PicPhiGraph with different vertex multidegrees
        sage: picphi3 = PicPhiGraph([1,1], [[1],[2]], [(1,2)], [[2, 3], []])
        sage: picphi3.vertex_multideg(), picphi3.divided_edges()
        ([2, 3], [])
        sage: GL3 = gamma3.leg_automorphism_group()
        sage: g3 = [g for g in GL3 if g != GL3.identity()][0]
        sage: result3 = picphi_action(g3, gamma3, picphi3)
        sage: result3
        ((3, 2), ())
        
        # The vertex multidegrees are swapped: [2,3] -> [3,2]
        sage: result3[0] == (3, 2)
        True
    """
    # Get the vertex multidegrees and divided edges
    vertex_multideg = picphi.vertex_multideg()
    divided_edges = picphi.divided_edges()
    
    # Get the induced vertex permutation
    vertex_perm = gamma.leg_automorphism_induce(g)
    
    # Transform vertex multidegrees by permuting according to vertex permutation
    new_vertex_multideg = permute_list(vertex_perm, vertex_multideg)
    
    # Transform divided edges by applying leg permutation
    new_divided_edges = []
    for edge in divided_edges:
        a, b = edge
        new_edge = (g(a), g(b))
        # Ensure canonical ordering (smaller leg first)
        if new_edge[0] > new_edge[1]:
            new_edge = (new_edge[1], new_edge[0])
        new_divided_edges.append(new_edge)
    
    # Sort divided edges for canonical representation
    new_divided_edges.sort()
    
    return (new_vertex_multideg, tuple(new_divided_edges))

def qs_multidegree_orbits(gamma, d, phi=None):
    """
    Calculate orbit representatives of quasi-stable multidegrees under the automorphism group.
    
    INPUT:
    - gamma: a StableGraph
    - d: degree for the quasi-stable multidegrees
    
    OUTPUT:
    - A list of pairs (rep, stab) where:
      * rep: representative PicPhiGraph from each orbit
      * stab: stabilizer subgroup in the leg automorphism group
    
    EXAMPLES::
    
        sage: from admcycles.hodge_deligne_polynomials import qs_multidegree_orbits
        sage: from admcycles import StableGraph
        
        # Simple case: two genus 1 vertices connected by one edge
        sage: gamma = StableGraph([1,1],[[1],[2]],[(1,2)])
        sage: orbits = qs_multidegree_orbits(gamma, 0)
        sage: len(orbits)
        1
        sage: rep, stab = orbits[0]
        sage: rep.vertex_multideg(), rep.divided_edges()
        ([0, 0], [])
        sage: len(stab)  # Full automorphism group stabilizes this
        2
        
        # Self-loop case: one genus 1 vertex with self-loop
        sage: gamma2 = StableGraph([1],[[1,2]],[(1,2)])  
        sage: orbits2 = qs_multidegree_orbits(gamma2, 0)
        sage: len(orbits2)
        2
        sage: # Check the representatives
        sage: reps = [(rep.vertex_multideg(), rep.divided_edges()) for rep, stab in orbits2]
        sage: sorted(reps)
        [([0], []), ([1], [(1, 2)])]
        sage: # Check stabilizer sizes
        sage: stab_sizes = [len(stab) for rep, stab in orbits2]
        sage: sorted(stab_sizes)
        [2, 2]
        
        # More interesting case: two genus 1 vertices connected by 3 edges
        sage: gamma3 = StableGraph([1,1],[[1,2,3],[4,5,6]],[(1,4),(2,5),(3,6)])
        sage: from admcycles.hodge_deligne_polynomials import quasi_stable_multidegrees
        sage: qsm3 = quasi_stable_multidegrees(gamma3, 0)
        sage: len(qsm3)  # Total number of quasi-stable multidegrees
        12
        sage: orbits3 = qs_multidegree_orbits(gamma3, 0)
        sage: len(orbits3)  # Should have fewer orbits than total multidegrees due to symmetry
        4
        sage: # Check that orbit sizes sum to total
        sage: GL3 = gamma3.leg_automorphism_group()
        sage: len(GL3)
        12
        sage: total_elements = sum(len(GL3) // len(stab) for rep, stab in orbits3)
        sage: total_elements == len(qsm3)
        True
        sage: # Check some specific orbit structures
        sage: stab_sizes = sorted([len(stab) for rep, stab in orbits3])
        sage: stab_sizes
        [2, 4, 6, 12]
        
        # Test with genus 0 case that has more symmetry
        sage: gamma4 = StableGraph([0],[[1,2,3,4]],[(1,2),(3,4)])
        sage: orbits4 = qs_multidegree_orbits(gamma4, 0)
        sage: len(orbits4)  # Multiple orbits due to different quasi-stable multidegrees
        3
        sage: # Check that we have the expected orbit structure
        sage: GL4 = gamma4.leg_automorphism_group()
        sage: len(GL4)  # This graph has 8 automorphisms
        8
        sage: # Verify orbit sizes sum correctly
        sage: total_elements = sum(len(GL4) // len(stab) for rep, stab in orbits4)
        sage: qsm4 = quasi_stable_multidegrees(gamma4, 0)
        sage: total_elements == len(qsm4)
        True
        
        # Test edge case: verify function handles empty input correctly
        sage: # (Note: quasi_stable_multidegrees typically always returns some results)
        sage: # So we test by manually passing an empty list
        sage: from admcycles.hodge_deligne_polynomials import qs_multidegree_orbits
        sage: gamma_test = StableGraph([1],[[1,2]],[(1,2)])
        sage: # The function should handle empty input gracefully (though rare in practice)
        sage: # This is tested internally in the function
        
        # Test with different degree
        sage: gamma5 = StableGraph([1],[[1,2]],[(1,2)])
        sage: orbits5_d0 = qs_multidegree_orbits(gamma5, 0)
        sage: orbits5_d1 = qs_multidegree_orbits(gamma5, 1)
        sage: len(orbits5_d0), len(orbits5_d1)
        (2, 2)
        sage: # Check that different degrees give different results
        sage: reps_d0 = [(rep.vertex_multideg(), rep.divided_edges()) for rep, stab in orbits5_d0]
        sage: reps_d1 = [(rep.vertex_multideg(), rep.divided_edges()) for rep, stab in orbits5_d1]
        sage: reps_d0 != reps_d1
        True
        
        # Verify the orbit-stabilizer theorem: |orbit| * |stabilizer| = |group|
        sage: from admcycles.hodge_deligne_polynomials import picphi_action
        sage: for rep, stab in orbits3:
        ....:     GL = gamma3.leg_automorphism_group()
        ....:     # Count orbit size by applying all group elements
        ....:     orbit_set = set()
        ....:     for g in GL:
        ....:         result = picphi_action(g, gamma3, rep)
        ....:         orbit_set.add(result)
        ....:     orbit_size = len(orbit_set)
        ....:     assert orbit_size * len(stab) == len(GL)
    """
    # Get all quasi-stable multidegrees
    qs_multidegs = quasi_stable_multidegrees(gamma, d, phi)
    
    if not qs_multidegs:
        return []
    
    # Get the leg automorphism group
    GL = gamma.leg_automorphism_group()
    
    # Convert PicPhiGraph objects to tuples for orbit calculation
    picphi_tuples = []
    for picphi in qs_multidegs:
        vertex_multideg = picphi.vertex_multideg()
        divided_edges = picphi.divided_edges()
        # Sort divided edges for canonical representation
        divided_edges_sorted = tuple(sorted(divided_edges))
        picphi_tuples.append((tuple(vertex_multideg), divided_edges_sorted))
    
    # Define the action function for this specific gamma
    def action_func(g, picphi_tuple):
        # Create a temporary PicPhiGraph to use the action function
        vertex_multideg, divided_edges = picphi_tuple
        
        # We need to reconstruct the full gen_multideg structure
        gen_multideg = [list(vertex_multideg), list(divided_edges)]
        temp_picphi = PicPhiGraph(gamma.genera(), gamma.legs(), gamma.edges(), gen_multideg)
        
        return picphi_action(g, gamma, temp_picphi)
    
    # Calculate orbits using the existing orbit machinery
    orbits = orbits_custom(GL, picphi_tuples, action_func)
    
    # For each orbit, compute representative and stabilizer
    orbit_data = []
    for orbit in orbits:
        rep_tuple = orbit[0]  # Choose first element as representative
        
        # Find the original PicPhiGraph corresponding to this representative
        rep_picphi = None
        for i, picphi_tuple in enumerate(picphi_tuples):
            if picphi_tuple == rep_tuple:
                rep_picphi = qs_multidegs[i]
                break
        
        # Calculate stabilizer of the representative
        stab = stabilizer_custom(GL, rep_tuple, action_func)
        
        orbit_data.append((rep_picphi, stab))
    
    return orbit_data

def cycle_basis_action_matrix(gamma, phi):
    """
    Compute the matrix describing how a leg automorphism acts on the cycle basis.
    
    INPUT:
    
    - ``gamma`` -- a StableGraph
    - ``phi`` -- a leg automorphism (permutation of legs)
    
    OUTPUT:
    
    A matrix over QQ describing how phi acts on the cycle basis vectors.
    If the cycle basis has vectors v1, v2, ..., vk, and phi(vi) = sum(M[j,i] * vj),
    then M[j,i] is the (j,i)-entry of the returned matrix.
    
    EXAMPLES::
    
        sage: from admcycles.hodge_deligne_polynomials import cycle_basis_action_matrix
        sage: from admcycles import StableGraph
        
        # Simple case: loop graph (one vertex with self-loop)
        sage: gamma = StableGraph([1], [[1,2]], [(1,2)])
        sage: gamma.cycle_basis()
        [(1)]
        sage: # The swap (1,2) should preserve the loop but possibly with orientation
        sage: phi = Permutation((1,2))
        sage: M = cycle_basis_action_matrix(gamma, phi)
        sage: M
        [-1]
        sage: # The loop gets traversed in reverse orientation
        
        # Case with two parallel edges
        sage: gamma2 = StableGraph([0,0], [[1,2], [3,4]], [(1,3),(2,4)])
        sage: gamma2.cycle_basis()
        [(-1, 1)]
        sage: # Use a valid automorphism from the automorphism group
        sage: leg_aut_group2 = gamma2.leg_automorphism_group()
        sage: phi2 = list(leg_aut_group2)[1]  # Get first non-identity automorphism
        sage: M2 = cycle_basis_action_matrix(gamma2, phi2)
        sage: M2
        [-1]
        
        # More complex case: triangle (3 vertices, 3 edges)
        sage: gamma3 = StableGraph([0,0,0], [[1,2],[3,4],[5,6]], [(2,3),(4,5),(6,1)])
        sage: len(gamma3.cycle_basis())
        1
        sage: gamma3.cycle_basis()
        [(1, 1, 1)]
        sage: # Rotate vertices: 1->2->3->1
        sage: phi3 = Permutation('(2,4,6)(3,5,1)')
        sage: M3 = cycle_basis_action_matrix(gamma3, phi3)
        sage: M3
        [1]
        sage: # Reflect: 2<->3 (reverses orientation)
        sage: phi3_reflect = Permutation('(2,3)(1,4)(5,6)')
        sage: M3_reflect = cycle_basis_action_matrix(gamma3, phi3_reflect)
        sage: M3_reflect
        [-1]
        
        # Case with multiple independent cycles
        sage: gamma4 = StableGraph([0,0,0], [[1,2,3], [4,5,6], [7,8]], [(1,4),(5,2),(3,7),(6,8)])
        sage: gamma4.cycle_basis()
        [(1, 1, 0, 0), (1, 0, -1, 1)]
        sage: # Identity should give identity matrix
        sage: phi_id = Permutation(())
        sage: M_id = cycle_basis_action_matrix(gamma4, phi_id)
        sage: M_id
        [1 0]
        [0 1]
        
        # Test with a valid non-trivial automorphism
        sage: leg_aut_group = gamma4.leg_automorphism_group()
        sage: len(leg_aut_group)
        4
        sage: phi_valid = list(leg_aut_group)[1]  # Get second automorphism
        sage: M_valid = cycle_basis_action_matrix(gamma4, phi_valid)
        sage: M_valid
        [-1  0]
        [ 0 -1]
    """
    # Get the cycle basis
    cycle_basis = gamma.cycle_basis()
    n_cycles = len(cycle_basis)
    
    if n_cycles == 0:
        # No cycles, return empty matrix
        return Matrix(QQ, 0, 0)
    
    # Get the edges list for indexing
    edges = gamma.edges()
    n_edges = len(edges)
    
    # Create mapping from edge to index (only store canonical form)
    edge_to_index = {}
    for i, edge in enumerate(edges):
        edge_to_index[edge] = i
    
    # Apply phi to each cycle basis vector
    transformed_cycles = []
    
    for cycle_vector in cycle_basis:
        # Apply phi to this cycle
        transformed_vector = [0] * n_edges
        
        for edge_idx, coeff in enumerate(cycle_vector):
            if coeff == 0:
                continue
                
            # Get the original edge
            orig_edge = edges[edge_idx]
            a, b = orig_edge
            
            # Apply phi to the edge (phi acts as identity on elements not in its support)
            try:
                phi_a = phi(a)
            except (TypeError, IndexError):
                phi_a = a
            try:
                phi_b = phi(b)
            except (TypeError, IndexError):
                phi_b = b
            new_edge = (phi_a, phi_b)
            
            # Find where this transformed edge maps in our edge list
            # Need to handle orientation carefully
            if new_edge in edge_to_index:
                new_idx = edge_to_index[new_edge]
                orientation = 1
            elif (phi_b, phi_a) in edge_to_index:
                new_idx = edge_to_index[(phi_b, phi_a)]
                orientation = -1
            else:
                # This shouldn't happen if phi is a valid automorphism
                raise ValueError(f"Transformed edge {new_edge} not found in edge list")
            
            # Add the contribution with correct orientation
            transformed_vector[new_idx] += coeff * orientation
        
        transformed_cycles.append(transformed_vector)
    
    # Express each transformed cycle in terms of the original basis
    # Solve the linear system: cycle_basis * coeffs = transformed_cycle
    
    # Convert cycle_basis to matrix over QQ
    if n_cycles > 0:
        basis_matrix = Matrix(QQ, cycle_basis).transpose()  # columns are basis vectors
        
        # Solve for each transformed cycle
        action_matrix_columns = []
        for transformed_cycle in transformed_cycles:
            transformed_vec = vector(QQ, transformed_cycle)
            
            # Solve basis_matrix * coeffs = transformed_vec
            try:
                coeffs = basis_matrix.solve_right(transformed_vec)
                action_matrix_columns.append(list(coeffs))
            except ValueError:
                # If not solvable, might indicate the transformed cycle is not in the span
                # This shouldn't happen for valid automorphisms
                raise ValueError("Transformed cycle not in span of original cycle basis")
        
        # Construct the action matrix (columns are the coefficient vectors)
        action_matrix = Matrix(QQ, action_matrix_columns).transpose()
        return action_matrix
    else:
        return Matrix(QQ, 0, 0)


def first_homology_character(picphi, stab):
    """
    Compute the character of the stabilizer action on the first homology of the cut graph.
    
    INPUT:
    
    - ``picphi`` -- a PicPhiGraph object (representative from qs_multidegree_orbits)
    - ``stab`` -- stabilizer subgroup (permutation group on legs)
    
    OUTPUT:
    
    A class function in FGClassFunctions(stab) representing the character of the 
    action on H_1 of the graph obtained by cutting the subdivided edges.
    
    EXAMPLES::
    
        sage: from admcycles.hodge_deligne_polynomials import first_homology_character, qs_multidegree_orbits
        sage: from admcycles import StableGraph
        sage: from admcycles.class_functions import FGClassFunctions
        
        # Simple case: self-loop with no subdivided edges
        sage: gamma = StableGraph([1], [[1,2]], [(1,2)])
        sage: orbits = qs_multidegree_orbits(gamma, 0)
        sage: picphi, stab = orbits[0]  # Take first orbit
        sage: picphi.divided_edges()
        []
        sage: chi = first_homology_character(picphi, stab)
        sage: chi.values()
        [1, -1]
        sage: # H_1 is 1-dimensional, identity gives 1, non-identity gives -1
        
        # Case with subdivided edges (should have trivial H_1 after cutting)
        sage: gamma2 = StableGraph([1], [[1,2]], [(1,2)])
        sage: orbits2 = qs_multidegree_orbits(gamma2, 0)
        sage: # Find orbit with subdivided edges
        sage: for picphi2, stab2 in orbits2:
        ....:     if picphi2.divided_edges():
        ....:         chi2 = first_homology_character(picphi2, stab2)
        ....:         print(f"Divided edges: {picphi2.divided_edges()}")
        ....:         print(f"Character values: {chi2.values()}")
        ....:         break
        Divided edges: [(1, 2)]
        Character values: [0, 0]
        
        # More complex case: triangle graph (manual construction)
        sage: from admcycles.logtaut.picgraph import PicPhiGraph
        sage: gamma3 = StableGraph([0,0,0], [[1],[2],[3]], [(1,2),(2,3),(3,1)])
        sage: picphi3 = PicPhiGraph([0,0,0], [[1],[2],[3]], [(1,2),(2,3),(3,1)], [[0,0,0], []])
        sage: stab3 = gamma3.leg_automorphism_group()
        sage: chi3 = first_homology_character(picphi3, stab3)
        sage: len(stab3)
        6
        sage: # H_1 is 1-dimensional for triangle  
        sage: chi3.values()[0]  # Identity element should give dimension
        1
        
        # Case with multiple cycles (use orbit with no subdivided edges)
        sage: gamma4 = StableGraph([0,0,0], [[1,2,3], [4,5,6], [7,8]], [(1,4),(5,2),(3,7),(6,8)])
        sage: orbits4 = qs_multidegree_orbits(gamma4, 0)
        sage: # Find orbit with no subdivided edges  
        sage: for picphi4, stab4 in orbits4:
        ....:     if not picphi4.divided_edges():
        ....:         chi4 = first_homology_character(picphi4, stab4)
        ....:         vals = chi4.values()
        ....:         print(f"Character values: {vals}")
        ....:         print(f"Identity gives dimension: {vals[0]}")
        ....:         break
        Character values: [2, 0]
        Identity gives dimension: 2
    """
    from admcycles.class_functions import FGClassFunctions
    
    # Extract the underlying stable graph structure
    gamma = StableGraph(picphi.genera(), picphi.legs(), picphi.edges())
    
    # Get the divided edges (edges to be cut)
    divided_edges = set(picphi.divided_edges())
    
    # Create the cut graph by removing subdivided edges
    all_edges = gamma.edges()
    cut_edges = []
    for edge in all_edges:
        # Check if this edge should be kept (not subdivided)
        if edge not in divided_edges and (edge[1], edge[0]) not in divided_edges:
            cut_edges.append(edge)
    
    # Create the cut graph
    cut_gamma = StableGraph(gamma.genera(), gamma.legs(), cut_edges)
    
    # Get the cycle basis for the cut graph
    cycle_basis = cut_gamma.cycle_basis()
    b1 = len(cycle_basis)  # First Betti number
    
    if b1 == 0:
        # No H_1, character is identically zero
        R = FGClassFunctions(stab)
        return R.zero()
    
    # Compute character values for each conjugacy class representative
    character_values = []
    
    G_conjugacy_classes = stab.conjugacy_classes()
    G_representatives = [cc.representative() for cc in G_conjugacy_classes]
    
    for g_rep in G_representatives:
        # Compute how g_rep acts on the cycle basis
        action_matrix = cycle_basis_action_matrix(cut_gamma, g_rep)
        
        # The character value is the trace of the action matrix
        if action_matrix.nrows() > 0:
            char_value = action_matrix.trace()
        else:
            char_value = 0
            
        character_values.append(char_value)
    
    # Create and return the class function
    R = FGClassFunctions(stab)
    return R(character_values)


def canonical_subgroup(H, S, subgroup_reps=None):
    r"""
    Given:
      - H: a permutation group.
      - S: a subgroup of H.
    
    Returns:
      A unique representative (from H.conjugacy_classes_subgroups()) that is conjugate to S.
      (Assumes that is_conjugate_in_G(H, S, Hrep) is defined.)
    """
    if subgroup_reps is None:
        subgroup_reps = H.conjugacy_classes_subgroups()
    for Hrep in subgroup_reps:
        if is_conjugate_in_G(H, S, Hrep):
            return Hrep
    return None

def action_on_divisor(g, D):
    r"""
    Given:
      - g: an element of the automorphism group H of the graph G,
           acting as a permutation on the vertex set.
      - D: a SandpileDivisor (an element of Pic^d(G)); it is assumed that D can be converted
           to a dictionary via dict(D), has a method .q_reduced(), and that the underlying sandpile
           is available via D.sandpile().
    
    The action is defined as follows:
      1. For each vertex v, set the new coefficient to be D(g⁻¹(v)).
      2. Construct a new SandpileDivisor from these values.
      3. Return the q_reduced representative of the new divisor.
    """
    g_inv = ~g  # inverse of g
    new_dict = {}
    for v in dict(D).keys():
        new_dict[v] = dict(D)[g_inv(v)]
    S = D.sandpile()   # retrieve the underlying sandpile
    new_D = SandpileDivisor(S, new_dict)
    return new_D.q_reduced()

def divisor_orbits(H, divisor_list):
    r"""
    Given:
      - H: a permutation group acting on the vertices.
      - divisor_list: a list of SandpileDivisor objects (assumed already q_reduced).
      
    Returns the H-orbits (as sets of canonical tuples) under the custom action defined by action_on_divisor.
    """
    def canon(D):
        # Convert D to a canonical tuple using dict(D) and sorted vertex labels.
        keys = sorted(dict(D).keys())
        return tuple(dict(D)[k] for k in keys)
    
    unvisited = set(canon(D) for D in divisor_list)
    orbits = []
    while unvisited:
        rep = unvisited.pop()
        orbit = set([rep])
        stack = [rep]
        while stack:
            current = stack.pop()
            # Reconstruct a SandpileDivisor from the canonical tuple.
            # We assume all divisors come from the same sandpile S.
            S = divisor_list[0].sandpile()
            v_sorted = sorted(Graph(S).vertices(sort=True))
            current_dict = dict(zip(v_sorted, current))
            current_div = SandpileDivisor(S, current_dict).q_reduced()
            for g in H:
                new_div = action_on_divisor(g, current_div)
                new_can = canon(new_div)
                if new_can not in orbit:
                    orbit.add(new_can)
                    stack.append(new_can)
                    if new_can in unvisited:
                        unvisited.remove(new_can)
        orbits.append(orbit)
    return orbits

def Pic_representation(G, d, subgroup_reps=None):
    r"""
    Given a Sage graph G and an integer degree d, compute an 
    \(\mathrm{Aut}(G)\)-representation of \(\mathrm{Pic}^d(G)\) as follows:
    
      - Construct the Sandpile object S = Sandpile(G).
      - Obtain a list of q_reduced representatives for \(\mathrm{Pic}^d(G)\) via S.picard_representatives(d).
      - Compute the automorphism group H = G.automorphism_group().
      - Compute the H-orbits of these representatives using the custom action defined by action_on_divisor.
      - For each orbit, choose a representative and compute its stabilizer subgroup (via the custom action).
      - Return a dictionary mapping (a string representing) the stabilizer (up to conjugacy)
        to the number of orbits having that stabilizer type.
    
    (Note: This template assumes that your SandpileDivisor objects support dict(D),
    .q_reduced(), and .sandpile().)
    """
    # Construct the sandpile object for G.
    S = Sandpile(G)
    
    # Obtain the list of representatives for Pic^d(G) as SandpileDivisor objects.
    reps = S.picard_representatives(d)
    reps = [D.q_reduced() for D in reps]  # ensure each is q_reduced
    
    # Compute the automorphism group H.
    H = G.automorphism_group()
    
    # Compute the orbits under the custom action.
    orbits = divisor_orbits(H, reps)
    
    # For each orbit, pick a representative and compute its stabilizer.
    orbit_dict = {}
    for orbit in orbits:
        rep_tuple = next(iter(orbit))
        S = reps[0].sandpile()  # assume all divisors share the same underlying sandpile
        v_sorted = sorted(Graph(S).vertices(sort=True))
        rep_dict = dict(zip(v_sorted, rep_tuple))
        rep_div = SandpileDivisor(S, rep_dict).q_reduced()
        
        # Compute the stabilizer in H: elements g such that action_on_divisor(g, rep_div) equals rep_div.
        stab_elements = [g for g in H if action_on_divisor(g, rep_div) == rep_div]
        stab_subgroup = H.subgroup(stab_elements)
        key = canonical_subgroup(H, stab_subgroup, subgroup_reps)
        orbit_dict.setdefault(key, 0)
        orbit_dict[key] += 1
    
    return orbit_dict


def gamma_classification(G):
    r"""
    Given a Sage graph G, compute for each degree \(d=0,\dots,n-1\) (where
    \(n=\#V(G)\)) the \(\mathrm{Pic}\)-representation of \(\mathrm{Pic}^d(G)\) via
    Pic_representation(G, d) (which returns a dictionary of the orbit-type).
    
    Then group degrees that yield the same representation. That is, define an equivalence
    relation on the set \(\{0,1,\dots,n-1\}\) by saying \(d\sim d'\) if
    Pic_representation(G, d) equals Pic_representation(G, d').
    
    Returns a dictionary mapping a sorted tuple of degrees (the equivalence class) to the
    common Pic_representation.
    """
    n = G.num_verts()
    H = G.automorphism_group()
    L = H.conjugacy_classes_subgroups()
    # Dictionary: rep_key -> list of degrees. We convert each representation to a canonical key.
    rep_to_degrees = {}
    for d in range(n):
        rep = Pic_representation(G, d, subgroup_reps=L)
        # Convert the rep dictionary to a canonical tuple.
        # We sort the items (as (key, value) pairs) to get an invariant key.
        rep_key = tuple(rep.get(li,0) for li in L)
        rep_to_degrees.setdefault(rep_key, []).append(d)
    
    # Now build the final classification dictionary.
    classification = {}
    for rep_key, degree_list in rep_to_degrees.items():
        # Use a sorted tuple of degrees as the key.
        key_degrees = tuple(sorted(degree_list))
        # Convert rep_key back to a dictionary.
        classification[key_degrees] = {sg:i for sg, i in zip(L, rep_key) if i>0}
    
    return classification

def Pic_representation2(G, d, subgroup_reps=None):
    r"""
    Given a Sage graph G and an integer degree d, compute an 
    \(\mathrm{Aut}(G)\)-mark for the action on \(\mathrm{Pic}^d(G)\) as follows:
    
      - Construct the sandpile object S = Sandpile(G).
      - Obtain a list of \(q\)-reduced representatives for \(\mathrm{Pic}^d(G)\)
        via S.picard_representatives(d).
      - Compute the automorphism group H = G.automorphism_group().
      - For each subgroup (up to conjugacy) in H.conjugacy_classes_subgroups(),
        count the number of divisors that are fixed by all elements of the subgroup.
    
    Returns a dictionary mapping a subgroup (representative of its conjugacy class)
    to the number of elements of \(\mathrm{Pic}^d(G)\) fixed by all elements of that subgroup.
    (This dictionary is the mark of the group action.)
    """
    # Construct the sandpile object and obtain the list of q_reduced representatives.
    S = Sandpile(G)
    reps = S.picard_representatives(d)
    reps = [D.q_reduced() for D in reps]
    
    # Compute the automorphism group.
    H = G.automorphism_group()
    
    # Get the list of subgroup representatives (up to conjugacy).
    if subgroup_reps is None:
        subgroup_reps = H.conjugacy_classes_subgroups()
    
    # For each subgroup, count the fixed points (i.e. divisors fixed by every element in the subgroup).
    mark = {}
    for subgroup in subgroup_reps:
        fixed_count = 0
        for D in reps:
            # Check if every g in the subgroup fixes D.
            if all(action_on_divisor(g, D) == D for g in subgroup.gens()):
                fixed_count += 1
        mark[subgroup] = fixed_count
    return mark

def gamma_classification2(G):
    r"""
    Given a Sage graph G, compute for each degree \(d=0,\dots,n-1\) (with \(n=\#V(G)\))
    the \(\mathrm{Aut}(G)\)-mark for \(\mathrm{Pic}^d(G)\) via Pic_representation2(G, d) (which returns
    a dictionary mapping each subgroup (up to conjugacy) to the number of fixed points).
    
    Then group degrees that yield the same mark. That is, define an equivalence
    relation on the set \(\{0,1,\dots,n-1\}\) by saying \(d\sim d'\) if
    Pic_representation2(G, d) equals Pic_representation2(G, d').
    
    Returns a dictionary mapping a sorted tuple of degrees (the equivalence class) to the
    common mark (as a dictionary mapping a subgroup to its fixed-point count).
    """
    n = G.num_verts()
    H = G.automorphism_group()
    # Use the same list of subgroup representatives as in Pic_representation2.
    subgroup_reps = H.conjugacy_classes_subgroups()
    
    # Group degrees by their marks.
    rep_to_degrees = {}
    for d in range(n):
        rep_mark = Pic_representation2(G, d, subgroup_reps)
        # Create a canonical key by listing the fixed counts for the subgroups in subgroup_reps.
        rep_key = tuple(rep_mark[subg] for subg in subgroup_reps)
        rep_to_degrees.setdefault(rep_key, []).append(d)
    
    # Build the final classification dictionary.
    classification = {}
    for rep_key, degree_list in rep_to_degrees.items():
        key_degrees = tuple(sorted(degree_list))
        # Reconstruct the mark dictionary from subgroup_reps and rep_key.
        mark_dict = {subg: count for subg, count in zip(subgroup_reps, rep_key)}
        classification[key_degrees] = mark_dict
    return classification



"""
# Dan Petersen's calculations

R.<L> = PolynomialRing(QQ)
s=SymmetricFunctions(R).schur()


m0n = [s([3]),L*s([4])-s([2,2]),L^2*s([5])-L*s([3,2])+s([3,1,1]),L^3*s([6])-L^2*(s([4,2]))+L*(s([4,1,1])+s([3,2,1]))-(s([4,1,1])+s([3,3])+s([2,2,1,1]))]  # These entries were copied by hand from the table on p. 22 of Getzler's "Operads and moduli spaces..."
m1n = [L*s([1]),L^2*s([2]),L^3*s([3])-s([1,1,1]),L^4*s([4])-s([4])*L^2-s([2,1,1])*L+s([3,1]),s([5])*L^5-(s([5])+s([4,1]))*L^3+(s([3,2])-s([3,1,1]))*L^2+(s([4,1])+s([3,2])+s([3,1,1]))*L-(s([5])+s([3,2])+s([2,2,1])+s([1,1,1,1,1])) ] # These entries were copied by hand from the table on p. 200 of Getzler's "Resolving mixed Hodge modules..."
j1n = []

for k in range(len(m1n)-1):
    j1n.append(m1n[k+1].derivative_with_respect_to_p1()+(m1n[k].derivative_with_respect_to_p1())*s([1]))


j2n = [L^3+L^4+L^5-1, s([1])*((1+L)*(L^3+L^4+L^5-1) + (1+L)*(L^4-1)),s([2])*( (1+L+L^2)*(L^5+L^4-1) + (L+L^2)*(L^4-2) + (L^5-L^4) ) + s([1,1])*( (1+L+L^2)*L^4 + (1+L)^2*(L^4-1)+ (L^2-L-1)) ]  # computed by pen and paper, here be dragons
j3n = [(L^6+L^5+1)*(1+L+L^2+L^3)-L^5*(1+L)+(-L^7-L^2+L+1)]

"""


# Code for patching things together
def HDpoly_interior_Mcal(g, n):
    r"""
    Return HDpoly(Mcal_g,n) for small g,n.

    EXAMPLES::

        sage: from admcycles.hodge_deligne_polynomials import HDpoly_interior_Mcal
        sage: HDpoly_interior_Mcal(0,3)
        s[3]
        sage: HDpoly_interior_Mcal(0,4)
        s[4]*L - s[2, 2]
        sage: HDpoly_interior_Mcal(1,1)
        s[1]*L
    """
    s=SymmetricFunctions(ZZ).schur()
    R = PolynomialRing(s, 'L')
    L = R.gens()[0]

    m0n = [s([3]),L*s([4])-s([2,2]),L**2*s([5])-L*s([3,2])+s([3,1,1]),L**3*s([6])-L**2*(s([4,2]))+L*(s([4,1,1])+s([3,2,1]))-(s([4,1,1])+s([3,3])+s([2,2,1,1]))]  # These entries were copied by hand from the table on p. 22 of Getzler's "Operads and moduli spaces..."
    m1n = [L*s([1]),L**2*s([2]),L**3*s([3])-s([1,1,1]),L**4*s([4])-s([4])*L**2-s([2,1,1])*L+s([3,1]),s([5])*L**5-(s([5])+s([4,1]))*L**3+(s([3,2])-s([3,1,1]))*L**2+(s([4,1])+s([3,2])+s([3,1,1]))*L-(s([5])+s([3,2])+s([2,2,1])+s([1,1,1,1,1])) ] # These entries were copied by hand from the table on p. 200 of Getzler's "Resolving mixed Hodge modules..."
    m2n = [L**3*s([]), (L**4+L**3)*s([1]), L**4*s([1,1])+(L**5+L**4-1)*s([2])] # eM23 := (L^6+L^5-L^4-L)*s[3]+(L^5-L)*s[2,1];
    
    if g == 0:
        return R(m0n[n-3])
    if g == 1:
        return R(m1n[n-1])
    if g == 2:
        return R(m2n[n])



# Code for patching things together
def HDpoly_interior_Jcal(g, n):
    r"""
    Return HDpoly(Jcal_g,n) for small g,n.
    """
    s=SymmetricFunctions(ZZ).schur()
    R = PolynomialRing(s, 'L')
    L = R.gens()[0]
    

    m0n = [s([3]),L*s([4])-s([2,2]),L**2*s([5])-L*s([3,2])+s([3,1,1]),L**3*s([6])-L**2*(s([4,2]))+L*(s([4,1,1])+s([3,2,1]))-(s([4,1,1])+s([3,3])+s([2,2,1,1]))]  # These entries were copied by hand from the table on p. 22 of Getzler's "Operads and moduli spaces..."
    m1n = [L*s([1]),L**2*s([2]),L**3*s([3])-s([1,1,1]),L**4*s([4])-s([4])*L**2-s([2,1,1])*L+s([3,1]),s([5])*L**5-(s([5])+s([4,1]))*L**3+(s([3,2])-s([3,1,1]))*L**2+(s([4,1])+s([3,2])+s([3,1,1]))*L-(s([5])+s([3,2])+s([2,2,1])+s([1,1,1,1,1])) ] # These entries were copied by hand from the table on p. 200 of Getzler's "Resolving mixed Hodge modules..."

    # j1n = []

    # for k in range(len(m1n)-1):
    #     j1n.append(m1n[k+1].derivative_with_respect_to_p1()+(m1n[k].derivative_with_respect_to_p1())*s([1]))
    j1n = [(L**2+L)*s[1],
           (L**2-1)*s[1, 1] + (L**3+L**2)*s[2],
           (-L-1)*s[1, 1, 1] + (L**3-L)*s[2, 1] + (L**4+L**3-L**2+1)*s[3],
           (-L-1)*s[1, 1, 1, 1] + (-L**2-L)*s[2, 1, 1] + (L**2-1)*s[2, 2] + (L**4-L**3-L**2+2*L+1)*s[3, 1] + (L**5+L**4-2*L**3-L**2+L)*s[4]]


    j2n = [L**3+L**4+L**5-1, s([1])*((1+L)*(L**3+L**4+L**5-1) + (1+L)*(L**4-1)),s([2])*( (1+L+L**2)*(L**5+L**4-1) + (L+L**2)*(L**4-2) + (L**5-L**4) ) + s([1,1])*( (1+L+L**2)*L**4 + (1+L)**2*(L**4-1)+ (L**2-L-1)) ]  # computed by pen and paper, here be dragons
    j3n = [(L**6+L**5+1)*(1+L+L**2+L**3)-L**5*(1+L)+(-L**7-L**2+L+1)]
    
    if g == 0:
        return R(m0n[n-3])
    if g == 1:
        return R(j1n[n-1])
    if g == 2:
        return R(j2n[n])
    if g == 3:
        return R(j3n[n])



# Finally, the main function. For fixed genus g and n markings,
# sum the contributions of all stable graphs (grouped by the number of edges).
def Hpoly_Mbar(g, n, termsout=False):
    r"""
    Return HDpoly(Mbar_{g,n}) (i.e. the Hodge–Deligne polynomial) for small g, n.
    
    It is computed as a sum over stable graphs Gamma:
    
      HDpoly(Mbar_{g,n}) = Sum_{Gamma} ( ⨂_{v in Vert(Gamma)} HDpoly(Mcal_{g(v), n(v)}))^{Aut(Gamma)},
      
    where on the right we take the Aut(Gamma)-invariant part (via averaging)
    and then specialize by sending a representation to its dimension.

    EXAMPLES::

        sage: from admcycles.hodge_deligne_polynomials import *
        sage: Hpoly_Mbar(0,3)
        1
        sage: Hpoly_Mbar(0,4)
        L + 1
        sage: Hpoly_Mbar(0,5)
        L^2 + 5*L + 1
        sage: Hpoly_Mbar(0,6)
        L^3 + 16*L^2 + 16*L + 1
        sage: Hpoly_Mbar(1,1)
        L + 1
        sage: Hpoly_Mbar(1,2)
        L^2 + 2*L + 1
        sage: Hpoly_Mbar(1,3)
        L^3 + 5*L^2 + 5*L + 1
        sage: Hpoly_Mbar(1,4)
        L^4 + 12*L^3 + 23*L^2 + 12*L + 1
    """
    result = []
    # The expected number of edges is bounded by 3*g-2+n.
    for e in range(3*g - 2 + n):
        for gamma in list_strata(g, n, e):
            result.append((gamma,contribution_of_graph(gamma)))
    if termsout:
        return result    
    return sum(t for _, t in result)


def coeff_map(f, phi):
    r"""
    Apply a function to all coefficients of a polynomial and return the result.

    Given a polynomial f and a function phi, this applies phi to each coefficient
    of f and returns a new polynomial with the transformed coefficients. The 
    function automatically determines the appropriate base ring for the result.

    INPUT:

    - ``f`` -- a polynomial (univariate or multivariate)
    - ``phi`` -- a function that can be applied to coefficients of f

    OUTPUT:

    A polynomial over a base ring determined by the images of the coefficients
    under phi, with the same variables as f.

    EXAMPLES::

        sage: from admcycles.hodge_deligne_polynomials import coeff_map
        sage: R.<x, y> = PolynomialRing(ZZ)
        sage: f = 2*x^2 + 3*x*y + 5
        sage: double = lambda c: 2*c
        sage: g = coeff_map(f, double)
        sage: g
        4*x^2 + 6*x*y + 10
        sage: g.parent()
        Multivariate Polynomial Ring in x, y over Integer Ring

    Test with ring change::

        sage: to_rational = lambda c: QQ(c) / 2
        sage: h = coeff_map(f, to_rational)
        sage: h
        x^2 + 3/2*x*y + 5/2
        sage: h.parent()
        Multivariate Polynomial Ring in x, y over Rational Field

    Test with complex transformation::

        sage: add_i = lambda c: c + I
        sage: k = coeff_map(f, add_i)
        sage: k
        (I + 2)*x^2 + (I + 3)*x*y + (I + 5)
        sage: k.parent().base_ring()
        Number Field in I with defining polynomial x^2 + 1 with I = 1*I

    Univariate case::

        sage: R.<t> = PolynomialRing(QQ)
        sage: p = t^3 + 2*t + 1
        sage: square = lambda c: c^2
        sage: q = coeff_map(p, square)
        sage: q
        t^3 + 4*t + 1

    Zero polynomial::

        sage: zero = R.zero()
        sage: coeff_map(zero, double)
        0

    Constant polynomial::

        sage: const = R(42)
        sage: coeff_map(const, lambda c: c/6)
        7

    TESTS::

        sage: # Test with symmetric functions transformation
        sage: s = SymmetricFunctions(QQ).schur()
        sage: R.<L> = PolynomialRing(s)
        sage: f = s[2,1]*L^2 + s[3]*L + s[1,1,1]
        sage: # Apply a simple transformation to Schur functions
        sage: phi = lambda schur_func: schur_func.degree()
        sage: result = coeff_map(f, phi)
        sage: result
        3*L^2 + 3*L + 3
        sage: result.parent()
        Univariate Polynomial Ring in L over Integer Ring
    """
    from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
    from sage.structure.sequence import Sequence
    
    # Handle zero polynomial
    if f.is_zero():
        return f.parent().zero()
    
    # Get polynomial info
    var_names = f.parent().variable_names()
    coeff_dict = f.dict()
    
    # Apply phi to all coefficients
    new_coeffs = {}
    for exp_tuple, coeff in coeff_dict.items():
        try:
            new_coeffs[exp_tuple] = phi(coeff)
        except Exception as e:
            raise ValueError(f"Failed to apply phi to coefficient {coeff}: {e}")
    
    # Handle case where phi eliminates all coefficients (makes them zero)
    non_zero_coeffs = {exp: coeff for exp, coeff in new_coeffs.items() if coeff != 0}
    if not non_zero_coeffs:
        # All coefficients became zero
        # Return zero in original polynomial ring (phi might not preserve ring)
        return f.parent().zero()
    
    # Determine the base ring for the result
    coeff_values = list(non_zero_coeffs.values())
    
    # Convert Python basic types to Sage elements
    sage_coeff_values = []
    for c in coeff_values:
        if isinstance(c, (int, float)):
            from sage.rings.integer_ring import ZZ
            from sage.rings.rational_field import QQ
            if isinstance(c, int):
                sage_coeff_values.append(ZZ(c))
            else:
                sage_coeff_values.append(QQ(c))
        else:
            sage_coeff_values.append(c)
    
    try:
        new_base_ring = Sequence(sage_coeff_values).universe()
    except Exception:
        # Fallback: try to find a common parent manually
        new_base_ring = sage_coeff_values[0].parent()
        for c in sage_coeff_values[1:]:
            new_base_ring = new_base_ring.common_parent(c.parent())
    
    # Create new polynomial ring
    if len(var_names) == 1:
        # Univariate case
        new_poly_ring = PolynomialRing(new_base_ring, var_names[0])
    else:
        # Multivariate case
        new_poly_ring = PolynomialRing(new_base_ring, var_names)
    
    # Handle constant polynomial case
    def is_constant_exponent(exp_tuple):
        if isinstance(exp_tuple, int):
            return exp_tuple == 0
        return all(exp == 0 for exp in exp_tuple)
    
    if len(var_names) == 0 or all(is_constant_exponent(exp_tuple) for exp_tuple in non_zero_coeffs.keys()):
        # This is a constant polynomial
        # Find the constant term
        const_coeff = 0
        for exp_tuple, coeff in non_zero_coeffs.items():
            if is_constant_exponent(exp_tuple):
                const_coeff = coeff
                break
        if const_coeff != 0:
            return new_poly_ring(const_coeff)
        else:
            return new_poly_ring.zero()
    
    # Build result polynomial
    result = new_poly_ring.zero()
    gens = new_poly_ring.gens()
    
    for exp_tuple, coeff in non_zero_coeffs.items():
        # Build monomial
        monomial = new_poly_ring.one()
        if isinstance(exp_tuple, int):
            # Univariate case: exp_tuple is just the exponent
            if exp_tuple > 0:
                monomial = gens[0] ** exp_tuple
        else:
            # Multivariate case: exp_tuple is a tuple of exponents
            for i, exp in enumerate(exp_tuple):
                if exp > 0:
                    monomial *= gens[i] ** exp
        result += new_poly_ring(coeff) * monomial
    
    return result



def manual_tensor_induct(cf, G, H):
    """
    Return the tensor-induced class function to the supergroup G.

    This implements tensor induction as defined by Gluck and Isaacs, which
    generalizes ordinary induction by replacing direct sums with tensor products.
    
    The tensor-induced character χ^{⊗↑G} is defined by:
    χ^{⊗↑G}(g) = ∏_{t ∈ T_0} χ(t g^{n(t)} t^{-1})
    
    where T is a right transversal of H in G, T_0 contains one representative
    from each g-orbit on T, and n(t) is the size of the g-orbit of t.

    INPUT:

    - ``G`` -- a finite group containing self._group as a subgroup

    OUTPUT:

    The tensor-induced class function on G.

    EXAMPLES::

        sage: from admcycles.class_functions import FGClassFunctions
        sage: G = SymmetricGroup(3)
        sage: H = G.subgroup([G((1,2))])
        sage: RH = FGClassFunctions(H)
        
        sage: # Tensor induction of trivial character
        sage: chi_trivial = RH.trivial_character()
        sage: chi_trivial_up = chi_trivial.tensor_induct(G)
        sage: chi_trivial_up.values()
        [1, 1, 1]
        sage: chi_trivial_up == FGClassFunctions(G).trivial_character()
        True
        
        sage: # Tensor induction of sign character of C2
        sage: # Find the sign character (the one that sends (1,2) to -1)
        sage: chi_sign = None
        sage: for chi in RH.irreducible_characters():
        ....:     if chi(G((1,2))) == -1:
        ....:         chi_sign = chi
        ....:         break
        sage: chi_sign.values()
        [1, -1]
        sage: chi_sign_up = chi_sign.tensor_induct(G)
        sage: chi_sign_up.values()
        [1, -1, 1]
        sage: chi_sign_up == FGClassFunctions(G).sign_character()
        True

    TESTS::

        sage: from admcycles.class_functions import FGClassFunctions
        sage: G = SymmetricGroup(4)
        sage: H = G.subgroup([G((1,2)), G((3,4))])  # Klein four-group
        sage: RH = FGClassFunctions(H)
        
        sage: # Check dimension formula: dim(χ^{⊗↑G}) = χ(1)^{[G:H]}
        sage: chi = RH.irreducible_characters()[1]  # Any non-trivial character
        sage: chi_up = chi.tensor_induct(G)
        sage: chi_up.degree()
        1
        sage: chi.degree() ** (G.order() // H.order())
        1
        
        sage: # Tensor induction preserves the trivial character
        sage: trivial = RH.trivial_character()
        sage: trivial_up = trivial.tensor_induct(G)
        sage: trivial_up == FGClassFunctions(G).trivial_character()
        True
        
        sage: # Test with cyclic subgroup C4 < S4
        sage: H_cyclic = G.subgroup([G((1,2,3,4))])  # Cyclic group of order 4
        sage: RH_cyclic = FGClassFunctions(H_cyclic)
        sage: chi_cyclic = RH_cyclic.trivial_character()
        sage: chi_cyclic_up = chi_cyclic.tensor_induct(G)
        sage: chi_cyclic_up == FGClassFunctions(G).trivial_character()
        True
        
        sage: # Test with dihedral group D4 < S4
        sage: D4 = G.subgroup([G((1,2,3,4)), G((1,3))])
        sage: RD4 = FGClassFunctions(D4)
        sage: chars_D4 = RD4.irreducible_characters()
        sage: chi_D4 = chars_D4[0]  # Trivial character
        sage: chi_D4_up = chi_D4.tensor_induct(G)
        sage: chi_D4_up.degree()
        1
        sage: chi_D4.degree() ** (G.order() // D4.order())
        1
    """
    # Verify that H is a subgroup of G
    if not H.is_subgroup(G):
        raise ValueError(f"{H} is not a subgroup of {G}")
    
    # Get coset representatives
    # G.cosets(H) returns left cosets gH
    # For right cosets Hg, we use the same representatives g
    left_cosets = G.cosets(H)
    right_reps = [coset[0] for coset in left_cosets]  # Representatives for right cosets Hg
    
    # Create index dictionary for fast lookup
    index = {t: i for i, t in enumerate(right_reps)}
    
    # Compute character values for each conjugacy class representative of G
    G_conjugacy_classes = G.conjugacy_classes()
    G_representatives = [cc.representative() for cc in G_conjugacy_classes]
    
    tensor_induced_values = []
    
    for g in G_representatives:
        # For this g, find the permutation it induces on right cosets
        # The action is: coset Ht maps to coset Htg
        # We need to find which index j has Ht_j = Htg
        perm_list = []
        for i, t in enumerate(right_reps):
            tg = t * g
            # Find j such that tg and right_reps[j] are in the same right coset
            # This means tg * right_reps[j]^{-1} is in H
            for j, s in enumerate(right_reps):
                if (tg * s.inverse()) in H:
                    perm_list.append(j)
                    break
        
        # Convert to permutation (Sage uses 1-based indexing for permutations)
        from sage.combinat.permutation import Permutation
        perm = Permutation([p + 1 for p in perm_list])
        
        # Compute the product over cycle representatives
        product = 1
        for cycle in perm.cycle_tuples(singletons=True):
            # Get cycle length and a representative
            cycle_length = len(cycle)
            t_index = cycle[0] - 1  # Convert back to 0-based
            t = right_reps[t_index]
            
            # Compute h = t g^{cycle_length} t^{-1}
            h = t * (g ** cycle_length) * t.inverse()
            
            # Multiply by χ(h)
            product *= coeff_map(cf, lambda x : x(h))    ## make work with polynomials
        
        tensor_induced_values.append(product)
    
    # Create the tensor-induced class function on G
    # parent_G = FGClassFunctions(G)
    # return parent_G.element_class(parent_G, tensor_induced_values)
    return manual_construct_FGClassFunction(G, tensor_induced_values)


def manual_construct_FGClassFunction(G, values):
    r"""
    Construct element of polynomial ring over FGClassFunctions(G),
    with values being element of Polynomial Ring in same variables over integers.
    """
    parent_G = FGClassFunctions(G)
    R = sum(values).parent()
    vnames = R.variable_names()
    T = PolynomialRing(parent_G, vnames)
    monos = set(a for b in values for a in R(b).monomials())
    return T(sum(parent_G.element_class(parent_G, [vi.monomial_coefficient(m) for vi in values]) * T(m) for m in monos))


# Now, given a stable graph gamma, we form the product over vertices
# of HDpoly_interior_Mcal(g(v), n(v)) (where n(v) is the number of legs
# at vertex v), view this as a representation of the permutation group on all legs,
# and then take the Aut(gamma)-invariant part by averaging the character.
def contribution_of_graph(gamma):
    """
    Given a stable graph gamma, return its contribution to HDpoly(Mbar)
    after taking the Aut(gamma)-invariants.
    
    In other words, if at each vertex v we have the representation 
      R_v = HDpoly_interior_Mcal(g(v), len(legs_v)),
    then we form the external product R = ⨂_v R_v (which is a representation
    of S_{total number of legs}). The contribution is the dimension of
      R^{Aut(gamma)} = (1/|Aut(gamma)|) * sum_{sigma in Aut(gamma)} chi_R(sigma).
    """
    GL, GV, LV_dict, vert_orbits = get_action_data(gamma)
    
    HDfactors = []
    # for a representative of each vertex orbit, get the stabilizer
    for orbit in vert_orbits:
        v = orbit[0]  # vertex of gamma
        gv, nv = gamma.genera(v), gamma.num_legs(v)
        Stab = GL.subgroup([g for g in GL if LV_dict[g](v)==v])
        legdict = {i+1:l for i,l in enumerate(gamma.legs(v))}
        legdictinv = {b:a for a,b in legdict.items()}
        
        # determine action of Stab on legs at v
        Snv = SymmetricGroup(nv)
        gens_im = [Snv([ legdictinv[sig(legdict[i])] for i in range(1,nv+1)]) for sig in Stab.gens()]
        Stab_morphism = PermutationGroupMorphism_im_gens(Stab, Snv, gens_im)
        
        # calculations with characters
        FGCF = FGClassFunctions(Snv)
        Fv = HDpoly_interior_Mcal(gv, nv)  # Schur function[L] representation
        
        # now convert into a polynomial in L over FGCF(Snv)
        Fvclassfnct = coeff_map(Fv, lambda x: FGCF.from_schur_function(x))
        
        
        # see as a function on the stabilizer (in the leg automorphism group)
        rest_fct = coeff_map(Fvclassfnct, lambda x: x.homomorphism_pullback(Stab_morphism))
        
        # take the tensor induced representation in the leg automorphism group GL 
        tensor_induced_rep = manual_tensor_induct(rest_fct, GL, Stab)  # coeff_map(rest_fct, lambda x: x.tensor_induct(GL))
        HDfactors.append(tensor_induced_rep)
    # get GL-equivariant representation for \prod_{v in V(gamma)} HDpoly(Mcal_{g(v),n(v)}) as product
    Hprod = prod(HDfactors)
    # print(Hprod)
    
    # extract GL-invariant part via scalar product
    FGCF_GL = FGClassFunctions(GL)
    O = FGCF_GL.one()
    return coeff_map(Hprod, lambda x: x.scalar_product(O))


def Hpoly_Jbar(g, n, d, phi=None, termsout=False):
    r"""
    Return HDpoly(Jbar_{g,n}^d(phi)) (i.e. the Hodge–Deligne polynomial) for small g, n.

    EXAMPLES::

        sage: from admcycles.hodge_deligne_polynomials import *
        sage: Hpoly_Jbar(0,3,0)
        1
        sage: Hpoly_Jbar(0,4,0)
        L + 1
        sage: Hpoly_Jbar(0,5,0)
        L^2 + 5*L + 1
        sage: Hpoly_Jbar(0,6,0)
        L^3 + 16*L^2 + 16*L + 1
        sage: Hpoly_Jbar(1,1,0)  # to be confirmed mathematically
        L^2 + 2*L + 1
        sage: Hpoly_Jbar(1,2,0)  # to be confirmed mathematically
        L^3 + 4*L^2 + 4*L + 1
        sage: Hpoly_Jbar(1,3,0)  # to be confirmed mathematically
        L^4 + 8*L^3 + 15*L^2 + 8*L + 1
        sage: Hpoly_Jbar(1,4,0)  # to be confirmed mathematically
        L^5 + 16*L^4 + 54*L^3 + 54*L^2 + 16*L + 1
    """
    if phi is None:
        V = GraphStabilitySpace(g, n)
        B = V.basis(d)
        if not B:
            phi = V.zero(d)
        else:
            cv = random_vector(len(B), 1)
            phi = sum([cvi * bi for cvi, bi in zip(cv, B)], V.zero())
    result = []
    # The expected number of edges is bounded by 3*g-2+n.
    for e in range(3*g - 2 + n):
        for gamma in list_strata(g, n, e):
            for picphi, stab in qs_multidegree_orbits(gamma, d, phi):
                result.append((gamma, picphi, stab, contribution_of_picgraph(gamma, picphi, stab)))
    if termsout:
        return phi, result
    return sum(t for _, _, _, t in result)   


def contribution_of_picgraph(gamma, picphi, stab):
    """
    Given a stable graph gamma, a quasi-stable multidegree picphi on gamma and the stabilizer group
    stab of picphi, return its contribution to HDpoly(Jbar)
    after taking the Aut(gamma)-invariants.
    """
    GL = gamma.leg_automorphism_group()
    _ , _, LV_dict, vert_orbits = get_action_data(gamma, stab)
    
    HDfactors = []
    # for a representative of each vertex orbit, get the stabilizer
    for orbit in vert_orbits:
        v = orbit[0]  # vertex of gamma
        gv, nv = gamma.genera(v), gamma.num_legs(v)
        vStab = stab.subgroup([g for g in stab if LV_dict[g](v)==v])
        legdict = {i+1:l for i,l in enumerate(gamma.legs(v))}
        legdictinv = {b:a for a,b in legdict.items()}
        
        # determine action of vStab on legs at v
        Snv = SymmetricGroup(nv)
        gens_im = [Snv([ legdictinv[sig(legdict[i])] for i in range(1,nv+1)]) for sig in vStab.gens()]
        Stab_morphism = PermutationGroupMorphism_im_gens(vStab, Snv, gens_im)
        
        # calculations with characters
        FGCF = FGClassFunctions(Snv)
        Fv = HDpoly_interior_Jcal(gv, nv)  # Schur function[L] representation
        
        # now convert into a polynomial in L over FGCF(Snv)
        Fvclassfnct = coeff_map(Fv, lambda x: FGCF.from_schur_function(x))
        
        
        # see as a function on the stabilizer (in the leg automorphism group)
        rest_fct = coeff_map(Fvclassfnct, lambda x: x.homomorphism_pullback(Stab_morphism))
        
        # take the tensor induced representation in the leg automorphism group GL 
        tensor_induced_rep = coeff_map(rest_fct, lambda x: x.tensor_induct(stab))
        HDfactors.append(tensor_induced_rep)
    # get stab-equivariant representation for \prod_{v in V(gamma)} HDpoly(Jcal_{g(v),n(v)}) as product
    Hprod = prod(HDfactors)
    
    # multiply by torus equivariant factor
    V = first_homology_character(picphi, stab)
    r = V.degree()
    R = PolynomialRing(FGClassFunctions(stab), 'L')
    L = R.gen()
    Tfactor = R(sum((-1)**k * V.exterior_power(k) * L**(r-k) for k in range(r+1)))
    Hprod *= Tfactor
    
    # take induced representation in GL (this will give sum of all contributions from the GL-orbit of picphi)
    Hinduct = coeff_map(Hprod, lambda x: x.induct(GL))
    
    # extract GL-invariant part via scalar product
    FGCF_GL = FGClassFunctions(GL)
    O = FGCF_GL.one()
    return coeff_map(Hinduct, lambda x: x.scalar_product(O))




def get_action_data(gamma, leg_aut=None):
    """
    Return leg-automorphism group, vertex automorphism group, a dictionary between them and the vertex orbits.
    
    If leg_aut is manually specified, use that group instead of the full leg automorphism group.

    EXAMPLES::

        sage: from admcycles.hodge_deligne_polynomials import get_action_data
        sage: from admcycles import StableGraph, list_strata
        sage: gamma = StableGraph([1,1],[[1],[2]],[(1,2)])
        sage: get_action_data(gamma)
        (Subgroup generated by [(1,2), ()] of (Symmetric group of order 2! as a permutation group),
         Permutation Group with generators [(), (0,1)],
         {(): (), (1,2): (0,1)},
         ((0, 1),))
        sage: for e in range(5):
        ....:     for gamma in list_strata(4,0,e):
        ....:         assert gamma.vertex_automorphism_group().is_isomorphic(get_action_data(gamma)[1])
        ....:
    """
    if leg_aut is None:
        # Get leg automorphism group
        leg_aut = gamma.leg_automorphism_group()
    
    # Get number of vertices
    n_verts = len(gamma.genera())
    
    # Domain for vertex permutations 
    domain = list(range(n_verts))
    
    # For each permutation in leg_aut, get induced vertex permutation
    vertex_perms = {g : gamma.leg_automorphism_induce(g) for g in leg_aut}
    
    # Generate vertex permutation group with explicit domain
    from sage.groups.perm_gps.permgroup import PermutationGroup
    vertex_aut = PermutationGroup(list(vertex_perms.values()), domain=domain)
    
    # Get orbits
    return leg_aut, vertex_aut, vertex_perms, vertex_aut.orbits()

