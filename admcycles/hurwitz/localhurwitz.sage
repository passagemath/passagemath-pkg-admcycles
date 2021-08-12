from admcycles import *
import collections
import itertools

def psiint(tau):
    r"""
    Given a genus g and a list tau=(tau1, ..., taun) this computes the integral
      \int_{Mbar_g,n} psi_1^tau1 ... psi_n^taun.

    INPUT::

        - tau : list of integers

    EXAMPLES::

        sage: from admcycles import *
        sage: psiint([1])
        1/24
        sage: psiint([1,2])
        0
        sage: psiint([1,3])
        0
        sage: psiint([1,4])
        1/384
    """
    n = len(tau)   # number of markings
    deg = sum(tau) # degree of the insertion psi_1^tau1 ... psi_n^taun
    # There exists at most one g such that the corresponding integral is nonzero, determined by the relation 3g-3+n = deg
    gtild = deg + 3 - n
    if gtild%3 == 0:
        g = gtild//3
        psiproduct = prod(psiclass(i+1,g,n)^tau[i] for i in range(n))
        return psiproduct.evaluate()
    else:
        return 0

def aut_mu(mu):
    r"""
    Computes the number of automorphisms of the partition mu.

    INPUT::

        - mu : list of integers

    EXAMPLES::

        sage: aut_mu([1,2,3])
        1
        sage: aut_mu([1,1,2])
        2
        sage: aut_mu([1,1,1,2,2])
        12
        sage: aut_mu([])
        1
    """
    aut_mu = 1; #count |aut(mu)|
    counter = collections.Counter(mu)
    occurences = counter.values()
    aut_mu = prod(factorial(c) for c in occurences)
    return aut_mu


def monodromy_generator(each_profile):
    r"""
    Given a list of positive integers each_profile=[a_1,..,a_2], this gives a list of tuples which corresponds to an
    element in the symmetric group of order the sum of elements in the input list 
    whose cycle decomposition type is precisely that of the input.
    INPUT::

        - each_profile : list of integers

    EXAMPLES::
        
        sage: monodromy_generator([])
        []
        sage: monodromy_generator([1,2,3])
        [(1, 2, 3), (4, 5)]
        sage: monodromy_generator([2,3,5])
        [(1, 2, 3, 4, 5), (6, 7, 8), (9, 10)]
        sage: monodromy_generator([5,4,1,1])
        [(1, 2, 3, 4, 5), (6, 7, 8, 9)]
    """   
    each_profile.sort(reverse=True);
    monodromy_class = [];
    counter = 0;
    for ramification_degree in each_profile:
        if ramification_degree < 1:
            print("You are entering nonsense! Ramification degree cannot be smaller than 1");

        if counter == 0:
            prev_ramification = ramification_degree;
        if ramification_degree > prev_ramification:
            print("This is wrong, the profiles are assumed to be non ascending!");
       
        if ramification_degree == 1:
            break;


        mylist = range(ramification_degree);
        monodromy = tuple([x+1+counter for x in mylist]);
            
        counter = counter+ramification_degree;
        prev_ramification = ramification_degree;
        monodromy_class.append(monodromy);
    return monodromy_class;
    
           
def tuple_to_list(profiles):
    my_profiles=[];
    r"""
    Given a tuple of tuples of integers, turn it into a list of lists of integers to make the programming easier.
    But if a list of lists is given, it will return the orginal list of lists
    INPUT::

        - each_profile : tuple of tuples of integers or list of lists of integers

    EXAMPLES::
        
        sage: tuple_to_list((()))
        []
        sage: tuple_to_list((6),(6))
        [[6], [6]]
        sage: tuple_to_list((5,1),(6,2))
        [[5, 1], [6, 2]]
        sage: tuple_to_list([[3,2,1],[6],[5,1]])
        [[3, 2, 1], [6], [5, 1]]
    """ 
    for i in range(len(profiles)):
        if type(profiles[i])==sage.rings.integer.Integer:
            
            x=[(profiles[i])];
            my_profiles.append(x);
            continue;
        x=list(profiles[i]);
        my_profiles.append(x);
    return my_profiles;
    
    
def connected_hurwitz(target_g,degree,profiles):
    r"""
    Given profiles: tuple of tuple of positive integers (or a list of list of positive integers):
    ((a_1,...,a_p),(b_1,...,b_q),...,(c_1,...,c_r)). The output is the Hurwitz number: 
    H_{g -> target_g}(((a_1,...,a_p),(b_1,...,b_q),...,(c_1,...,c_r))) i.e. the weighted counts of the maps of degree connected       Riemann surfaces 
    ramified over a fixed Riemann surface of genus target_g with ramification profiles specified by the input profiles.
    
    INPUT::

        - target_g : a non-negative integer
        
        - degree : a non-negatie integer
        
        - profiles : a tuple of tuples of positive integers or empty

    EXAMPLES::
        
        sage: connected_hurwitz(0,1,(()))
        1
        sage: connected_hurwitz(0,3,((3),(3)))
        1/3
        sage: connected_hurwitz(1,2,(()))
        3/2
        sage: connected_hurwitz(0,4,((3,1),(2,2),(2,2)))
        0
        sage: connected_hurwitz(0,4,((2,2),(2,1,1),(2,1,1),(2,1,1),(2,1,1)))
        12
    """ 
    final_results = [];
    
    big_counter = 0;

    G = SymmetricGroup(degree);
    all_relevant_permutations=[];
    all_relevant_permutations_lengths=[];
    branch_number = len(profiles);
    identity = G([]);
    list_of_first_2g_generators=[];
    list_of_the_rest_of_the_generators=[];
    profiles=tuple_to_list(profiles);
    for each_profile in profiles:
        counter=0;
        monodromy_class = monodromy_generator(list(each_profile));
 
        g = G(monodromy_class);
        C = G.conjugacy_class(g);
        
        all_relevant_permutations.append(C);
        
        all_relevant_permutations_lengths.append(list(range(len(C))));
    list_of_the_rest_of_the_generators = list(itertools.product(*all_relevant_permutations_lengths));
    if target_g>0:
        list_of_first_2g_generators = list(itertools.product(range(factorial(degree)),repeat=2*target_g));
        for one_possible_combination_of_generators in list_of_first_2g_generators:
            
            group_elements_1 = [];
            group_elements_2 = [];
            group_product_1 = identity;
            group_product_2 = identity;
            group_product = identity;
            group_elements = [];
            for i in range(2*target_g-1):
                if i%2==0:
                    a_i = G[one_possible_combination_of_generators[i]];
                    b_i = G[one_possible_combination_of_generators[i+1]];
                    group_product_1 = group_product_1*a_i*b_i*a_i**(-1)*b_i**(-1);

                    group_elements_1.append((a_i));#have to make it a string and stuff
                    group_elements_1.append((b_i));
            for one_possible_combination_of_punctured_loops in list_of_the_rest_of_the_generators:
                group_product_2=identity;
                group_elements_2=[];
                for j in range(branch_number):
                    rho_j = all_relevant_permutations[j][one_possible_combination_of_punctured_loops[j]];
                    group_product_2 = group_product_2*rho_j;
                    group_elements_2.append((rho_j));
                group_product = group_product_1*group_product_2;
                group_product_2=identity;
                group_elements=group_elements_1+group_elements_2;
                group_elements_2=[];
                if group_product == identity:
                    G_sub = PermutationGroup(group_elements);
                    if G_sub.is_transitive([1..degree]) == True:
                        big_counter=big_counter+1;
                        final_results.append(group_elements);
    if target_g==0:
        for one_possible_combination_of_punctured_loops in list_of_the_rest_of_the_generators:
                group_product = identity;
                group_elements = [];
                for j in range(branch_number):
                    rho_j = all_relevant_permutations[j][one_possible_combination_of_punctured_loops[j]];
                    group_product = group_product*rho_j;
                    group_elements.append((rho_j));
                
                if group_product == identity:
                    G_sub = PermutationGroup(group_elements);

                    if G_sub.is_transitive([1..degree]) == True:
                        
                        big_counter=big_counter+1;
                        final_results.append(group_elements);
    hurwitz_number =  big_counter/factorial(degree);
    
    return big_counter/factorial(degree)
    
    
def simple_ramification_ELSV(mu,g):
    r"""
    Given a partition mu and domain genus g, the function computes the hurwitz number of genus g to PP^1 cover with 
    fixed ramification profile over infinity and simple ramifications elsewhere using ELSV formula.
    The program does not assume that 3g-3+n>0.
    
    INPUT::
    
        - mu : non-empty list/tuple of integers
        
        - g : non negative integer
        
    EXAMPLES::
    
        sage: simple_ramification_ELSV([3],0)
        1
        sage: simple_ramification_ELSV([3],1)
        9
        sage: simple_ramification_ELSV([2,1],1)
        40
        sage: simple_ramification_ELSV([2],0)
        1/2
        sage: simple_ramification_ELSV((2,1),1)
        40
    """
    h=len(mu);
    d=sum(mu);
    n=len(mu);
    product = 1;
    for i in range(h):
        product=product*mu[i]^(mu[i])/factorial(mu[i]);
    simple_ramification_number = 2*g-2+sum(mu)+len(mu);
    aut_mu = 1; #count |aut(mu)|
    counter = collections.Counter(mu);
    occurences = counter.values();
    ##for i in range(len(occurences)):
        ##aut_mu = aut_mu*factorial(occurences[i]);
    aut_mu = prod(factorial(c) for c in occurences);
    
    if 3*g-3+n<0:
        integral = d^(n-3);
        return integral*product/aut_mu*factorial(2*g-2+d+h)
    all_list = [[]];
    integral = 0;
    psi_term = 1;
    for i in range(g+1):
        lambda_term = lambdaclass(i,g,h);
        if 3*g-3+h-i<0:
            break;
        all_list = IntegerVectors(3*g-3+h-i,max_length=h).list();
        for one_list in all_list:
            for j in range(len(one_list)):
                coefficient = one_list[j];
                if coefficient > 0:
                    psi_term = psi_term*psiclass(j+1,g,h)^coefficient*mu[j]^coefficient;
            my_product = psi_term*lambda_term;
            summand = my_product.evaluate();
            integral = integral+(-1)^(i)*summand;
            psi_term=1;

    return integral*product/aut_mu*factorial(2*g-2+d+h)


def conjugacy_size(profile):
    r"""
    Given a partition, return the number of elements in the conjugacy class corresponding to this partition
    in the symmetric group of order sum of elements in the list. It is directly from an algebraic formula.
    INPUT::

        - profile : tuple/list of positive integers
        

    EXAMPLES::
        
        sage: conjugacy_size([2,1])
        3
        sage: conjugacy_size([5])
        24
        sage: conjugacy_size([2,1,1,1,1])
        15
        sage: conjugacy_size([4,4,4])
        1247400
    """ 
    
    
    product=1;
    profile_lengths=[];
    degree_lengths={};
    for degree in profile:
        if degree in degree_lengths:
            degree_lengths[degree]=degree_lengths[degree]+1;
            continue;
        if degree not in degree_lengths:
            degree_lengths[degree]=1;
    
    for degree in degree_lengths:
        product=product*degree^degree_lengths[degree]*factorial(degree_lengths[degree]);
    
    total_degree=sum(profile);
    return factorial(total_degree)/product;
            

def cycle_to_permu(cycles,degree):
    r"""
    This function changes the cycle presentation of an element in the symmetric group to the permutation presentation.
    INPUT::

        - cycles : a list of tuples of positive integers
        
        - degree : a positive integer
        

    EXAMPLES::
        
        sage: cycle_to_permu([(1,2),(3,4)],4)
        [2, 1, 4, 3]
        sage: cycle_to_permu([(1,2,3),(4,5)],5)
        [2, 3, 1, 5, 4]
        sage: cycle_to_permu([(1,2,3,4,5,6)],6)
        [2, 3, 4, 5, 6, 1]
    """ 
    
    my_list=[i for i in range(1,degree+1)];
    for cycle in cycles:
        length=len(cycle);
        for i in range(length-1):
            my_list[cycle[i]-1]=cycle[i+1];
        my_list[cycle[length-1]-1]=cycle[0];
    return my_list;



def disconnected_burnside(genus,degree,profiles):
    r"""
    This function computes the possibly disconnected Hurwitz number given the domain genus, degree of the map, and
    ramification profiles given as a list/tuple of partitions of degree. This uses burnside formula for computation
    INPUT::

        - genus : non negative integer
        
        - degree : positive integer
        
        - profiles : a list/tuple of list/tuples of positive integers, each of which is a partition of degree
        

    EXAMPLES::
        
        sage: disconnected_burnside(0,6,[[6],[6]])
        1/6
        sage: disconnected_burnside(0,7,[[7],[4,1,1,1],[4,1,1,1]])
        1
        sage: disconnected_burnside(1,4,[[2,1,1],[2,1,1]])
        80
        
    """     
    n=factorial(degree);
    all_partitions = Partitions(degree).list();
    G=SymmetricGroup(degree);
    
    identity_permu=[i for i in range(1,degree+1)];product=1;
    result=0;
    counter=1;

        
    for partition in all_partitions:
 
        rho_dimension=SymmetricGroupRepresentation(partition, 'specht').representation_matrix(Permutation(identity_permu)).nrows();
        data_profiles={};
        for profile in profiles:
            old_profile=profile;
            profile=tuple(profile);
            if profile in data_profiles:
                size_C_g=data_profiles[profile][0];
                char_permu=data_profiles[profile][1];
                product=product*char_permu*size_C_g/rho_dimension;
                continue;
            if profile not in data_profiles:
                cycle=monodromy_generator(old_profile);
                
                size_C_g = conjugacy_size(old_profile);
                permu=cycle_to_permu(cycle,degree);
                char_permu=SymmetricGroupRepresentation(partition, 'specht').representation_matrix(Permutation(permu)).trace();
                
                data_profiles[profile]=(size_C_g,char_permu);
                product=product*char_permu*size_C_g/rho_dimension;
                continue;
        
        product=product*(rho_dimension/n)**(2-2*genus);
        result=result+product;
        product=1;
        counter=counter+1;
    
    return result;


def q_orbifold_r_spin_Hurwitz(g,partition,q,r):
    r"""
    This function computes q orbifold r-ELSV formula from the paper: https://arxiv.org/abs/1905.04524
    Note: Letting q=r=1, it differs from the classial ELSV formula by a factor of Aut(partition)/factorial(m)
    where m is the number of simply ramified points i.e. m=(2g-2+len(partition)+sum(partition))/r.
    INPUT::

        - g : a positive integer
        
        - partition : a list of positive
        
        - q : a positive integer
        
        - r : a positive integer
        

    EXAMPLES::
        
        sage: q_orbifold_r_spin_Hurwitz(0,[5],1,2)
        1/2
        sage: q_orbifold_r_spin_Hurwitz(1,[2,1],1,1)
        1/3
        sage: q_orbifold_r_spin_Hurwitz(0,[3,3],1,2)
        3
        sage: q_orbifold_r_spin_Hurwitz(0,[6],2,2)
        1/3
        sage: q_orbifold_r_spin_Hurwitz(0,[3,3,3],1,10)
        10
        
    """   
    
    n = len(partition);
    degree=sum(partition);
    if n==1 and g==0:
        d=partition[0];
        if d%q != 0:
            return 0;
        d=d/q;
        if (d-1)%r != 0:
            return 0;
        N=(d-1)/(r);
        return q*(q*d)^(N-2)/factorial(N);
    if n==2 and g==0:
        mu_1=partition[0];mu_2=partition[1];
        if (mu_1+mu_2)%(q*r) != 0:
            return 0;
        MU_1=mu_1//(q*r);MU_2=mu_2//(q*r);
        if mu_1%(q*r)==0:
            return mu_1^(MU_1)*mu_2^(MU_2)/(factorial(MU_1)*factorial(MU_2))/(mu_1+mu_2);
        return q*r*mu_1^(MU_1)*mu_2^(MU_2)/(factorial(MU_1)*factorial(MU_2))/(mu_1+mu_2);
        

    combinatorial_data = 0;
    part_1=r^(2*g-2+n);
    part_2=(q*r)^(((2*g-2+n)*q+sum(partition))/(q*r));
    part_3=1;
    integer_part = 1;
    for mu in partition:
        integer_part = floor(mu/(q*r));
        part_3 = part_3*(mu/(q*r))^(integer_part)/(gamma(integer_part+1));
    combinatorial_data = part_1*part_2*part_3;

    chiodo_datum = [];
    for mu in partition:
        chiodo_datum.append(-mu%(q*r));
    
    integral=0; dimension = 3*g-3+n;my_product=1;summand=0;
    for d in range(dimension+1):
        
        degree = d;
        
        all_list = IntegerVectors(3*g-3+n-degree,max_length=n).list();
        chiodo_d_term = DR_cycle(g,chiodo_datum,d=degree,k=q,chiodo_coeff=True,r_coeff=q*r)#*(r^(2*g-2*degree-1));
        
        psi_term = 1;
        for one_list in all_list:
        
            for j in range(len(one_list)):
                coefficient = one_list[j];
                
                psi_term = psi_term*(psiclass(j+1,g,n)*(partition[j]/(q*r)))^coefficient;
        
            my_product = psi_term*chiodo_d_term;
            
            summand=my_product.evaluate();
            
            integral=integral+summand/(r^(2*degree-2*g+1));
            psi_term=1;
    
    
    return integral*combinatorial_data



def profile_translator_to_new(profiles):
    r"""
    Given a ramification profile of the form a list(tuple) of list(tuple) of postive integers,
    lable the branch points and return a list of tuples. This is used in the connected recursions
    Best see the examples below:

    INPUT::

        - profiles : list(tuple) of list(tuple) of integers

    EXAMPLES::

        sage: profile_translator_to_new([[3,2,1],[2,2,2],[1,1,4]])
        [(1, 3), (1, 2), (1, 1), (2, 2), (2, 2), (2, 2), (3, 1), (3, 1), (3, 4)]
        sage: profile_translator_to_new([[2,2],[1,3]])
        [(1, 2), (1, 2), (2, 1), (2, 3)]
        sage: profile_translator_to_new([[1,1]])
        [(1, 1), (1, 1)]
    """
    my_profile=[];
    position=1;
    for profile in profiles:
        for degree in profile:
            my_profile.append((position,degree));
        position=position+1;
    return my_profile;


def profile_translator_to_old(profiles):
    r"""
    Given ramification profiles labelled by each branch point: i.e. in a form of a list of tuples. This functions returns
    their unlabelled versions i.e. put them into an ordered list.
    This is used in the connected recursions function. 
    Best see the examples below:

    INPUT::

        - profiles : list of tuple of integers

    EXAMPLES::

        sage: profile_translator_to_old([(1, 1), (1, 1)])
        [[1, 1]]
        sage: profile_translator_to_old([(1, 2), (1, 2), (2, 1), (2, 3)])
        [[2, 2], [1, 3]]
        sage: profile_translator_to_old([(1, 3), (1, 2), (1, 1), (2, 2), (2, 2), (2, 2), (3, 1), (3, 1), (3, 4)])
        [[1, 2, 3], [2, 2, 2], [1, 1, 4]]
    """    
    profiles.sort();
    my_profile=[];
    position=1;
    new_branch=[];
    for profile in profiles:
        if profile[0]==position:
            
            new_branch.append(profile[1]);
            
        if profile[0] !=position:
            my_profile.append(new_branch);
            new_branch=[profile[1]];
            position=profile[0];
    my_profile.append(new_branch);
    return my_profile;

def ELSV_reader(profiles):
    r"""
    Given a "old" ramification profile i.e. a list(tuple) of list(tuple) of postive integers, check whether it is of the form:
    one arbitrary ramification profile and simply ramified elsewhere. The output is a tuple where the first entry is True/False
    and the second entry is the arbitrary ramification profile over the infinity.
    This is used in the connected recursions to speed up the process.
    Whether these profiles makes sense (i.e. the domain genus is a non negative integer) is checked in another function
    Although ramification profiles with one branch point and one simply ramified profile above it is ruled out (it violates Riemann Hurwitz formula)
    Best see the examples below:

    INPUT::

        - profiles : list(tuple) of list(tuple) of integers

    EXAMPLES::

        sage: ELSV_reader([[2,1,1],[2,1,1],[2,1,1]])
        (True, [1, 1, 2])
        sage: ELSV_reader([[2,1,1],[2,1,1],[2,1,1],[4]])
        (True, [4])
        sage: ELSV_reader([[4],[2,1,1],[2,1,1],[2,1,1]])
        (True, [4])
        sage: ELSV_reader([[6]])
        (False, -1)
        sage: ELSV_reader([[2,1,1,1]])
        (False, -1)
        sage: ELSV_reader([[6],[2,1,1]])
        (False, -1)
        sage: ELSV_reader([[4],[2,1,1],[2,1,1],[4]])
        (False, -1)
        sage: ELSV_reader([[2,2],[4],[2,1,1],[2,1,1]])
        (False, -1)
        
    """    
    

    check=0
    if len(profiles)==0 or len(profiles)==1:
        return (False,-1)
    degree=sum(profiles[0]);
    profiles[0].sort();profiles[1].sort();
    b=degree-2;simple_ramifications=[1]*b+[2];
    if profiles[0]==simple_ramifications or profiles[1]==simple_ramifications:
        if profiles[0]!=simple_ramifications:
            for i in range(1,len(profiles)):
                profiles[i].sort();
                if profiles[i]!=simple_ramifications:
                    return (False,-1);
            return (True,profiles[0]);
        if profiles[0]==simple_ramifications:
            m=profiles[0];
            for i in range(1,len(profiles)):
                profiles[i].sort();
                
                if profiles[i]!=simple_ramifications and check==1:
                    return (False,-1)
                if profiles[i]!=simple_ramifications and check==0:
                    check=1;
                    m=profiles[i];
            return (True,m);
    return (False,-1);

def R_ELSV_Reader(profiles):
    r"""
    Given a "old" ramification profile i.e. a list(tuple) of list(tuple) of postive integers, check whether it is of the form: 
    One full ramification and the rest are r ramified (i.e.(r+1,...,1)). And also check whether the domain has genus 0.
    The output is a tuple where the first entry is True/False
    the second entry is the r-Huriwtz number computed by Leigh. If the first entry is false,then the second entry is automatically -1
    
    This is used in the connected recursions to speed up the process.
    Whether these profiles makes sense (i.e. the domain genus is a non negative integer) is checked in another function
    Best see the examples below:

    INPUT::

        - profiles : list of list of integers

    EXAMPLES::

        sage: R_ELSV_Reader([[5],[3,1,1],[3,1,1]])
        (True, 1)
        sage: R_ELSV_Reader([[5],[3,1,1],[3,1,1],[3,1,1]])
        (False, -1)
        sage: R_ELSV_Reader([[5],[3,1,1],[3,1],[3,1,1]])
        (False, -1)
        sage: R_ELSV_Reader([[3,1,1],[5],[3,1,1]])
        (True, 1)
        sage: R_ELSV_Reader([[3,1,1],[5],[5],[3,1,1]])
        (False, -1)
        sage: R_ELSV_Reader([[7],[4,1,1,1],[4,1,1,1]])
        (True, 1)
        sage: R_ELSV_Reader([[7],[7],[4,1,1,1],[4,1,1,1]])
        (False, -1)
        
    """        
    check=0;                
    if len(profiles)==0 or len(profiles)==1:
        return (False,-1,-1);
    degree=sum(profiles[0]);
    if profiles[0]==[degree]:
        profiles[1].sort();
        my_len=len(profiles[1]);
        if profiles[1][0:my_len-1]!=[1]*(my_len-1):
            
            return (False,-1);
        
        r=profiles[1][my_len-1]-1;
        r_ramification=profiles[1];
        
        for i in range(1,len(profiles)):
            profiles[i].sort();
            if profiles[i]!=profiles[1]:
                return (False,-1);
        if (len(profiles)-1)*r==degree-1:
            
            return (True,degree^(len(profiles)-3));
                    
        return (False,-1);
    check=0;
    if profiles[0]!=[degree]:
        my_len=len(profiles[0]);
        profiles[0].sort();
        if profiles[0][0:my_len-1]!=[1]*(my_len-1):
            #print(1);
            return (False,-1);
        r=profiles[0][my_len-1]-1;
        r_ramification=profiles[0];
        if [degree] not in profiles:
            #print(2);
            return (False,-1);
        for i in range(1,len(profiles)):
            profiles[i].sort();
            my_len=len(profiles[i]); 
            if profiles[i]!= profiles[0] and profiles[i]!=[degree]:
                
                return (False,-1);

            if profiles[i]==[degree] and check==1:
                
                return (False,-1);
                    
            if profiles[i]==[degree] and check==0:
                    
                check=1;
                    
        if (len(profiles)-1)*r==degree-1:
                    
            return (True,degree^(len(profiles)-3));
                    
        return (False,-1);
    
    return (False,-1);
    
def branch_k_partition(profiles,k):
    r"""
    Given ramification profiles above one fixed points: i.e. in a form of a list of tuples. This function gives
    the set of ordered k partition of the profiles. Within each subset of the k partition, however, the elements are no longer  ordered
    One should see this as a multiset ordered partition function.
    The first element of each tuple is redundant, but it is kept for conveneince of usage in the main function.
    This is used in the connected recursions function. 
    Best see the examples below:

    INPUT::

        - profiles : list of tuple of integers

    EXAMPLES::

        sage: branch_k_partition([(1,1),(1,1),(1,2),(1,3)],2)
        [[[(1, 1), (1, 1), (1, 2)], [(1, 3)]],
         [[(1, 1), (1, 1), (1, 3)], [(1, 2)]],
         [[(1, 1), (1, 2), (1, 3)], [(1, 1)]],
         [[(1, 1), (1, 1)], [(1, 2), (1, 3)]],
         [[(1, 1), (1, 2)], [(1, 1), (1, 3)]],
         [[(1, 1), (1, 3)], [(1, 1), (1, 2)]],
         [[(1, 2), (1, 3)], [(1, 1), (1, 1)]],
         [[(1, 1)], [(1, 1), (1, 2), (1, 3)]],
         [[(1, 2)], [(1, 1), (1, 1), (1, 3)]],
         [[(1, 3)], [(1, 1), (1, 1), (1, 2)]]]
        sage: branch_k_partition([(1,1),(1,2),(1,3)],3)
        [[[(1, 1)], [(1, 2)], [(1, 3)]],
         [[(1, 1)], [(1, 3)], [(1, 2)]],
         [[(1, 2)], [(1, 1)], [(1, 3)]],
         [[(1, 2)], [(1, 3)], [(1, 1)]],
         [[(1, 3)], [(1, 1)], [(1, 2)]],
         [[(1, 3)], [(1, 2)], [(1, 1)]]]
        sage: branch_k_partition([(1,1),(1,2),(1,3)],2)
        [[[(1, 1), (1, 2)], [(1, 3)]],
         [[(1, 1), (1, 3)], [(1, 2)]],
         [[(1, 2), (1, 3)], [(1, 1)]],
         [[(1, 1)], [(1, 2), (1, 3)]],
         [[(1, 2)], [(1, 1), (1, 3)]],
         [[(1, 3)], [(1, 1), (1, 2)]]]  
        sage: branch_k_partition([(1,2),(1,2),(1,3),(1,3)],2)
        [[[(1, 2), (1, 2), (1, 3)], [(1, 3)]],
         [[(1, 2), (1, 3), (1, 3)], [(1, 2)]],
         [[(1, 2), (1, 2)], [(1, 3), (1, 3)]],
         [[(1, 2), (1, 3)], [(1, 2), (1, 3)]],
         [[(1, 3), (1, 3)], [(1, 2), (1, 2)]],
         [[(1, 2)], [(1, 2), (1, 3), (1, 3)]],
         [[(1, 3)], [(1, 2), (1, 2), (1, 3)]]]
        sage: branch_k_partition([(1,2),(1,2),(1,2)],2)
        [[[(1, 2), (1, 2)], [(1, 2)]], [[(1, 2)], [(1, 2), (1, 2)]]]
        sage: branch_k_partition([(1,2),(1,2),(1,3),(1,3)],5) 
        []
        sage: branch_k_partition([(1,2),(1,3),(1,3),(1,3)],3)
        [[[(1, 2), (1, 3)], [(1, 3)], [(1, 3)]],
         [[(1, 3), (1, 3)], [(1, 2)], [(1, 3)]],
         [[(1, 3), (1, 3)], [(1, 3)], [(1, 2)]],
         [[(1, 2)], [(1, 3), (1, 3)], [(1, 3)]],
         [[(1, 3)], [(1, 2), (1, 3)], [(1, 3)]],
         [[(1, 3)], [(1, 3), (1, 3)], [(1, 2)]],
         [[(1, 2)], [(1, 3)], [(1, 3), (1, 3)]],
         [[(1, 3)], [(1, 2)], [(1, 3), (1, 3)]],
         [[(1, 3)], [(1, 3)], [(1, 2), (1, 3)]]]
         

    """        
    
    profiles.sort();
    Length=len(profiles);
    degree_vector_1=[];
    
    a_degree=profiles[0][1];
    counter=0;
    
    
    
    break_up_list=[];my_list=[];
    for profile in profiles:
        if profile[1]==a_degree:
            counter=counter+1
            my_list.append(profile);
        if profile[1] != a_degree:
            degree_vector_1.append(counter);
            counter=1;
            a_degree=profile[1];
            
            break_up_list.append(my_list);
            my_list=[profile];
    break_up_list.append(my_list);
    degree_vector_1.append(counter);
    
    
    m=len(degree_vector_1);
    
    ops_of_length=OrderedPartitions(Length,k).list();
    
    total_list=[];
    for one_ops_of_length in ops_of_length:
        
        b_list=[];
        dynamic_degrees=[];
        counter=0;
        for b in one_ops_of_length:
            counter=counter+1
            
            partitions_of_b=OrderedPartitions(b+m,m).list();
           
            new_b_list=[];
            new_dynamic_degrees=[];
            
            len_b_list=len(b_list);
            if len_b_list==0:
                for bb in partitions_of_b:
                    admissible=0;
                    new_degrees_vector=[];
                    cc=[x-1 for x in bb];
                    
                    for dd in range(m):
                        if cc[dd]>degree_vector_1[dd]:
                            admissible=-1;
                            break;
                        new_degrees_vector.append(cc[dd]);
                    if admissible==0:
                        new_list=cc;
                        new_b_list.append([new_list]);
                        new_dynamic_degrees.append(new_degrees_vector);
                        
                b_list=new_b_list;
                
                dynamic_degrees=new_dynamic_degrees;

            if len_b_list>0:
               
                for prev in range(len(b_list)):
                    for bb in partitions_of_b:
                        admissibility=0;
                        new_degrees_vector=[];
                        cc=[x-1 for x in bb];
                        for dd in range(m):
                            if dynamic_degrees[prev][dd]+cc[dd]>degree_vector_1[dd]:
                                admissibility=-1;

                                break;
                            new_degrees_vector.append(dynamic_degrees[prev][dd]+cc[dd]);
                        if admissibility==0:
                            
                            new_list=b_list[prev];
                            new_list=new_list+[cc];
                            
 
                            new_b_list.append(new_list);
                            new_dynamic_degrees.append(new_degrees_vector);
                b_list=new_b_list;
                  
                dynamic_degrees=new_dynamic_degrees;
            
        total_list.append(b_list);
    translator=[];
    for x in total_list:
        for one_partition in x:
             
            answer_list=[];
            for ii in range(k):
                new_one_partition=[];
                for jj in range(m):
                    new_one_partition=new_one_partition+break_up_list[jj][0:one_partition[ii][jj]];
                answer_list.append(new_one_partition);
            translator.append(answer_list);
    return translator


def sumup_degrees(profiles):
    r"""
    Given ramification profiles labelled by each branch point: i.e. in a form of a list of tuples. 
    This functions returns the sum of their degrees
    
    Best see the examples below:

    INPUT::

        - profiles : list of tuple of integers

    EXAMPLES::

        sage: sumup_degrees([(1, 1), (1, 1)])
        2
        sage: sumup_degrees([(1, 2), (2,2)])
        4
        
    """        
    degree_sum=0;
    for ii in profiles:
        degree_sum=degree_sum+ii[1];
    return degree_sum;

def degree_coumpter(profiles):
    r"""
    Given ramification profiles labelled by each branch point: i.e. in a form of a list of tuples. 
    and the genus of the target curves and the degree of the map, This function compute the degree of
    profiles.
    Best see the examples below:

    INPUT::

        - profiles : list of tuple of integers
        
    EXAMPLES::

        sage: degree_coumpter([(1,2),(2,2)])
        2
        sage: degree_coumpter([(1,2),(1,3),(2,2),(2,2),(2,1)])
        5
        
    """            
    degree=0;
    position=profiles[0][0]
    for profile in profiles:
        if profile[0]==position:
            degree=degree+profile[1];
        if profile[0]!=position:
            return degree;
    return degree;
    
    


def two_times_domain_genus_computer(profiles,base_genus,degree):
    r"""
    Given ramification profiles labelled by each branch point: i.e. in a form of a list of tuples. 
    and the genus of the target curves and the degree of the map, this function computes two times the
    domain genus of the curve.
    The factor two is merely added for convenience in the big function
    
    
    Best see the examples below:

    INPUT::

        - profiles : list of tuple of integers
        
        - base_genus : nonnegative integer
        
        - degree : positive integer

    EXAMPLES::

        sage: two_times_domain_genus_computer([(1,2),(2,2)],0,2)
        0
        sage: two_times_domain_genus_computer([(1,2),(2,2)],1,2)
        4
        
    """        
            
    ramifications=sumup_degrees(profiles)-len(profiles);
    return (2*base_genus-2)*degree+ramifications+2;
    
    
def breakup_list(profiles):
    r"""
    Given ramification profiles labelled by branch points, i.e. in the form of a tuple of integers,
    this function break up this list of tuples into ramfication profiles above each branch point.
    It returns a length 2 tuple where the first entry is the breaked up list while the second one 
    is the minimum length of partitions among the branch points
    
    INPUT::

        - profiles : list of tuple of integers

    EXAMPLES::

        sage: breakup_list([(1,2),(2,1),(2,1),(3,2)])
        ([[(1, 2)], [(2, 1), (2, 1)], [(3, 2)]], 1)
        sage: breakup_list([(1,3),(1,1),(2,1),(2,1),(2,2),(3,2),(3,2)])
        ([[(1, 3), (1, 1)], [(2, 1), (2, 1), (2, 2)], [(3, 2), (3, 2)]], 2)
        sage: breakup_list([(1,3),(1,1)])
        ([[(1, 3), (1, 1)]], 2)
        sage: breakup_list([(1,3),(1,1),(2,4)])
        ([[(1, 3), (1, 1)], [(2, 4)]], 1)
    """
    position=1;
    counter=0;
    break_up_list=[];my_list=[];
    minimum_length=0;
    #b=len(old_profiles);
    for profile in profiles:
        if profile[0]==1:
            minimum_length=minimum_length+1;
        if profile[0]==position:
            counter=counter+1;
            my_list.append(profile);
        if profile[0] !=position:
            break_up_list.append(my_list);
            position=profile[0];
            if counter<minimum_length:
                minimum_length=counter;
                
            counter=1;
            my_list=[profile];
    if counter<minimum_length:
        minimum_length=counter;
    break_up_list.append(my_list)
    return (break_up_list,minimum_length);
    
    
  
def another_tuple_to_list(profiles):
    r"""
    Given a tuple of tuples of integers, return a list of tuples.
    
    INPUT::
    
        - profiles : a tuple of tuple of integers
        
    EXAMPLES::
    
        sage: another_tuple_to_list(((1,2),(1,3),(2,2),(2,3)))
        [(1, 2), (1, 3), (2, 2), (2, 3)]
    
    """
    my_list=[];
    for profile in profiles:
        my_list.append(profile);
    return my_list;

  
  
  
  
  
@cached_function
def connected_recursion(base_genus,degree,profiles):
    r"""
    Given a list of tuples which are all the ramification profiles labelled by branch points, the degree
    of the target Riemann surfafce, and the degree of the map. This function computes the connected Hurwitz number
    associated with these ramification profiles.
    
    This uses connected-disconnected recursion and the disconnected Hurwitz numbers are computed using burside formula
    
    In the process of recursion if the input profiles is of the form ELSV-type or full ramification R-ELSV type,
    the function will use the corresponding formula to speed up the computation.

    INPUT::
    
        - base_genus : non negative integer
        
        - degree : positve integer

        - profiles : list of tuple of integers
        
    EXAMPLES::

        sage: connected_recursion(0,5,((1,2),(1,2),(1,1),(2,4),(2,1),(3,4),(3,1)))
        2
        sage: connected_recursion(0,6,((1, 3), (1, 3), (2, 3), (2, 1), (2, 1), (2, 1), (3, 3), (3, 1), (3, 1), (3, 1), (4, 3), (4, 1), (4, 1), (4, 1)))
        6
        sage: connected_recursion(0,5,((1, 2), (1, 2), (1, 1), (2, 3), (2, 1), (2, 1), (3, 3), (3, 1), (3, 1), (4, 3), (4, 1), (4, 1)))
        12
        
    """    
    
    profiles=another_tuple_to_list(profiles);
    old_profiles=profile_translator_to_old(profiles);
   
    if R_ELSV_Reader(old_profiles)[0]==True and base_genus==0:
       
        return R_ELSV_Reader(old_profiles)[1];
    
    if ELSV_reader(old_profiles)[0]==True and base_genus==0:
        mu=ELSV_reader(old_profiles)[1];
        
        g=two_times_domain_genus_computer(profiles,base_genus,degree)/2;
        
        return simple_ramification_ELSV(mu,int(g));
    if profiles==[[]] and degree==1:
        return 1;
     

    if degree <=2:
        return connected_hurwitz(base_genus,degree,old_profiles);
    disconnected_hurwitz=disconnected_burnside(base_genus,degree,old_profiles);
    
    for profile in old_profiles:
        if len(profile)==1:
            return disconnected_hurwitz;
    rest=0;
    break_up_list=breakup_list(profiles)[0];
    minimum_length=breakup_list(profiles)[1];

    all_admissible_partitions=[];
    
    for k in range(2,minimum_length+1):

        my_list=[]
        
        for each_branch_point in break_up_list:
            my_list.append(branch_k_partition(each_branch_point,k));
        all_length_k_partitions=itertools.product(*my_list);
        
        all_admissible_k_partitions=[];debug=0;
        for one_possible_partitions in all_length_k_partitions:
            
            ref_degree=0;
            red_flag=0;
            geometric_partition=[];
            for ii in range(k):
                
                geometric_partition_ii=[];
                ref_degree=0;

                for jj in range(len(one_possible_partitions)):
                    
                    if jj==0:                                              
                        ref_degree=sumup_degrees(one_possible_partitions[jj][ii]);
                        geometric_partition_ii=geometric_partition_ii+one_possible_partitions[jj][ii];
                    SUM=sumup_degrees(one_possible_partitions[jj][ii]);
                    if jj>0 and ref_degree==SUM:
                        geometric_partition_ii=geometric_partition_ii+one_possible_partitions[jj][ii];
                    if jj>0 and ref_degree!=SUM:
                        geometric_partition_ii=[];
                        red_flag=-1;
                        break;
                        
                if red_flag==-1:
                    break;
                if red_flag==0:
                    #two_times_domain_genus=0;
                    two_times_domain_genus=two_times_domain_genus_computer(geometric_partition_ii,base_genus,ref_degree);
                    if two_times_domain_genus<0 or two_times_domain_genus%2==1:
                        
                        
                        geometric_partition_ii=[];
                        red_flag=-1;
                        break;
                if red_flag==0:
                    
                    geometric_partition.append(geometric_partition_ii);
            if red_flag==-1:
                continue;
            if red_flag==0:
                if geometric_partition!=[]:
                    all_admissible_k_partitions.append(geometric_partition);
            
        all_admissible_partitions.append(all_admissible_k_partitions);
    result_list_1=[];
    result_list_2=[];
    
    for k in range(2,minimum_length+1):
        for one_partition in all_admissible_partitions[k-2]:
            product=1;
            for profiles_of_one_component in one_partition:
                old_profiles_of_one_component=profile_translator_to_old(profiles_of_one_component);
                
                degree=sum(old_profiles_of_one_component[0]);
                
                hurwitz_of_this_component=connected_recursion(base_genus,degree,tuple(profiles_of_one_component));
                    
                product=product*hurwitz_of_this_component;
            rest=rest+1/factorial(k)*product;
    
    return disconnected_hurwitz-rest;


def connected_hurwitz_recursion(base_genus,degree,profiles):    
    r"""
    Given a list of lists of integers, i.e. the ramfication profiles,the degree
    of the target Riemann surfafce, and the degree of the map. This function computes the connected Hurwitz number
    associated with these ramification profiles.
    
    This uses connected-disconnected recursion and the disconnected Hurwitz numbers are computed using burside formula
    
    In the process of recursion if the input profiles is of the form ELSV-type or full ramification R-ELSV type,
    the function will use the corresponding formula to speed up the computation.

    INPUT::
    
        - base_genus : non negative integer
        
        - degree : positve integer

        - profiles : list of list of integers
        
    EXAMPLES::

        sage: connected_hurwitz_recursion(0,5,[[2,2,1],[4,1],[4,1]])
        2
        sage: connected_hurwitz_recursion(0,6,[[3,3],[3,1,1,1],[3,1,1,1],[3,1,1,1]])
        6
        sage: connected_hurwitz_recursion(0,5,[[2,2,1],[3,1,1],[3,1,1],[3,1,1]])
        12
        sage: connected_hurwitz_recursion(1,4,[[3,1]])
        9
        sage: connected_hurwitz_recursion(1,4,[[3,1],[3,1]])
        135
        sage: connected_hurwitz_recursion(1,4,[[2,2],[3,1]])
        36
        sage: connected_hurwitz_recursion(1,3,[[2,1],[2,1],[2,1],[2,1]])
        160
        sage: connected_hurwitz_recursion(2,3,[[2,1],[2,1],[2,1],[2,1]])
        5824
        sage: connected_hurwitz_recursion(0,4,[[2,2],[3,1],[3,1],[2,2]])
        3
        sage: connected_hurwitz_recursion(0,5,[[2,2,1]]+[[2,1,1,1]]*6)
        1440
        sage: connected_hurwitz_recursion(2,2,[[]])
        15/2
     
    """    
    new_profiles=tuple(profile_translator_to_new(profiles));
    return connected_recursion(base_genus,degree,new_profiles);

    