import itertools
def connected_hurwitz(target_g,degree,profiles):
    final_results = [];
    #How to deal with empty profiles? The lists of
    big_counter = 0;#This will count the number of monodromies
    #The profiles should look like a list of lists with each list in the non-ascending order
    #degree gives a Sdegree symmetric group
    #we need to generate all the permutation of a certain type in Symmetric_degree
    G = SymmetricGroup(degree);
    all_relevant_permutations=[];
    all_relevant_permutations_lengths=[];#A stupid thing to facilitate verification
    branch_number = len(profiles);
    identity = G([]);
    list_of_first_2g_generators=[];
    list_of_the_rest_of_the_generators=[];
    for each_profile in profiles:
        counter=0;
        #partition_length = len(profile);
        monodromy_class = [];
        for ramification_degree in each_profile:
            if ramification_degree < 1:
               print("You are entering nonsense! Ramification degree cannot be smaller than 1");

            if ramification_degree == 1:
                break;

#Create an artificial element corrpesbonding to the ramification profile
#For example: [2,1,1,...,1] will give [(12)]; [3,2,1] will give [(123),(45)]
            mylist = range(ramification_degree);
            monodromy = tuple([x+1+counter for x in mylist]);
            
            counter = counter+ramification_degree;
            monodromy_class.append(monodromy);
            
        g = G(monodromy_class);
        C = G.conjugacy_class(g);
        
#all relevant permutations will be a list of all elements in a conjugacy classes   
        all_relevant_permutations.append(C);
#an auxiliary lists which will record the size of each class to help loop through later on
        all_relevant_permutations_lengths.append(list(range(len(C))));

    list_of_the_rest_of_the_generators = list(itertools.product(*all_relevant_permutations_lengths));
 #Product of lists each with length of the number of elements in the conjugacy class of a ramification type
    if target_g>0:
        list_of_first_2g_generators = list(itertools.product(range(factorial(degree)),repeat=2*target_g));
 #2*g product of Sd which correspoonds to a1 b1;...;ai, bi;...;ag,bg
#The loop starts hier:
        for one_possible_combination_of_generators in list_of_first_2g_generators:
#Have to store all group elements to check the transitivity of action                                               #Group product will be [a1,b1]...[ag,bg]rho_1...rho_n
            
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
#A stupid situation may happen that: 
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
    
    return big_counter/factorial(degree),final_results
    #list_of_the_punctured_loops = list(itertools.product(list(range(,repeat=2*target_g)));
    #generate one element in the conjugacy class
#

    
    
    
def monodromy_generator(each_profile):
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

#Create an artificial element corrpesbonding to the ramification profile
#For example: [2,1,1,...,1] will give [(12)]; [3,2,1] will give [(123),(45)]
        mylist = range(ramification_degree);
        monodromy = tuple([x+1+counter for x in mylist]);
            
        counter = counter+ramification_degree;
        prev_ramification = ramification_degree;
        monodromy_class.append(monodromy);
    return monodromy_class;
    
    
    
    
    
def possibly_disconnected_hurwitz(target_g,degree,profiles):
    final_results = [];
    #How to deal with empty profiles? The lists of
    big_counter = 0;#This will count the number of monodromies
    #The profiles should look like a list of lists with each list in the non-ascending order
    #degree gives a Sdegree symmetric group
    #we need to generate all the permutation of a certain type in Symmetric_degree
    G = SymmetricGroup(degree);
    all_relevant_permutations=[];
    all_relevant_permutations_lengths=[];#A stupid thing to facilitate verification
    branch_number = len(profiles);
    identity = G([]);
    list_of_first_2g_generators=[];
    list_of_the_rest_of_the_generators=[];
    for each_profile in profiles:
        counter=0;
        #partition_length = len(profile);
        monodromy_class = [];
        for ramification_degree in each_profile:
            if ramification_degree < 1:
               print("You are entering nonsense! Ramification degree cannot be smaller than 1");

            if ramification_degree == 1:
                break;

#Create an artificial element corrpesbonding to the ramification profile
#For example: [2,1,1,...,1] will give [(12)]; [3,2,1] will give [(123),(45)]
            mylist = range(ramification_degree);
            monodromy = tuple([x+1+counter for x in mylist]);
            
            counter = counter+ramification_degree;
            monodromy_class.append(monodromy);
            
        g = G(monodromy_class);
        C = G.conjugacy_class(g);
        
#all relevant permutations will be a list of all elements in a conjugacy classes   
        all_relevant_permutations.append(C);
#an auxiliary lists which will record the size of each class to help loop through later on
        all_relevant_permutations_lengths.append(list(range(len(C))));

    list_of_the_rest_of_the_generators = list(itertools.product(*all_relevant_permutations_lengths));
 #Product of lists each with length of the number of elements in the conjugacy class of a ramification type
    if target_g>0:
        list_of_first_2g_generators = list(itertools.product(range(factorial(degree)),repeat=2*target_g));
 #2*g product of Sd which correspoonds to a1 b1;...;ai, bi;...;ag,bg
#The loop starts hier:
        for one_possible_combination_of_generators in list_of_first_2g_generators:
#Have to store all group elements to check the transitivity of action                                               #Group product will be [a1,b1]...[ag,bg]rho_1...rho_n
            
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
                group_elements = [];
                for j in range(branch_number):
                    rho_j = all_relevant_permutations[j][one_possible_combination_of_punctured_loops[j]];
                    group_product_2 = group_product_2*rho_j;
                    group_elements_2.append((rho_j));
                group_product = group_product_1*group_product_2;
                group_product_2=identity;
                group_elements=group_elements_1+group_elements_2;
                group_elements_2=[];
                if group_product == identity:
#A stupid situation may happen that: 
                    G_sub = PermutationGroup(group_elements);
                    
                    big_counter=big_counter+1;
                    #final_results.append(group_elements);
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

                    
                        
                    big_counter=big_counter+1;
                    #final_results.append(group_elements);
    hurwitz_number =  big_counter/factorial(degree);
    
    return big_counter/factorial(degree)#,final_results
    #list_of_the_punctured_loops = list(itertools.product(list(range(,repeat=2*target_g)));
    #generate one element in the conjugacy class

import itertools
def monodromy_representation_hurwitz(target_g,degree,profiles,connected=True):
    final_results = [];
    #How to deal with empty profiles? The lists of
    big_counter = 0;#This will count the number of monodromies
    #The profiles should look like a list of lists with each list in the non-ascending order
    #degree gives a Sdegree symmetric group
    #we need to generate all the permutation of a certain type in Symmetric_degree
    G = SymmetricGroup(degree);
    all_relevant_permutations=[];
    all_relevant_permutations_lengths=[];#A stupid thing to facilitate verification
    branch_number = len(profiles);
    identity = G([]);
    list_of_first_2g_generators=[];
    list_of_the_rest_of_the_generators=[];
    for each_profile in profiles:
        counter=0;
        #partition_length = len(profile);
        monodromy_class = monodromy_generator(each_profile);


        g = G(monodromy_class);
        C = G.conjugacy_class(g);

#all relevant permutations will be a list of all elements in a conjugacy classes   
        all_relevant_permutations.append(C);
#an auxiliary lists which will record the size of each class to help loop through later on
        all_relevant_permutations_lengths.append(list(range(len(C))));

    list_of_the_rest_of_the_generators = list(itertools.product(*all_relevant_permutations_lengths));
 #Product of lists each with length of the number of elements in the conjugacy class of a ramification type
    list_of_first_2g_generators = list(itertools.product(range(factorial(degree)),repeat=2*target_g));
 #2*g product of Sd which correspoonds to a1 b1;...;ai, bi;...;ag,bg
#The loop starts hier:
    for one_possible_combination_of_generators in list_of_first_2g_generators:
#Have to store all group elements to check the transitivity of action                                               #Group product will be [a1,b1]...[ag,bg]rho_1...rho_n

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
#A stupid situation may happen that: 
                G_sub = PermutationGroup(group_elements);
                if connected == False:
                    big_counter = big_counter+1;
                    final_results.append(group_elements);
                if connected == True and G_sub.is_transitive([1..degree]) == True:
                    big_counter=big_counter+1;
                    final_results.append(group_elements);

    hurwitz_number =  big_counter/factorial(degree);
    
    return big_counter/factorial(degree),final_results
    #list_of_the_punctured_loops = list(itertools.product(list(range(,repeat=2*target_g)));
    #generate one element in the conjugacy class
def disconnected_recursion(genus,degree,profiles):

    #print(profiles);
    #genus means the genus of the target
    if len(profiles)<=3 and genus == 0:
        #print("hit!");
        return possibly_disconnected_hurwitz(0,degree,profiles);
    G = SymmetricGroup(degree);
    partitions = Partitions(degree).list();
    L=len(profiles);
    if genus == 0:
        
        break_pt = int(L/2)
        final_counter = 0;
        first_profiles = profiles[0:break_pt];
        
        second_profiles = profiles[break_pt:];
        
        result = 0;
        for single_partition in partitions:
            x=G(monodromy_generator(single_partition));
            conjugacy_size = len(list(G.centralizer(x)));
            a=first_profiles;
            new_first_profiles = first_profiles+[single_partition];
            new_second_profiles = second_profiles+[single_partition];
            result = result + conjugacy_size*disconnected_recursion(genus,degree,new_first_profiles)*disconnected_recursion(genus,degree,new_second_profiles);
        return result;
    
    if genus > 0:
        result = 0;
        for single_partition in partitions:
            l=len(single_partition);
            x=G(monodromy_generator(single_partition));
            conjugacy_size = len(list(G.centralizer(x)));
            new_profiles = profiles+[single_partition]+[single_partition];
            result = result + conjugacy_size*disconnected_recursion(genus-1,degree,new_profiles);
     
        return result;
