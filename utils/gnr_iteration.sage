import subprocess
from admcycles import *
from admcycles.moduli import socle_degree, get_moduli

def dummy(g,n,r,moduli,maxmem):
    sp = subprocess.run(["sage", "gnr_execution.sage", repr(g), repr(n), repr(r), repr(moduli), repr(maxmem)], capture_output=True, text=True)
    if sp.returncode != 0:
        return 'failed' 
    return sp.stdout.strip()

def FZ_methods_check(gmax, nmax, rmax, moduli, maxmem=4000, gmin=0, nmin=0, rmin=0):
    r"""
    Run through tuples (g,n,r) up to given maxima (gmax, nmax, rmax) and
    verify that both methods of producing FZ relations give the same
    output (for specified moduli = 'st', 'ct', ...).
    Use up to maxmem MB RAM, where the computation for a given tuple (g, n, r)
    is aborted if this limit is surpassed.
    
    Requires the file ``gnr_execution.sage`` to be in the same folder.
    
    EXAMPLES::
    
        sage: load("gnr_iteration.sage") # not tested
        sage: L = FZ_methods_check(10,6,10,'ct') # not tested
        0 3 0 True
        0 4 0 True
        0 4 1 True
        0 5 0 True
        0 5 1 True
        0 5 2 True
        0 6 0 True
        0 6 1 True    
        ...
    """
    L = []
    try:
        for g in range(gmin, gmax+1):
            rbreak = rmax+1
            for n in range(nmin, nmax+1):
                for r in range(rmin, rmax+1):
                    if 2*g-2+n<=0 or r>socle_degree(g,n,get_moduli(moduli)):
                        continue
                    if r>=rbreak:
                        break
                    result = dummy(g,n,r,get_moduli(moduli, DRpy=True),maxmem)
                    print(g,n,r,result)
                    if result != 'failed':
                        L.append((g,n,r,result))
                    else:
                        rbreak = r
                        break
    except KeyboardInterrupt:
        return L
    return L

"""
import stopit
from time import sleep
@stopit.signal_timeoutable(default='failed')
def dummy2(g,n,r,moduli):
    for i in range(2*g+n+3*r):
        print(i)
        sleep(1)
    return 2*g+n+3*r

@stopit.signal_timeoutable(default='failed')
def dummy(g,n,r,moduli):
    return FZ_methods_sanity_check(g,n,r,moduli)
"""