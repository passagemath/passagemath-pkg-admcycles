import sys
import resource
from admcycles.DR import FZ_methods_sanity_check

g = int(sys.argv[1])
n = int(sys.argv[2])
r = int(sys.argv[3])
moduli = int(sys.argv[4])
maxmem = int(sys.argv[5])

MAX_VIRTUAL_MEMORY = maxmem * 1024 * 1024 # maxmem MB
resource.setrlimit(resource.RLIMIT_AS, (MAX_VIRTUAL_MEMORY, resource.RLIM_INFINITY))

print(FZ_methods_sanity_check(g,r,n,moduli))