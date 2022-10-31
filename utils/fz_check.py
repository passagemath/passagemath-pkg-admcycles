r"""
Python script to check consistency of FZ relations.

Usage: sage fz_check.py [--gmin=GMIN] [--gmax=GMAX] [--nmin=NMIN] [--nmax=NMAX] [--rmin=RMIN] [--rmax=RMAX] [--moduli=MODULI] [--maxmem=MAXMEM] [--maxtime=MAXTIME]
"""
import sys
import argparse
import subprocess
from admcycles.moduli import get_moduli, socle_degree


parser = argparse.ArgumentParser(prog = 'fz_check', description = 'checking FZ relations')
parser.add_argument('--gmin', type=int, default=0)
parser.add_argument('--gmax', type=int, default=100)
parser.add_argument('--nmin', type=int, default=0)
parser.add_argument('--nmax', type=int, default=100)
parser.add_argument('--rmin', type=int, default=1)
parser.add_argument('--rmax', type=int, default=100)
parser.add_argument('--moduli', type=str, default='st')
parser.add_argument('--maxmem', type=int, default=4000)
parser.add_argument('--maxtime', type=int, default=60)
parser.add_argument('-v', '--verbose', action='store_true')

args = parser.parse_args()

print("FZ check with gmin={} gmax={} nmin={} nmax={} rmin={} rmax={} moduli={} maxmem={} maxtime={}".format(args.gmin, args.gmax, args.nmin, args.nmax, args.rmin, args.rmax, args.moduli, args.maxmem, args.maxtime))


def product_le(gnr1, gnr2):
    g1, n1, r1 = gnr1
    g2, n2, r2 = gnr2
    return g1 <= g2 and n1 <= n2 and r1 <= r2


moduli = get_moduli(args.moduli, DRpy=True)
limits = []  # (g, n, r) that hit memory limits
for g in range(args.gmin, args.gmax + 1):
    if any(product_le((gg, nn, rr), (g, args.nmin, args.rmin)) for gg, nn, rr in limits):
        break
    if g == 0:
        nmin = max(args.nmin, 3)
    elif g == 1:
        nmin = max(args.nmin, 1)
    else:
        nmin = args.nmin
    for n in range(nmin, args.nmax + 1):
        if any(product_le((gg, nn, rr), (g, n, args.rmin)) for gg, nn, rr in limits):
            break
        for r in range(args.rmin, min(args.rmax, socle_degree(g, n, moduli)) + 1):
            if any(product_le((gg, nn, rr), (g, n, r)) for gg, nn, rr in limits):
                # already failed with smaller parameters
                break
            
            print("g={} n={} r={}".format(g, n, r), end=' ')
            sys.stdout.flush()

            sp = subprocess.run(["sage", "-python", "fz_check_once.py", str(g), str(n), str(r), str(moduli), str(args.maxmem), str(args.maxtime), str(int(args.verbose))], capture_output=True, text=True)

            if sp.returncode == 0:
                print("Success")
                sys.stdout.flush()
            elif sp.returncode == 1:
                print("Failed")
                print(sp.stdout)
                print(sp.stderr)
                sys.stdout.flush()
                continue
            else:
                # something went wrong
                print("Overflow or overtime (ret code = {})".format(sp.returncode))
                limits.append((g, n, r))
                break
