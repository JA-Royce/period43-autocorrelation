"""Optional rediscovery of short vectors. No such run is required for verification.
Use an empty output location. No search fallback is interpreted as an exclusion.
"""
from pathlib import Path
from subprocess import run
import argparse
import os
import sys

repo = Path(__file__).resolve().parents[1]
ap = argparse.ArgumentParser()
ap.add_argument('output', type=Path)
ap.add_argument('--full',action='store_true',help='Run four bounded batches, instead of 16 long orbits')
args = ap.parse_args()
d = args.output.resolve()
d.mkdir(parents=True,exist_ok=False)
for tool in ['zero','other']:
    run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-ffp-contract=off',
         str(repo/'generation'/(tool+'.cpp')),'-o',str(d/tool)],check=True)
limit = 1 << 21
seen = bytearray(limit)
count = [0,0]
with (d/'long.txt').open('w') as f, (d/'short.txt').open('w') as g:
    for out in [f,g]:
        print('mask orbit_size',file=out)
    for m in range(limit):
        if seen[m]:
            continue
        a, k = m, 0
        while not seen[a]:
            seen[a] = 1
            a = ((a << 1) % limit) + 1 - (a >> 20)
            k += 1
        if a!=m:
            raise RuntimeError('broken cycle')
        print(m,k,file=f if k==42 else g)
        count[int(k!=42)] += 1
if count != [49929,11]:
    raise RuntimeError(count)
run([str(d/'other'),str(d/'short.txt'),str(d/'extra_zero.txt')],check=True)
stop = 49929 if args.full else 16
for i, start in enumerate(range(0,stop,12500)):
    run([str(d/'zero'),str(d/'long.txt'),str(start),str(min(stop,start+12500)),
         '1','1',str(d/f'zero{i}.txt')],check=True)
if args.full:
    run([sys.executable,'-B',str(repo/'generation'/'export.py'),str(d)],check=True)
    run([sys.executable,'-B',str(repo/'verification'/'independent.py'),str(d)],check=True)
else:
    print('Small discovery run only. No completeness inference.')
