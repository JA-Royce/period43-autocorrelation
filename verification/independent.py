"""Exact audit of the period-43 data. Python standard library only.
No imports from Lean, the short proof, the packing code or the search.
"""
from collections import Counter
from math import isqrt
from pathlib import Path
from operator import mul
import argparse
import json

N, P, Q, LIMIT = 43, 947, 211, 1 << 21
DIR = Path(__file__).resolve().parents[1] / 'certificates'
D = {i + 5*j for i in range(-1, 2) for j in range(-2, 3)}
ROOTS = [pow(22, pow(3, i, N), P) for i in range(42)]
FT = [[pow(t, j, P) for j in range(N)] for t in ROOTS]
WEIGHTS = [pow(26, j, Q) for j in range(21)]

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def dot(x, y):
    return sum(map(mul, x, y))

def score(w):
    return sum(-v if w & (1 << j) else v for j, v in enumerate(WEIGHTS)) % Q

def orbit(w):
    # Rotate a 42-bit word consisting of a word and its complement.
    bits = w + ((LIMIT-1-w) << 21)
    extended = bits + (bits << 42)
    return {(extended >> j) & (LIMIT-1) for j in range(42)}

def check_solution(x, mask):
    require(len(x) == N and sum(x) == 1, 'length or mass')
    xx = x + x
    for t in range(N):
        require(dot(x, xx[t:t+N]) == P*(t == 0)-22, f'autocorrelation {mask} at {t}')
    actual = 0
    for i in range(21):
        lhs, rhs = (dot(x, FT[j]) % P == 0 for j in [i, i+21])
        require(lhs != rhs, 'not exactly one zero')
        actual += int(rhs) << i
    require(actual == mask, 'incorrect mask')
    return [i for i, a in enumerate(x) if a not in D]

def determinant(rows):
    # Fraction-free elimination. Verify every purported exact division.
    b, sign, prev = [r.copy() for r in rows], 1, 1
    for j in range(len(b)-1):
        k = next(i for i in range(j, len(b)) if b[i][j])
        if k != j:
            b[k], b[j] = b[j], b[k]
            sign = -sign
        v = b[j][j]
        for i in range(j+1, len(b)):
            for k in range(j+1, len(b)):
                b[i][k], rem = divmod(b[i][k]*v - b[i][j]*b[j][k], prev)
                require(rem == 0, 'nonexact determinant step')
        prev = v
    return sign*b[-1][-1]

def check_basis(d):
    for p in (43, 211, 947):
        require(all(p % j for j in range(2, isqrt(p)+1)), 'not prime')
    require(len(set(ROOTS)) == 42 and all(t != 1 and pow(t, N, P) == 1 for t in ROOTS),
            'invalid root table')
    require(all(ROOTS[i]*ROOTS[i+21] % P == 1 for i in range(21)), 'pairing')
    f, g, m = [list(map(int, r.split(','))) for r in (d/'basis.csv').read_text().splitlines()]
    check_solution(f, 1174)
    check_solution(g, 1356)
    m.append(0)
    require(len(m) == N and all(dot(m, u) % P == 0 for u in FT[:21]), 'zero-mask witness')
    tr = N*dot(m,m) - sum(m)**2
    require((sum(m),dot(m,m),tr) == (-402,11114,334*P), 'trace calculation')
    require(334 < (sum(m)%N)*(-sum(m)%N) == 420, 'trace gap')
    a, c = 1174, 1356
    require(score(0) == 59 and score(a) == score(c) == 0 and pow(26,21,Q)==210, 'seeds')
    b = a
    rows = []
    for i in range(21):
        b = ((2*b) % LIMIT + (1 - (b >> 20))) if i < 20 else c
        require(score(b)==0, 'seed orbit')
        rows.append([((b>>j)&1)-((a>>j)&1) for j in range(21)])
    require(determinant(rows) == -211, 'lattice determinant')
    return f, g, m[:-1]

def raw(w, tag, u):
    require(0 <= w < LIMIT and len(u) == 42 and tag in (1,2), 'record shape')
    v = u + [0]
    for j in range(21):
        require(dot(v, FT[j+21*((w >> j)&1)]) % P == 0, f'root {j} of {w}')
    tr = N*dot(v,v) - sum(v)**2
    r = sum(v) % N
    require(tr > 0 and tr % P == 0, 'trace divisibility')
    if tag == 1:
        require(tr < P*r*(N-r), 'failed exclusion inequality')
    else:
        require(tr == P*42 and r in (1,42), 'positive trace or residue')
        if r == 42:
            v = [-t for t in v]
    y = [t-sum(v)//N for t in v]
    if tag == 1:
        require(dot(y,y)+22*sum(y)**2 < P*sum(y), 'transfer inequality')
    else:
        check_solution(y, w)
    require((score(w)==0) == (tag==2), 'criterion disagrees with witness')
    return y

def table_row(row):
    s, size, outside, vector = row.split('\t')
    w, x = int(s), list(map(int, vector.split(',')))
    bad = check_solution(x, w)
    orb = orbit(w)
    require(min(orb)==w and len(orb)==int(size), 'orbit metadata')
    require(len(bad)==int(outside), 'outside count')
    return w, x, bad

def claim(used, orb):
    for j in orb:
        require(used[j] == 0, 'overlapping or duplicate orbit')
        used[j] = 1

def complete(used):
    require(len(used)==LIMIT and all(used), 'missing direction')

def packed(line, w, y):
    require(len(line)==93 and line[-1:] == b'\n', 'record width')
    z = bytes.fromhex(line[:-1].decode('ascii'))
    require(int.from_bytes(z[:3], 'big')==w and [i-128 for i in z[3:]]==y, 'packed data')

def negative(d, seed):
    f, _, m = seed
    cases = []
    def fails(name, func, *args):
        try:
            func(*args)
        except ValueError as e:
            cases.append([name, str(e)])
            return
        raise RuntimeError(f'accepted a corrupted test: {name}')
    fails('single entry', check_solution, [-f[0]]+f[1:],1174)
    fails('mass preserved', check_solution, [f[0]+1,f[1]-1]+f[2:],1174)
    fails('false direction', check_solution,f,1175)
    fails('false tag',raw,0,2,m)
    fails('bad exclusion',raw,0,1,[m[0]+1]+m[1:])
    fails('wrong length',raw,0,1,m[:-1])
    filled = bytearray([1])*LIMIT
    fails('duplicate class',claim,filled,orbit(0))
    for i in orbit(0):
        filled[i] = 0
    fails('deleted class',complete,filled)
    r = (d/'period43.tsv').read_text().splitlines()[1].split('\t')
    for j in [1,2]:
        t = r.copy()
        t[j] = str(int(t[j])+1)
        fails(f'table column {j}',table_row,'\t'.join(t))
    with (d/'lean-witnesses.hex').open('rb') as h:
        line = h.readline()
    y = raw(0,1,m)
    packed(line,0,y)
    fails('packed byte',packed,line[:6]+(b'ff' if line[6:8]!=b'ff' else b'00')+line[8:],0,y)
    return cases

def run(d):
    seeds = check_basis(d)
    tests = negative(d,seeds)
    used, records, yes = bytearray(LIMIT), {}, {}
    hist = Counter()
    for name in ['extra_zero'] + ['zero'+str(i) for i in range(4)]:
        with (d/(name+'.txt')).open(encoding='ascii') as h:
            for line in h:
                w, tag, *v = map(int, line.split())
                y = raw(w,tag,v)
                orb = orbit(w)
                require(w==min(orb), 'noncanonical representative')
                claim(used,orb)
                records[w] = y
                hist[(tag,len(orb))] += 1
                if tag == 2:
                    yes[w] = y
    complete(used)
    require(len(records)==49940 and len(yes)==244, 'class totals')
    with (d/'lean-witnesses.hex').open('rb') as h:
        for w in sorted(records):
            packed(h.readline(),w,records[w])
        require(h.read()==b'', 'trailing bytes')
    hits, bad_hist, sharp = set(), Counter(), []
    table = (d/'period43.tsv').read_text(encoding='ascii').splitlines()
    require(table[0].split()==['mask','unit_orbit_size','forbidden_entries','x0_to_x42'], 'header')
    for row in table[1:]:
        w, x, bad = table_row(row)
        require(yes.pop(w,None)==x, 'table/positive mismatch or duplicate')
        bad_hist[len(bad)] += 1
        if len(bad) <= 7:
            sharp.append([w,bad])
        # Expand by actual nonzero dilations, independently of the mask orbit code.
        expanded = set()
        for a in range(1,N):
            z = [x[a*i%N] for i in range(N)]
            m = sum((int(dot(z,FT[j+21])%P==0)<<j) for j in range(21))
            check_solution(z,m)
            expanded.add(m)
        require(expanded == orbit(w) and not hits.intersection(expanded), 'dilations')
        hits.update(expanded)
    require(not yes and sharp == [[81284,[0,4,5,25,28,34,36]]], 'table exhaustion or sharp case')
    # Walk the whole cube in reflected Gray order. Exactly one weight changes at a step.
    h = sum(WEIGHTS)
    for i in range(LIMIT):
        w = i^(i>>1)
        if i:
            j = (i & -i).bit_length()-1
            h += (-2 if w & (1<<j) else 2)*WEIGHTS[j]
        require((h%Q==0) == (w in hits), 'cube discrepancy')
    require(len(hits)==9920, 'translation total')
    return dict(result='PASS', determinant=-211, trace_ratio=334, trace_floor=420,
                directions=sum(used), representatives=len(records), excluded=len(records)-244,
                by_tag_and_orbit_size=[[k,l,v] for (k,l),v in sorted(hist.items())],
                positive_dilations_checked=244*42, translation_classes=len(hits),
                ordered=len(hits)*N, affine=len(table)-1, sharp=sharp,
                outside_histogram=sorted(bad_hist.items()), rejection_tests=tests)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory',type=Path,nargs='?',default=DIR)
    print(json.dumps(run(parser.parse_args().directory),indent=2))
