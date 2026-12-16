"""Compact independent verification of the modulo 211 criterion, with standard Python.
The only input needed to derive the rule and count the solutions is basis.csv.
Pass period43.tsv as a second argument to verify every affine representative too.
"""
import sys,math,json
from pathlib import Path
from fractions import Fraction
from collections import Counter
if not __debug__:raise RuntimeError('keep assertions')
def prime(p):
    return p>1 and all(p%l for l in range(2,1+math.isqrt(p)))
assert all(prime(p) for p in (43,211,947))
assert pow(22,43,947)==1 and 22!=1
assert len({pow(3,k,43) for k in range(42)})==42 and pow(3,21,43)==42
def paf(f):
    return [sum(f[j]*f[(j+i)%43] for j in range(43)) for i in range(43)]
def pattern(f):
    b=[]
    for i in range(21):
        g=pow(22,pow(3,i,43),947)
        r,s=[sum(t*pow(g,a*j,947) for j,t in enumerate(f))%947 for a in (1,-1)]
        assert (r==0)!=(s==0)
        b.append(int(s==0))
    return b
def integer(v):return sum(x<<i for i,x in enumerate(v))
def shift(b):return [1-b[-1]]+b[:-1]
def det(M):
    b=[[Fraction(q) for q in r] for r in M]
    d=1
    for k in range(len(b)):
        u=next(i for i in range(k,len(b)) if b[i][k])
        if u!=k:b[k],b[u]=b[u],b[k];d=-d
        d*=b[k][k]
        for i in range(k+1,len(b)):
            q=b[i][k]/b[k][k]
            b[i]=[x-y*q for x,y in zip(b[i],b[k])]
    assert d.denominator==1
    return int(d)
def full(f):
    assert len(f)==43 and sum(f)==1 and paf(f)==[925]+[-22]*42
    return pattern(f)
def h(b):return sum((1-2*x)*pow(26,i,211) for i,x in enumerate(b))%211
def main(path,tsv=None):
    f,g,m=[[int(x) for x in line.split(',')] for line in path.read_text().splitlines()]
    a,b=full(f),full(g)
    assert len(m)==42 and not any(pattern(m))
    v=a;M=[]
    for _ in range(20):
        v=shift(v);assert h(v)==0
        M.append([i-j for i,j in zip(v,a)])
    M.append([i-j for i,j in zip(b,a)])
    determinant=det(M)
    assert abs(determinant)==211 and h(a)==h(b)==0 and h([0]*21)!=0
    assert pow(26,21,211)==210
    t=sum((u-w)**2 for i,u in enumerate(m+[0]) for w in (m+[0])[:i])
    s=sum(m)%43;assert 0<t<947*s*(43-s) and t%947==0
    counts=[1]+[0]*210
    for i in range(21):
        r=pow(26,i,211)
        counts=[counts[(j+r)%211]+counts[(j-r)%211] for j in range(211)]
    assert sum(counts)==1<<21
    out=dict(starting_masks=[integer(a),integer(b)],det=determinant,zero_mask_residue=h([0]*21),
             witness_trace=t//947,required=s*(43-s),translation_classes=counts[0],ordered=43*counts[0])
    if tsv:
        alpha={0,1,4,5,6,9,10,11}
        rows={};dims=Counter();freq=Counter();total=0
        for row in tsv.read_text().splitlines()[1:]:
            z,d,n,ys=row.split('\t')
            y=list(map(int,ys.split(',')));w=full(y)
            assert h(w)==0 and int(z)==integer(w)
            orb=set()
            for j in range(42):
                orb.add(integer(w));w=shift(w)
            assert min(orb)==int(z) and int(d)==len(orb) and min(orb) not in rows
            assert sum(abs(t) not in alpha for t in y)==int(n)
            rows[min(orb)]=y;freq[int(n)]+=1;dims[len(orb)]+=1;total+=len(orb)
        assert total==counts[0]
        out.update(affine_classes=len(rows),orbit_sizes=sorted(dims.items()),min_outside=min(freq),alphabet_classes=freq[0])
    print(json.dumps(out))
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
