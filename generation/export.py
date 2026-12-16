"""Recreate the publication inputs from five raw files in a new directory."""
from pathlib import Path
import sys
repo = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo/'verification'))
from pack import collect
d = Path(sys.argv[1])
packed = collect(d)
with (d/'lean-witnesses.hex').open('xb') as f:
    f.write(packed)
data = {}
for line in packed.splitlines():
    row = bytes.fromhex(line.decode())
    w = int.from_bytes(row[:3],'big')
    y = [c-128 for c in row[3:]]
    if sum(y)==1 and sum(c*c for c in y)==925:
        data[w] = y
with (d/'period43.tsv').open('x',encoding='ascii',newline='\n') as out:
    print('mask','unit_orbit_size','forbidden_entries','x0_to_x42',sep='\t',file=out)
    for w,x in sorted(data.items()):
        n, v = 0, w
        while True:
            n += 1
            v = v//2+(1-v%2)*1048576
            if v==w:
                break
        bad = sum(abs(t) not in (0,1,4,5,6,9,10,11) for t in x)
        print(w,n,bad,','.join(map(str,x)),sep='\t',file=out)
with (d/'zero0.txt').open() as f:
    m,tag,*u = map(int,f.readline().split())
if (m,tag)!=(0,1):
    raise ValueError('first record')
with (d/'basis.csv').open('x',encoding='ascii',newline='\n') as out:
    for row in [data[1174],data[1356],u]:
        print(*row,sep=',',file=out)
