"""Check the typeset arrays and the orbit table against the actual data."""
from collections import Counter
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
cert = root/'certificates'
paper = root/'paper'
vectors = [list(map(int, r.split(','))) for r in (cert/'basis.csv').read_text().splitlines()]
vectors[2].append(0)
hist = Counter()
for line in (cert/'period43.tsv').read_text().splitlines()[1:]:
    w, n, bad, xs = line.split('\t')
    hist[int(n)] += 1
    if w == '81284':
        vectors.append(list(map(int,xs.split(','))))
if len(vectors)!=4:
    raise ValueError('source vectors')
lines = (paper/'data.tex').read_text().splitlines()
actual = [v for v in lines if '_{' in v]
expected = []
for key, x in zip(['f','g','m','x^*'],vectors):
    for k in range(0,43,11):
        row = [key+'_{'+str(k)+'+i}'] + list(map(str,x[k:k+11]))
        if k==33:
            row.append(r'\text{--}')
        expected.append('&'.join(row)+r'\\')
if actual != expected:
    raise ValueError('appendix array')
rows = [list(map(int,re.findall('[0-9]+',line.replace('\\,',''))))
        for line in (paper/'preamble.tex').read_text().splitlines() if line.startswith('$')]
if rows != [[n,q,n*q,43*n*q] for n,q in sorted(hist.items())]:
    raise ValueError('orbit table')
source = (paper/'period43-en.tex').read_text()
for text in [r'\input{data}',r'\tabledata',r'\input{refs}',r'0&4&5&25&28&34&36',
             r'2&2&-8&7&2&-8&-8',r'426\,560',r'9\,920',r'49\,696',r'49\,940']:
    if text not in source:
        raise ValueError(text)
if not (paper/'period43-en.pdf').read_bytes().startswith(b'%PDF-'):
    raise ValueError('PDF header')
print('PASS: English TeX source, all 172 appendix entries and the orbit table.')
