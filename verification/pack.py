"""Encode the public integral witnesses as fixed-width ASCII for Lean.
Encoding is untrusted. Lean checks the mathematical content of each selected row.
"""
from pathlib import Path
import argparse
root = Path(__file__).resolve().parents[1]
def collect(directory):
    data = {}
    for name in ["extra_zero"] + [f"zero{i}" for i in range(4)]:
        for line in (directory / (name + ".txt")).read_text(encoding="ascii").splitlines():
            mask, kind, *x = map(int, line.split())
            if not (len(x)==42 and mask not in data and 0<=mask<2**21 and kind in (1,2)):
                raise ValueError("malformed or duplicate witness")
            x.append(0)
            if kind==2 and sum(x)%43==42:
                x=[-a for a in x]
            z=sum(x)//43
            data[mask]=bytes(a-z+128 for a in x)
    if len(data)!=49940:
        raise ValueError("wrong number of representatives")
    return "".join(f"{m:06x}{data[m].hex()}\n" for m in sorted(data)).encode("ascii")
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true",help="Regenerate the encoding in a development checkout")
    args=ap.parse_args()
    dest=root/"certificates"/"lean-witnesses.hex"
    result=collect(dest.parent)
    if args.write:dest.write_bytes(result)
    if dest.read_bytes()!=result:raise ValueError("Lean encoding disagrees")
    print("Lean input matches all 49,940 raw witnesses.")
