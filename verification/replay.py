"""Run the release checks. All paths are resolved relative to this script."""
from pathlib import Path
from hashlib import sha256
from subprocess import run, PIPE, STDOUT
import argparse
import json
import os
import re
import sys
import tempfile
import shutil

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.setdefault('LEAN_NUM_THREADS','2')
PY = [sys.executable, '-B']
def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def cmd(args, capture=False):
    view = [a for a in args if not a.startswith('--plugin=')]
    if len(view)!=len(args):
        print('Loading',len(args)-len(view),'project libraries from the Lake build.')
    print('+', ' '.join('python3' if a==sys.executable else a for a in view), flush=True)
    p = run(args, check=True, text=True, stdout=PIPE if capture else None, stderr=STDOUT)
    return p.stdout

def manifest():
    found = set()
    for line in Path('SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        path = Path(name)
        need(not path.is_absolute() and '..' not in path.parts and name not in found, name)
        need(path.is_file() and not path.is_symlink() and sha256(path.read_bytes()).hexdigest()==digest,
             'file mismatch: '+name)
        found.add(name)
    files = {p.as_posix() for p in ROOT.relative_to(ROOT).rglob('*')
             if p.is_file() and not ({'.git','.lake','__pycache__'} & set(p.parts))
             and p.name not in ('.DS_Store','SHA256SUMS') and p.suffix!='.pyc'}
    need(found == files, 'release file set changed: '+str(sorted(found ^ files)))
    print('SHA-256 verified for',len(found),'files.')

def arithmetic():
    for path in (['certificates/basis.csv'], ['certificates/basis.csv','certificates/period43.tsv']):
        v = json.loads(cmd(PY+['verification/short.py']+path, True))
        need(v['starting_masks']==[1174,1356] and v['det']==-211 and v['zero_mask_residue']==59
             and v['witness_trace']==334 and v['required']==420 and v['translation_classes']==9920
             and v['ordered']==426560, 'short arithmetic')
        if len(path)>1:
            need(v==json.loads(Path('logs/short.json').read_text()), 'short transcript')
    cmd(PY+['verification/pack.py'])
    cmd(PY+['verification/paper_data.py'])
    v = json.loads(cmd(PY+['verification/independent.py'], True))
    need(v==json.loads(Path('logs/independent.json').read_text()), 'independent transcript')
    print('PASS: all',v['directions'],'masks,',v['affine'],'affine classes,',
          len(v['rejection_tests']),'negative controls.')
    with tempfile.TemporaryDirectory() as d:
        for name in Path('certificates').glob('*.txt'):
            shutil.copyfile(name,Path(d)/name.name)
        run(PY+['generation/export.py',d],check=True)
        for n in ['lean-witnesses.hex','basis.csv','period43.tsv']:
            need((Path(d)/n).read_bytes()==(Path('certificates')/n).read_bytes(),n)
    print('All three exports agree byte for byte.')

def formal():
    v = cmd(['lake','env','lean','--version'],True)
    need('version 4.28.0,' in v,v)
    for p in [Path('Period43.lean'),*Path('Period43').glob('*.lean'),Path('Audit.lean')]:
        need(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|extern)\b',p.read_text()),str(p))
    cmd(['lake','build'])
    log = cmd(['lake','env','lean','Audit.lean'],True)
    print(log, end='')
    need(log.split()==Path('logs/axioms.txt').read_text().split(), 'unexpected axiom report')
    decls = re.findall(r"'(Period43\.[^']+)' depends on axioms:\s*\[([^\]]+)\]",log)
    need(len(decls)==13 and len({x for x,_ in decls})==13,'missing theorem audit')
    allowed = {'Classical.choice','propext','Quot.sound','Lean.ofReduceBool','Lean.trustCompiler'}
    for name, axioms in decls:
        need({s.strip() for s in axioms.split(',')} <= allowed, name)
    cmd(['lake','env','leanchecker','-v','Period43.Energy','Period43.Reduction'])
    setup = Path('.lake/build/ir/Period43/Verified.setup.json')
    plugins = json.loads(setup.read_text())['plugins']
    flags = ['--plugin='+s for s in plugins if 'period43_Period43_' in Path(s).name]
    need(any('Period43_Census' in f for f in flags),'Lake did not precompile the census')
    report = cmd(['lake','env','lean',*flags,'--run','verification/Replay.lean'],True)
    print(report,end='')
    expected = {'Period43'} | {'Period43.'+p.stem for p in Path('Period43').glob('*.lean')}
    need(sorted(report.splitlines())==sorted(Path('logs/replay-ir.txt').read_text().splitlines()),
         'IR-assisted replay transcript changed')
    need({l[5:] for l in report.splitlines() if l.startswith('PASS ')} == expected,
         'incomplete IR-assisted replay')
    print('Lean declarations replayed. Native decisions still trust the compiler.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--python-only',action='store_true',help='omit Lean build, axiom report and replay')
    ap.add_argument('--development',action='store_true',help='skip archived file hashes for changed sources')
    args=ap.parse_args()
    if not args.development:
        manifest()
    arithmetic()
    if not args.python_only:
        formal()
    print('PASS', 'Python only' if args.python_only else 'Python + Lean',
          '(development, hashes skipped)' if args.development else '(release)')
