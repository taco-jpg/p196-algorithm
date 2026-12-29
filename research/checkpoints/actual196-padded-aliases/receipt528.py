"""Bind dependency inputs and outputs without invoking any compiler."""
from pathlib import Path
import hashlib, subprocess, re, json,sys
root=Path(sys.argv[1])
def digest(f):
    b=f.read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
out={}
def visit(m):
    if m in out or m.startswith(('Init','Std','Lean')):return
    p=(root if m.startswith('P196.') else Path('.')) / m.replace('.','/')
    file=p.with_suffix('.lean')
    code=file.read_text()
    imports=[s.split()[1] for s in code.splitlines() if re.match(r'^import [A-Za-z0-9_]+',s)]
    for x in imports:visit(x)
    out[m]={'source':digest(file),'object':digest(p.with_suffix('.olean')),'imports':imports}
for m in ('PrefixBarrier','CombinedCuts','MicroProof','ForwardSafety','SevenBarrier','Alias68'):visit(m)
Path('providers528.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
print(len(out))
