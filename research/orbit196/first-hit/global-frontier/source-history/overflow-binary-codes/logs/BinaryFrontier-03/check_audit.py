import json,re,hashlib
from pathlib import Path
out=Path("logs/BinaryFrontier-03")
src=Path("P196/Direct196Overflow/BinaryFrontier.lean")
obj=src.with_suffix(".olean")
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(obj)=="08ea1c6125a10bfbeb27730b299971ba095a9d3f6cdcc7c6e35c1b771a25ec52"
assert sha(src)==sha(out/"source.lean.txt")
for phase in ("compile","replay","audit"):
 rec=json.loads((out/(phase+'.json')).read_text())
 assert rec['exit']==0 and rec['sha256_log']==sha(out/(phase+".log"))
thms=re.findall(r'^theorem ([a-z_0-9A-Z]+)',src.read_text(),re.M)
aud=(out/'audit.log').read_text()
ax=re.findall(r"'P196\.Direct196Overflow\.BinaryCore\.([^']+)' depends on axioms: \[([^\]]*)\]",aud)
assert [s for s,_ in ax]==thms and len(thms)==7
for n,a in ax:
 names={t.strip() for t in a.split(',')}
 assert names<={'propext','Classical.choice','Quot.sound'}
 print(n,sorted(names))
deps=json.loads(Path('logs/BinaryOrbit-02/hashes.json').read_text())['imports_and_tools']
for module in ('BinaryEmbedding','BinaryOrbit'):
 dep=next(Path("P196").rglob(module+'.olean'))
 deps[str(dep)] = sha(dep)
 assert sha(dep)==json.loads(sorted(Path("logs").glob(module+'-*/hashes.json'))[-1].read_text())["obj"]
assert all(sha(p)==s for p,s in deps.items())
(out/'hashes.json').write_text(json.dumps({'src':sha(src),'obj':sha(obj),'imports_and_tools':deps,'theorems':thms},indent=2)+'\n')
print("Seven imported audits validated after normalizing line breaks in the displayed list of axioms.")

