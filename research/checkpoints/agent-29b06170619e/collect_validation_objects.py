"""Preserve the exact built import closure after an isolated CI gate.

Presence of an object is not a verification verdict. The independent,
unchanged verifier report records build, replay and axiom-audit outcomes.
"""
from pathlib import Path
import hashlib,json,re,shutil

ROOT=Path.cwd()
DEST=ROOT/'research/checkpoints/agent-29b06170619e'
spec=json.loads((DEST/'validation_source_manifest.json').read_text())
seen={}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def visit(module):
    if not module.startswith('P196.') or module in seen:return
    rel=Path(module.replace('.','/'))
    source=ROOT/'lean'/rel.with_suffix('.lean')
    obj=ROOT/'lean/.lake/build/lib/lean'/rel.with_suffix('.olean')
    rec={'module':module,'source_sha256':sha(source),'object_present':obj.is_file()}
    seen[module]=rec
    if obj.is_file():
        dest=DEST/'validation_oleans'/rel.with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(obj,dest)
        rec['object_sha256']=sha(obj)
        rec['artifact_object_path']=str(dest.relative_to(DEST))
    for suffix in ('.trace','.olean.trace'):
        trace=obj.with_suffix(suffix)
        if trace.is_file():
            dest=DEST/'validation_traces'/rel.with_suffix(suffix)
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(trace,dest)
    for line in source.read_text().splitlines():
        if line.startswith('import '):
            for child in line.split()[1:]:visit(child)

for item in spec['modules']:visit(item['module'])
(DEST/'validation_objects.json').write_text(json.dumps({
    'status':'OBJECT_INVENTORY_ONLY; verifier report determines verification',
    'modules':seen},indent=2)+'\n')
print(json.dumps({'modules':len(seen),'objects':sum(r['object_present'] for r in seen.values())}))
