#!/usr/bin/env python3
"""Bind recovered companions to original accepted bytes; no native proof calls."""
from pathlib import Path
import hashlib, io, json, zipfile
base=Path(__file__).parent
sha=lambda b:hashlib.sha256(b).hexdigest()
outer=(base/'original-artifact.zip').read_bytes()
assert len(outer)==120304 and sha(outer)=='9fe8b63fd2c3e54bd650f924081eb75bc02496b9e058e33cb9f91a6cfe148122'
with zipfile.ZipFile(io.BytesIO(outer)) as z:
    assert z.testzip() is None
    plan=json.loads(z.read(next(n for n in z.namelist() if n.endswith('/plan.json'))))
receipt=json.loads((base/'original-receipt.json').read_text())
archive=(base/'existing-c-companions.zip').read_bytes()
assert receipt['status']=='complete' and receipt['failures']==[]
assert receipt['module_count']==38 and receipt['file_count']==76
assert receipt['native_proof_commands']==0 and not receipt['ledger_modified'] and not receipt['main_activation']
assert receipt['recovery_source_commit']=='55281646266ef4ad045be0a48fb6e3907924094a'
assert receipt['recovery_run_id']=='51667212150'
assert set(plan['modules'])==set(receipt['records'])
original_path=Path('/tmp/p196-r17-recovery/original-51664889811.zip')
old=original_path.read_bytes()
assert sha(old)=='71bc545db30357e6a892e85c7519cd8f5c391cd5fa0a7d93d0cdc58822c214ab'
original={}
def collect(z):
    for n in z.namelist():
        rel=n if n.startswith('lean/') else ('lean/'+n.split('/lean/',1)[1] if '/lean/' in n else None)
        if rel and rel.endswith(('.lean','.olean','.trace')):
            b=z.read(n)
            if rel in original: assert original[rel]==b
            original[rel]=b
with zipfile.ZipFile(io.BytesIO(old)) as z:
    collect(z)
    for p in z.namelist():
        if p.endswith('original-dependency-products.zip') or p.endswith('accepted-prefix-products.zip'):
            with zipfile.ZipFile(io.BytesIO(z.read(p))) as q:collect(q)
checked={}
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    assert z.testzip() is None and len(z.namelist())==76
    wanted=[]
    for m,ex in plan['modules'].items():
        r=receipt['records'][m];assert r['complete']
        for k in ['source_sha256','canonical_replay_key','accepted_source_commit']:
            assert r[k]==ex[k],(m,k)
        for k in ['object_sha256','trace_sha256']:
            if k in ex: assert r[k]==ex[k],(m,k)
        s=m.replace('.','/')
        src=original['lean/'+s+'.lean']
        obj=original['lean/.lake/build/lib/lean/'+s+'.olean']
        trace=original['lean/.lake/build/lib/lean/'+s+'.trace']
        recomputed={'source_sha256':sha(src),'object_sha256':sha(obj),'trace_sha256':sha(trace),
                    'canonical_replay_key':sha(plan['toolchain'].encode()+obj+trace)}
        for k,v in recomputed.items():assert r[k]==v,(m,k,'original artifact mismatch')
        assert len(r['files'])==2
        for path,meta in r['files'].items():
            b=z.read(path);assert len(b)==meta['bytes'] and sha(b)==meta['sha256'];wanted.append(path)
        checked[m]=recomputed
    assert set(wanted)==set(z.namelist())
assert sha(archive)==receipt['archive_sha256'] and len(archive)==receipt['archive_bytes']
log=(base/'original-job.log').read_text()
actual_cache_key="lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-8d37e71a344f085c09770bc018fa99dcd9c512d5-51664889811-1"
assert ('Cache restored from key: '+actual_cache_key) in log and 'export-existing.py' in log
out={'status':'passed','scope':'Existing C companion preservation only; original proof acceptance unchanged',
     'source_commit':receipt['recovery_source_commit'],'run_id':51667212150,'job_id':159710494813,
     'artifact_id':17801507352,'original_artifact_sha256':sha(outer),'original_artifact_bytes':len(outer),
     'original_receipt_sha256':sha((base/'original-receipt.json').read_bytes()),
     'companion_archive_sha256':sha(archive),'companion_archive_bytes':len(archive),
     'module_count':38,'companion_count':76,'original_source_object_trace_recomputations':38,
     'native_proof_commands':0,'ledger_modified':False,'main_activation':False,'checked_modules':checked}
(base/'independent-binding.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checked_modules'}))
