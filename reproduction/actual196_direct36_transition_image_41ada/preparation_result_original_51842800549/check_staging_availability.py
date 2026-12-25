from pathlib import Path
import json,hashlib,os,subprocess
ROOT=Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
INV=json.loads((ROOT/'staging_input_inventory.json').read_text())
rows=INV['files']; wanted={r['git_blob'] for r in rows}
expected={}
for r in rows:
    if 'sha256' in r: expected[r['git_blob']]={'sha256':r['sha256'],'bytes':r['bytes']}
cache=ROOT/'exact_metadata_cache';cache.mkdir(exist_ok=False)
found={}
def pin(p,b):
    g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    if g not in wanted: return
    h=hashlib.sha256(b).hexdigest()
    if g in expected: assert expected[g]=={'sha256':h,'bytes':len(b)},g
    found.setdefault(g,{'path':str(p),'bytes':len(b),'sha256':h,'git_blob':g})
for r in json.loads((ROOT/'cached_staging_payloads.json').read_text()):
    b=r['raw'].encode()
    g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    assert g==r['git_blob'],r['path']
    p=cache/g
    if p.exists():assert p.read_bytes()==b
    else:p.write_bytes(b)
    pin(p,b)
local=Path('/tmp/p196_transition_image_runtime_assembly_97a49921_0001')
for r in rows:
    rel=r['path'].split('/',2)[-1]
    candidates=[]
    if rel.startswith('source/'):candidates.append(local/rel)
    elif rel.startswith('image_binding/'):candidates.append(local/rel)
    elif rel=='operations_context.json' and '/actual196_direct36_transition_image_41ada/' in r['path']:candidates.append(local/'operations_context.candidate.json')
    elif rel in ('enabled_source_inventory.json','source_derivation.json') and '/actual196_direct36_transition_image_41ada/' in r['path']:candidates.append(local/rel)
    candidates.append(Path('/workspace/scratch/41adaf5a294f/transition_image_runtime_assembly_staging_0001/carrier_root/carriers')/r['git_blob'])
    for p in candidates:
        if r['git_blob'] in found:break
        if p.is_file() and not p.is_symlink():pin(p,p.read_bytes())
env=dict(os.environ);env['GIT_NO_LAZY_FETCH']='1';env['GIT_TERMINAL_PROMPT']='0'
locally_available=wanted-set(INV['missing_local_blobs'])
for g in sorted(locally_available-set(found)):
    p=subprocess.run(['git','-C','/tmp/p196-local-13b','cat-file','blob',g],capture_output=True,env=env,timeout=30)
    assert p.returncode==0,g
    dst=cache/g;dst.write_bytes(p.stdout);pin(dst,p.stdout)
missing=[{'git_blob':g,'paths':[r['path'] for r in rows if r['git_blob']==g]} for g in sorted(wanted-set(found))]
report={'status':'READY' if not missing else 'ADDITIONAL_EXACT_METADATA_REQUIRED','files':len(rows),'unique_blobs':len(wanted),'resolved_blobs':len(found),'resolved':found,'missing':missing,'archive_scans':0,'subject_calls':0,'proof_calls':0}
out=ROOT/'staging_availability.json';assert not out.exists()
raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();out.write_bytes(raw)
print(json.dumps({'status':report['status'],'files':len(rows),'unique_blobs':len(wanted),'resolved_blobs':len(found),'missing':missing,'sha256':hashlib.sha256(raw).hexdigest()}))
