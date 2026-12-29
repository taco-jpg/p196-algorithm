from pathlib import Path
import json,hashlib,zipfile
R=Path('/tmp/p196-2fda-cp162-hosted')
old=json.loads((R/'publication018-base-index.json').read_text())
files=dict(old['files']);original=dict(files);rows=[]
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def add(dst,p):
 assert not Path(dst).is_absolute() and '..' not in Path(dst).parts
 if dst in files:assert files[dst]==p,(dst,files[dst],p)
 files[dst]=p
def local(dst,path):
 path=Path(path);b=path.read_bytes();b.decode('utf-8');p=pin(b);add(dst,p)
 rows.append({'relative_destination':dst,'local_path':str(path),'pin':p})
for n in range(45,51):
 s=f'{n:03}';C=R/f'local{s}-control'
 for row in json.loads((R/f'local{s}-text-inventory.json').read_text()):
  add(row['relative_destination'],row['pin']);rows.append(row)
 cfg=json.loads((C/'native162-inputs.json').read_text())
 local(f'local{s}/inputs.json',C/'native162-inputs.json')
 local(f'local{s}/native162_driver.py',C/'native162_driver.py')
 for t in cfg['targets']:
  local(f'local{s}/sources/'+t['key']+'.lean.txt',C/'sources'/(t['key']+'.lean.txt'))
  for field in ['source_only_intake','source_only_repair_intake']:
   if isinstance(t.get(field),dict) and 'blob' in t[field]:add(f'local{s}/intakes/'+t['key']+'-'+field+'.json',t[field])
 for j,p in enumerate(cfg['provenance'].get('source_only_intakes',[])):
  if p:add(f'local{s}/intakes/configuration-{j:02}.json',p)
 for suffix in ['preflight','reservation','source-commit','archive-record','text-inventory','interruption','resource-observer-plan','resource-observation-summary','resource-observer-coverage']:
  p=R/f'local{s}-{suffix}.json'
  if p.exists():local(f'local{s}/{suffix}.json',p)
 p=R/f'local{s}-resource-observations.jsonl'
 if p.exists():local(f'local{s}/resource-observations.jsonl',p)
 local(f'local{s}/launcher.py',R/f'run_local{s}.py')
 for suffix in ['accepted-objects-index','statuses','evidence-verification']:
  p=R/f'attempt{s}-{suffix}.json'
  if p.exists():local(f'local{s}/{suffix}.json',p)
 for r in json.loads((R/f'attempt{s}-accepted-objects-index.json').read_text()):
  add(f'local{s}/accepted/'+r['key']+'.olean.gz.base64.txt',r['opaque'])
  add(f'local{s}/accepted/'+r['key']+'-result.json',r['result'])
for dst,p in json.loads((R/'publication018-extra-pins.json').read_text()).items():add(dst,p)
for p in sorted((R/'publication017-repair001-original').rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(R/'publication017-repair001-original').as_posix()
 if rel.startswith('generated/') or rel=='uncommitted.patch':continue
 try:p.read_bytes().decode('utf-8')
 except UnicodeDecodeError:continue
 local('publication017/repair001-original/'+rel,p)
generated=[]
with zipfile.ZipFile(R/'CP162_Publication017_Repair001_Original.zip') as z:
 for name in z.namelist():
  if name.startswith('generated/') and not name.endswith('/'):
   generated.append({'path':name[len('generated/'):],'pin':pin(z.read(name)),'immutable_commit':'a15d86b363738674c58f14dea36559708008f92e'})
g={'schema':'p196.original-generated-output-custody.v1','files':generated,'full_original_archive':'CP162_Publication017_Repair001_Original.zip','library_file_id':'libfile_5ffb4c0f6b7481918e31951b83f12e7c','reason':'Complete generated catalog and patch remain in the immutable publication and original Library ZIP; no recursive generated catalog inputs are added.'}
gp=R/'publication017-repair001-generated-output-custody.json';gb=(json.dumps(g,indent=2)+'\n').encode()
if gp.exists():assert gp.read_bytes()==gb
else:gp.write_bytes(gb)
local('publication017/repair001-generated-output-custody.json',gp)
local('publication018/prepare_inventory.py',Path(__file__))
for name in ['verify_encode_new_attempt.py','archive_local_attempt.py','observe_native_attempt.py']:
 local('publication018/current-helpers/'+name,R/name)
delta={p:h for p,h in files.items() if original.get(p)!=h}
out={'schema':'p196.publication018.preparation-inventory.v1','files':files,'delta':delta,'local_text_rows':rows,'freeze':'215 accepted pairs/936 artifact export entries through050; computational support3/26 zero novelty; later051+ excluded from acceptance census','new_native_invocations':0}
op=R/'publication018-inventory.json';assert not op.exists();op.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'files':len(files),'new_paths':len(delta),'local_text_rows':len(rows),'total_bytes':sum(p['bytes'] for p in files.values()),'inventory':pin(op.read_bytes()),'generated_outputs_retained_without_recursion':len(generated)}))
