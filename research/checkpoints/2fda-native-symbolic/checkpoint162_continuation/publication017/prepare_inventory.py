from pathlib import Path
import json,hashlib,zipfile
R=Path('/tmp/p196-2fda-cp162-hosted')
old=json.loads((R/'publication016-controls.json').read_text())
m=json.loads(old['manifest'])
inv=json.loads((R/'publication016-inventory.json').read_text())
files=dict(m['files']);rows=list(inv['local_text_rows'])
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def add(dst,p):
 assert not Path(dst).is_absolute() and '..' not in Path(dst).parts
 if dst in files:assert files[dst]==p,(dst,files[dst],p)
 files[dst]=p
def local(dst,path):
 path=Path(path);b=path.read_bytes();b.decode('utf-8');p=pin(b);add(dst,p)
 rows.append({'relative_destination':dst,'local_path':str(path),'pin':p})
for dst,p in inv['files'].items():add(dst,p)
for k in range(37,45):
 n=f'{k:03}';C=R/f'local{n}-control'
 for row in json.loads((R/f'local{n}-text-inventory.json').read_text()):
  add(row['relative_destination'],row['pin']);rows.append(row)
 cfg=json.loads((C/'native162-inputs.json').read_text())
 local(f'local{n}/inputs.json',C/'native162-inputs.json')
 local(f'local{n}/native162_driver.py',C/'native162_driver.py')
 for t in cfg['targets']:
  local(f'local{n}/sources/'+t['key']+'.lean.txt',C/'sources'/(t['key']+'.lean.txt'))
  for field in ['source_only_intake','source_only_repair_intake']:
   if isinstance(t.get(field),dict) and 'blob' in t[field]:add(f'local{n}/intakes/'+t['key']+'-'+field+'.json',t[field])
 for j,p in enumerate(cfg['provenance'].get('source_only_intakes',[])):
  if p:add(f'local{n}/intakes/configuration-{j:02}.json',p)
 for suffix in ['preflight','reservation','source-commit','archive-record','text-inventory','interruption']:
  p=R/f'local{n}-{suffix}.json'
  if p.exists():local(f'local{n}/{suffix}.json',p)
 local(f'local{n}/launcher.py',R/f'run_local{n}.py')
 for suffix in ['accepted-objects-index','statuses']:
  local(f'local{n}/{suffix}.json',R/f'attempt{n}-{suffix}.json')
 for r in json.loads((R/f'attempt{n}-accepted-objects-index.json').read_text()):
  add(f'local{n}/accepted/'+r['key']+'.olean.gz.base64.txt',r['opaque'])
  add(f'local{n}/accepted/'+r['key']+'-result.json',r['result'])
for dst,p in json.loads((R/'publication017-extra-pins.json').read_text()).items():add(dst,p)
for name in ['LIVE113.json','LIVE114.json','live114-pointer-checks.json','construction-original031-042-recovery-receipt.json']:
 p=R/name
 if p.exists():local(name,p)
for name in ['local044-preflight.json','local044-reservation.json','local044-source-commit.json','run_local044.py']:
 p=R/name
 if p.exists():local('local044/current-source-custody/'+name,p)
for p in sorted((R/'local044-initial-frozen').glob('*')):
 if p.is_file():local('local044/initial-unstarted-freeze/'+p.name,p)
for p in sorted((R/'local044-control').rglob('*')):
 if p.is_file():
  b=p.read_bytes();expected=pin(b)
  rows.append({'relative_destination':'local044/source-only-frozen/'+p.relative_to(R/'local044-control').as_posix(),'local_path':str(p),'pin':expected})
for path,dst in [
('/tmp/p196-cap-recovery306/custody-receipt.json','post-reset/providers/complete-custody.json'),
('/tmp/p196-cap-recovery306/redundant-release-receipt.json','post-reset/providers/redundant-release.json'),
('/tmp/p196-cap-recovery306/donor-release-receipt.json','post-reset/providers/donor-release.json'),
('/tmp/p196-orbit-runtime043/runtime-tools-recovery.json','post-reset/runtime/complete-restoration.json'),
('/tmp/p196-orbit-runtime043/toolchain-alias-binding.json','post-reset/runtime/current-storage-binding.json'),
('/tmp/p196-orbit-runtime043/complete-recovery-history.json','post-reset/runtime/complete-recovery-history.json'),
('/tmp/p196-orbit-runtime043/complete-physical-index.json','post-reset/runtime/complete-physical-index.json')]:
 if Path(path).exists():local(dst,path)
local('publication016/original-archive.json',R/'publication016-archive-record.json')
for p in sorted((R/'publication016-original').rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(R/'publication016-original').as_posix()
 assert not rel.startswith('generated/')
 try:p.read_bytes().decode('utf-8')
 except UnicodeDecodeError:continue
 local('publication016/original/'+rel,p)
generated=[]
with zipfile.ZipFile(R/'CP162_Publication016_Original.zip') as z:
 for name in z.namelist():
  if name.startswith('generated/') and not name.endswith('/'):
   generated.append({'path':name[len('generated/'):],'pin':pin(z.read(name)),'immutable_commit':'b5368b78bb169f0d276500aa1bfb3079609ad2a7'})
gp=R/'publication016-generated-output-custody.json'
g={'schema':'p196.original-generated-output-custody.v1','files':generated,'full_original_archive':'CP162_Publication016_Original.zip','library_file_id':'libfile_4467414191e081918a9e24e7df59b793','reason':'Original generated catalog outputs remain in their verified immutable main commit and complete Library ZIP; no recursive catalog copies are added to the catalog input tree.'}
gb=(json.dumps(g,indent=2)+'\n').encode()
if gp.exists():assert gp.read_bytes()==gb
else:gp.write_bytes(gb)
local('publication016/generated-output-custody.json',gp)
old_runtime_name='post-reset/runtime/original-export-manifest.json'
new_runtime_name='post-reset/runtime/original-export-index.json'
if old_runtime_name in files:files[new_runtime_name]=files.pop(old_runtime_name)
for row in rows:
 if row['relative_destination']==old_runtime_name:row['relative_destination']=new_runtime_name
out={'schema':'p196.publication017.preparation-inventory.v1','files':files,'local_text_rows':rows,'freeze':'196 accepted pairs/837 artifact export entries through044;042 and043 zero acceptance;all044 failures and blocked sources retained;later candidates outside this acceptance boundary','new_native_invocations':0}
op=R/'publication017-inventory.json';op.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'file_count':len(files),'total_bytes':sum(p['bytes'] for p in files.values()),'local_text_rows':len(rows),'inventory':pin(op.read_bytes()),'generated_original_outputs_retained_without_recursion':len(generated)}))
