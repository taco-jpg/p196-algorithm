from pathlib import Path
import hashlib,json,re,subprocess,tarfile,zipfile
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'runtime_pending/terminal53_copy_restore'
ZIP=ROOT/'runtime_cache/accepted191_closure.zip'
TAR=ROOT/'runtime_cache/accepted191_lake.tar.zst'
OBJECTS=ROOT/'root_pending/checkpoint235/native/objects'
TARGETS={
 'P196.W20ScalarT240.Terminal53Finite':'cced9c2780e2b44f87c0d7d677ed5cacf8726c32',
 'P196.W20ScalarT240.Terminal53Caps':'0335387a6cb04b90a835f9f0ae44fd45e23b9c19',
 'P196.W20ScalarT240.Terminal53CarryDomain':'4ccc4d96aa19b7f2a6830675cf6ce48643ddd8c2'}
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(rel,b):
 p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,('existing mismatch',str(p))
 else:p.write_bytes(b)
 assert p.read_bytes()==b
 return {'path':str(p),'pin':pin(b)}
def jbytes(v):return (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()
with zipfile.ZipFile(ZIP) as z:
 sources={n[len('sources/lean/'):-5].replace('/','.'):z.read(n) for n in z.namelist() if n.startswith('sources/lean/') and n.endswith('.lean')}
 inv=json.loads(z.read('evidence/gate-support/foundation157/original143/OBJECT_INVENTORY.json'))
 resources=json.loads(z.read('evidence/gate-support/foundation157/original143/OBJECT_RESOURCES.json'))
 seen={};order=[];external=set()
 def visit(m):
  if m in seen:return
  if m not in sources:external.add(m);return
  b=sources[m];imports=[]
  for line in b.decode().splitlines():
   if line.startswith('import '):imports.extend(line[7:].strip().split())
  assert m in inv,('missing original inventory',m)
  assert pin(b)['sha256']==inv[m]['source_sha256'],('source identity',m)
  if m in TARGETS:assert pin(b)['git_blob']==TARGETS[m]
  seen[m]={'module':m,'source':pin(b),'imports':imports,'original_inventory':inv[m],'original_resources':resources[m]}
  for d in imports:visit(d)
  order.append(m)
 for m in TARGETS:visit(m)
 assert external=={'Std'},external
 selected={}
 for m,r in seen.items():
  rel=m.replace('.','/')
  r['saved_source']=save('sources/'+rel+'.lean',sources[m])
  for ext in ['.olean','.trace']:
   selected['.lake/build/lib/lean/'+rel+ext]=(m,ext)
 found={}
 proc=subprocess.Popen(['zstd','-dc',str(TAR)],stdout=subprocess.PIPE)
 with tarfile.open(fileobj=proc.stdout,mode='r|') as tf:
  for member in tf:
   if member.name not in selected:continue
   assert member.isfile(),('nonregular',member.name)
   m,ext=selected[member.name];b=tf.extractfile(member).read();p=pin(b)
   assert p['bytes']==inv[m][ext]['bytes'] and p['sha256']==inv[m][ext]['sha256'],('raw mismatch',m,ext)
   found[(m,ext)]=p
   if ext=='.trace':
    seen[m]['saved_original_trace']=save('traces/'+m.replace('.','/')+'.trace',b)
    seen[m]['trace_json']=json.loads(b)
 assert proc.wait()==0
 assert len(found)==2*len(seen),(len(found),len(seen))
 install=[];existing=[]
 for m in order:
  r=seen[m];rel=m.replace('.','/')+'.olean';dst=OBJECTS/rel
  r['archive_member']='.lake/build/lib/lean/'+rel
  r['raw_object']=found[(m,'.olean')]
  r['destination']=str(dst)
  if dst.exists():
   p=pin(dst.read_bytes())
   assert p==r['raw_object'],('existing original conflict',m)
   r['destination_status']='EXACT_EXISTING_RESTORE_ONLY';existing.append(m)
  else:
   r['destination_status']='MISSING_COPY_ONLY_FROM_RETAINED_ARCHIVE';install.append(m)
 plan={
  'schema':'terminal53-copy-only-closure-v1',
  'targets':TARGETS,
  'qualification':'No compiler, proof evaluation, artifact acquisition, or installation was performed. All original source comments and historical cost records are retained.',
  'original_source_commit':'35b524d052c2687cc5399040701e627effee5c86',
  'retained_commit':'74d225b624bc08115ddcbea12b0feed0575d0d3b',
  'original_run_id':51798074596,
  'archive':{'path':str(ZIP),'bytes':87301439,'sha256':'0fa8afef39bd038165866ec87556b50ed7e363a9a96ed312a5b59741b1bdf1de'},
  'inner':{'path':str(TAR),'bytes':60586422,'sha256':'823ba51fe7fa082f5d9a5f551ec4d72653d1ce26e1869e279dad88c41b9ec26a'},
  'external_runtime_imports':sorted(external),
  'total_project_modules':len(seen),
  'existing_exact_objects':existing,
  'minimal_missing_copy_order':install,
  'minimal_missing_bytes':sum(seen[m]['raw_object']['bytes'] for m in install),
  'rows':[seen[m] for m in order],
  'root_installation_steps':[
   'Stream only minimal_missing_copy_order members from the retained local zstd tar.',
   'Verify each complete raw object against raw_object before any destination write.',
   'Keep any existing exact destination unchanged; reject a conflicting destination.',
   'Write only missing exact objects into the stated module-relative destination; use read-only mode 0444.',
   'Do not run Lean, lake, source predicates, or a previous native controller.']
 }
 plan_ref=save('PLAN.json',jbytes(plan))
 inventory_ref=save('ORIGINAL_INVENTORY.json',jbytes({m:inv[m] for m in order}))
 resource_ref=save('ORIGINAL_RESOURCES.json',jbytes({m:resources[m] for m in order}))
 readback={'files':[r['saved_source'] for r in seen.values()]+[r['saved_original_trace'] for r in seen.values()]+[plan_ref,inventory_ref,resource_ref],'source_objects':len(seen),'raw_objects_hash_verified':len(seen),'original_traces_saved':len(seen),'new_native_invocations':0,'objects_installed':0,'artifact_acquisitions':0}
 for r in readback['files']:assert pin(Path(r['path']).read_bytes())==r['pin']
 rb=save('LOCAL_FULL_READBACK.json',jbytes(readback))
 print(json.dumps({'plan':plan_ref,'readback':rb,'closure':len(seen),'missing':len(install),'missing_bytes':plan['minimal_missing_bytes'],'existing_exact':len(existing),'saved_original_traces':len(seen),'trace_log_summaries':{m:[{k:v for k,v in e.items() if k in ['level','message']} for e in seen[m]['trace_json'].get('log',[])] for m in TARGETS}}))

