from pathlib import Path
from collections import Counter
import hashlib,json,zipfile

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'durable_delta'
OUT.mkdir(exist_ok=True)
BASE=ROOT/'durable_accepted123_base.zip'
HISTORY=Path('/dev/shm/repo_survey-four-step-5c8c/history_local_verification_5472258e.zip')
INTAKE=ROOT/'original137_intake.zip'
ORIGINAL=ROOT/'original137_dependencies.zip'
PINS={
 'base':{'sha256':'78cc2a637edeb39d8ef23758e465bf36422384f2dfe8711cb4bcbe6557ab1e3b','commit':'17893bac401246bc89a8a2eecbf0d251e9e3ad53','path':'calculation/x07_finite_accepted/d524703d7e1ba8f9c37f9aacbf4741d04dc43f81/51593247148-1/accepted-base.zip'},
 'history':{'sha256':'bc05bb2f00f04d60c583d57f0fcb9c22c000fb37f63d2352c7299458ed4fab6a','commit':'94715072722d0bad71cf90a354ceef13965754b4','path':'calculation/x07_adaptive_collision/verification/history41/history_local_verification_5472258e.zip'},
 'intake':{'sha256':'8afcd8e9ece040e0fc9d9736b8b3a2c40eb201bb96248b7a13c481265df15d3d','run_id':51602814960,'job_id':159495513996,'artifact_id':17774303842},
 'original':{'sha256':'41a4ce6a79ac277d1ac4d716243d4f1b1d641579a04c5669e535000e4c553d9b','run_id':51599670150,'source_commit':'101a0d1980ee4e6d4c63766f40e900c80b4bab02','artifact_id':17773742098}}

def hash_stream(f):
 h=hashlib.sha256();n=0
 while True:
  b=f.read(1048576)
  if not b:break
  h.update(b);n+=len(b)
 return h.hexdigest(),n

def sha(p):
 with p.open('rb') as f:return hash_stream(f)[0]

def member_hash(z,n):
 with z.open(n) as f:return hash_stream(f)

def dump(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

for key,p in [('base',BASE),('history',HISTORY),('intake',INTAKE),('original',ORIGINAL)]:
 assert sha(p)==PINS[key]['sha256'],key
 PINS[key]['bytes']=p.stat().st_size

with zipfile.ZipFile(BASE) as zb,zipfile.ZipFile(HISTORY) as zh,zipfile.ZipFile(INTAKE) as zi,zipfile.ZipFile(ORIGINAL) as zo:
 for z in [zb,zh,zi,zo]:assert len(z.namelist())==len(set(z.namelist()))
 raw=zi.read('original/manifest.json')
 assert hashlib.sha256(raw).hexdigest()=='80f3e10727fb12ad140da81bce866c19288c87b311016c48acfa9604f9ff442f'
 assert zo.read('manifest.json')==raw
 target=json.loads(raw);base_raw=zb.read('manifest.json')
 assert hashlib.sha256(base_raw).hexdigest()=='9aa2b4e09e096369f74e2f96159b878771b9fa6e56bf37cefd45af0ad8d0012c'
 base=json.loads(base_raw)
 assert target['module_count']==273 and base['module_count']==259
 assert target['gate_status']=='passed' and not target['missing_objects'] and not target['missing_sources']
 tfs={f['path']:f for m in target['modules'] for f in m['files']}
 bfs={f['path']:f for m in base['modules'] for f in m['files']}
 assert len(tfs)==819 and len(bfs)==777
 assert all(p in tfs and tfs[p]==f for p,f in bfs.items())
 znames={'base':set(zb.namelist()),'history':set(zh.namelist())}
 recovery=[];discrepancies=[];counts=Counter()
 for n,f in sorted(tfs.items()):
  expect=(f['sha256'],f['bytes'])
  if n in bfs:
   assert member_hash(zb,n)==expect,n
   origin='base'
  elif n in znames['history'] and member_hash(zh,n)==expect:
   origin='history'
  else:
   if n in znames['history']:
    actual=member_hash(zh,n)
    discrepancies.append({'path':n,'old_durable_archive':'history','old_sha256':actual[0],'old_bytes':actual[1],'accepted137_sha256':f['sha256'],'accepted137_bytes':f['bytes'],'action':'Preserve old archive unchanged; add the exact accepted137 file to the new delta.'})
   assert member_hash(zo,n)==expect,n
   origin='delta'
  counts[origin]+=1
  recovery.append({'path':n,'sha256':f['sha256'],'bytes':f['bytes'],'archive':origin,'member':n})
 assert counts=={'base':777,'history':15,'delta':27},counts
 delta=OUT/'accepted137_delta.zip'
 with zipfile.ZipFile(delta,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as zd:
  for f in recovery:
   if f['archive']!='delta':continue
   with zo.open(f['member']) as src,zd.open(f['member'],'w') as dst:
    while True:
     b=src.read(1048576)
     if not b:break
     dst.write(b)
 metadata=[]
 for n in ['manifest.json','kernel-replay-ok.json','native_replay_ledger_binding.json','verification.json','project.registry.json','lean/lean-toolchain']:
  b=zi.read('original/'+n)
  assert zo.read(n)==b,n
  metadata.append({'output_path':n,'archive':'intake','member':'original/'+n,'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)})
 binding=json.loads(zi.read('original/native_replay_ledger_binding.json'))
 assert binding['entries_created_or_modified'] is False
 assert binding['source_commit']==PINS['original']['source_commit']
 assert binding['run_id']==str(PINS['original']['run_id'])
 assert binding['accepted_selected_modules']==137
 assert binding['ledger_sha256']==next(x['sha256'] for x in metadata if x['output_path']=='kernel-replay-ok.json')
 assert binding['report_sha256']==next(x['sha256'] for x in metadata if x['output_path']=='verification.json')
 for f in metadata:
  if f['output_path']=='manifest.json':assert f['sha256']=='80f3e10727fb12ad140da81bce866c19288c87b311016c48acfa9604f9ff442f'
  if f['output_path']=='kernel-replay-ok.json':assert f['sha256']=='f1974873942152425a31d6588e07de4f464a62e5975ac6fd0c257d64e9d24144'
  if f['output_path']=='native_replay_ledger_binding.json':assert f['sha256']=='a4b73eeb856533cc3ca6cb1c6c446cae5ea594a4caae58b49c1819abecaf4aff'
  if f['output_path']=='verification.json':assert f['sha256']=='77b48725b95aac993fbeb14a662102370ba0c1044f294efb2f2ba1ef3900219c'

PINS['delta']={'sha256':sha(delta),'bytes':delta.stat().st_size,'path':'calculation/x07_adaptive_collision/recovery/accepted137/accepted137_delta.zip'}
PINS['intake']['path']='calculation/x07_adaptive_collision/recovery/accepted137/original137_intake.zip'
manifest={'schema':1,'status':'EXACT_ORIGINAL137_CLOSURE_RECOVERABLE','original_source_commit':PINS['original']['source_commit'],'original_run_id':PINS['original']['run_id'],'toolchain':'leanprover/lean4:v4.19.0','selected_modules':137,'closure_modules':273,'closure_files':819,'archives':{k:v for k,v in PINS.items() if k!='original'},'original_dependency_archive':PINS['original'],'files':recovery,'original_metadata':metadata,'original_binding':binding,'existing_durable_mismatches':discrepancies,'missing_components':[],'proof_processes_started':0,'source_parser_modified':False,'native_ledger_entries_created_or_modified':False,'active_lean_objects_restored':False}
dump(OUT/'recovery_map.json',manifest)
# Verify the finished map from only the durable archives and the new delta/intake.
with zipfile.ZipFile(BASE) as zb,zipfile.ZipFile(HISTORY) as zh,zipfile.ZipFile(delta) as zd,zipfile.ZipFile(INTAKE) as zi:
 zs={'base':zb,'history':zh,'delta':zd,'intake':zi}
 for f in recovery:assert member_hash(zs[f['archive']],f['member'])==(f['sha256'],f['bytes'])
 for f in metadata:assert member_hash(zi,f['member'])==(f['sha256'],f['bytes'])
 assert len(zd.namelist())==27

receipt={'schema':1,'status':'PASS_EXACT_BYTE_RECOVERY_ONLY','recovery_map_sha256':sha(OUT/'recovery_map.json'),'generator_sha256':sha(Path(__file__)),'archive_pins':PINS,'closure_modules':273,'closure_files_checked':819,'original_metadata_files_checked':6,'file_origin_counts':dict(counts),'new_delta_file_count':27,'new_delta_files_by_suffix':dict(Counter(Path(x['path']).suffix for x in recovery if x['archive']=='delta')),'new_delta_uncompressed_bytes':sum(x['bytes'] for x in recovery if x['archive']=='delta'),'original_native_binding':binding,'existing_durable_mismatches':discrepancies,'missing_components':[],'proof_processes_started':0,'proofs_recompiled':0,'proofs_replayed':0,'active_lean_objects_restored':False,'native_ledger_entries_created_or_modified':False,'limitation':'Exact recovery of existing accepted137 bytes and provenance only. This is not a new proof verification or a new accepted module ledger.'}
dump(OUT/'recovery_receipt.json',receipt)
print(json.dumps({k:receipt[k] for k in ['status','closure_files_checked','file_origin_counts','new_delta_file_count','new_delta_files_by_suffix','new_delta_uncompressed_bytes','existing_durable_mismatches','missing_components']}))
print(json.dumps({'delta_sha256':sha(delta),'delta_bytes':delta.stat().st_size,'map_sha256':sha(OUT/'recovery_map.json'),'receipt_sha256':sha(OUT/'recovery_receipt.json')}))
