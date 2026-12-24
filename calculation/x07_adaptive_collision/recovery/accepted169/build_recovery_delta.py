from pathlib import Path
from collections import Counter
import hashlib,json,zipfile

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'durable_delta';OUT.mkdir(exist_ok=True)
OLD=Path('/dev/shm/repo_survey-accepted137-recovery-5c8c')
PREV_MAP=OLD/'durable_delta/recovery_map.json'
PATHS={
 'base':OLD/'durable_accepted123_base.zip',
 'history':Path('/dev/shm/repo_survey-four-step-5c8c/history_local_verification_5472258e.zip'),
 'delta137':OLD/'durable_delta/accepted137_delta.zip',
 'r304':Path('/dev/shm/repo_survey-r304-5c8c/checkpoint2/regular_r304_local_evidence.zip'),
 'numeric':Path('/dev/shm/p196_numeric_carry_5c8c/numeric_carry_cuts_verified.zip'),
 'r20':Path('/dev/shm/p196_regular_scale_5c8c/regular_step_barrier_object.zip'),
 'intake169':ROOT/'original169_intake.zip',
 'original169':ROOT/'original169_dependencies.zip'}

def hash_stream(src):
 h=hashlib.sha256();n=0
 while True:
  b=src.read(1048576)
  if not b:break
  h.update(b);n+=len(b)
 return h.hexdigest(),n

def file_hash(p):
 with p.open('rb') as f:return hash_stream(f)

def member_hash(z,n):
 with z.open(n) as f:return hash_stream(f)

def dump(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

assert file_hash(PREV_MAP)[0]=='0a05d2c44b486163293f4abea598c5a42aa18af939f361339109b5aded36baac'
prev=json.loads(PREV_MAP.read_text())
archives={k:prev['archives'][k] for k in ['base','history']}
archives['delta137']={**prev['archives']['delta'],'commit':'5f2e16bc0f1a3b957b30de243754992781855975'}
archives.update({
 'r304':{'sha256':'8708639bf02f60ead1976c03cc33884da703e4cd4a61ea1add87d89942a55819','git_blob_sha':'9132c405420a443e31f3214e2d0461458f151f4c','commit':'603ed8e54eecaa1d7fc15f6c37ae4feff79979b8','path':'calculation/x07_adaptive_collision/verification/regular_r304_checkpoint2/regular_r304_local_evidence.zip'},
 'numeric':{'sha256':'d2ae7a2e47e4f5996041cdd8734e7ec607c2dda825a68cf8a4300cd9d8a93a48','git_blob_sha':'c2033172dad697b360e42987487d8b4a510d5e47','commit':'5f293741f344d35b0d46ab90bd278cdbbf8ccb64','path':'calculation/x07_adaptive_collision/verification/NumericCarryCuts/source_object_and_original_receipts.zip'},
 'r20':{'sha256':'e8f6f23dc7ceb6d20c4ae7bfbdf9ef4c22c60c253c43b960c10debe7eb8d8a69','git_blob_sha':'2d010624367daf77c981b89760b6f2d0260336b9','commit':'5f293741f344d35b0d46ab90bd278cdbbf8ccb64','path':'calculation/x07_adaptive_collision/verification/CoupledRegularStepBarrier/source_and_object.zip'},
 'intake169':{'sha256':'7b5762c671406b114431efe09e1616d54683b472ac3ac1fed64a955993254ef6','run_id':51606578359,'job_id':159508090304,'artifact_id':17776024806,'path':'calculation/x07_adaptive_collision/recovery/accepted169/original169_intake.zip'}})
original_pin={'sha256':'a8dd057c3ac6bfea19f86baf1217ba3a70030bbbda8088d271560a89f7facfc1','source_commit':'faa137835c6a89f9df933621c4746b46d7e8a238','run_id':51604659277,'artifact_id':17774994393}
for key,p in PATHS.items():
 pin=original_pin if key=='original169' else archives[key]
 h,n=file_hash(p);assert h==pin['sha256'],key;pin['bytes']=n
 if 'git_blob_sha' in pin:
  g=hashlib.sha1();g.update(('blob '+str(n)+'\0').encode())
  with p.open('rb') as src:
   while True:
    b=src.read(1048576)
    if not b:break
    g.update(b)
  assert g.hexdigest()==pin['git_blob_sha'],key

zs={k:zipfile.ZipFile(p) for k,p in PATHS.items()}
try:
 for k,z in zs.items():assert len(z.namelist())==len(set(z.namelist())),k
 zi=zs['intake169'];zo=zs['original169']
 raw=zi.read('original/manifest.json');assert hashlib.sha256(raw).hexdigest()=='c055468d173aceaaf3edcf234117d5f473f1f94c51b5af8da3a719721f85fae0'
 assert zo.read('manifest.json')==raw
 target=json.loads(raw);assert target['module_count']==305 and target['gate_status']=='passed'
 assert not target['missing_objects'] and not target['missing_sources']
 expected={f['path']:f for m in target['modules'] for f in m['files']};assert len(expected)==915
 old={f['path']:f for f in prev['files']};assert len(old)==819
 recovery=[];counts=Counter()
 for n,f in old.items():
  assert n in expected and expected[n]['sha256']==f['sha256'] and expected[n]['bytes']==f['bytes'],n
  key='delta137' if f['archive']=='delta' else f['archive']
  assert member_hash(zs[key],f['member'])==(f['sha256'],f['bytes']),n
  recovery.append({**f,'archive':key});counts[key]+=1
 # Index only existing durable new-module payloads. Their old verification
 # receipts remain unchanged; acceptance derives from the original169 gate.
 index={}
 for key in ['r304','numeric','r20']:
  for n in zs[key].namelist():
   if n.endswith(('.lean','.olean','.trace')):
    h,size=member_hash(zs[key],n);index.setdefault((h,size),[]).append((key,n))
 for n,f in sorted(expected.items()):
  if n in old:continue
  hits=index.get((f['sha256'],f['bytes']),[])
  if hits:key,member=hits[0]
  else:
   key='delta169';member=n
   assert member_hash(zo,n)==(f['sha256'],f['bytes']),n
  counts[key]+=1;recovery.append({**f,'archive':key,'member':member})
 assert counts=={'base':777,'history':15,'delta137':27,'r304':60,'numeric':1,'r20':2,'delta169':33},counts
 norm=json.loads((ROOT/'numeric_source_normalization.json').read_text())
 assert norm['local_source_sha256']=='8dbd6aec8804a2d21bbb13808b1284639a8060f8248c9a3fa52f5cc5ea3b3997'
 assert norm['hosted_source_sha256']=='42e0e92af8edd49e92437ba339eb0111bea811a635a30c9fa1576477c545d17f'
 hosted=zo.read('lean/P196/X07AdaptiveZeros/NumericCarryCuts.lean')
 local=Path('/dev/shm/p196_numeric_carry_5c8c/lean/P196/X07AdaptiveZeros/NumericCarryCuts.lean').read_bytes()
 assert local.endswith(b'\n\n') and hosted==local[:-1]
 delta=OUT/'accepted169_delta.zip'
 with zipfile.ZipFile(delta,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as zd:
  for f in recovery:
   if f['archive']!='delta169':continue
   with zo.open(f['member']) as src,zd.open(f['member'],'w') as dst:
    while True:
     b=src.read(1048576)
     if not b:break
     dst.write(b)
 metadata=[]
 for n in ['manifest.json','kernel-replay-ok.json','native_replay_ledger_binding.json','verification.json','project.registry.json','lean/lean-toolchain']:
  b=zi.read('original/'+n);assert zo.read(n)==b,n
  metadata.append({'output_path':n,'archive':'intake169','member':'original/'+n,'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)})
 expected_meta={'manifest.json':'c055468d173aceaaf3edcf234117d5f473f1f94c51b5af8da3a719721f85fae0','kernel-replay-ok.json':'c5fce3fb0cfbd085d2b30d9d7bab522751556b93546b016a162ab0cac7aba4e7','native_replay_ledger_binding.json':'7dca75bfde2104e8b42d32cbb907fbebc335a4470a4efe1350d164f61aca4c11','verification.json':'94b2682ca0f97a14f6fdaca979a9c021fcdfbe84ce1abb9321a98ff171561bcc'}
 for f in metadata:
  if f['output_path'] in expected_meta:assert f['sha256']==expected_meta[f['output_path']]
 binding=json.loads(zi.read('original/native_replay_ledger_binding.json'))
 assert binding['entries_created_or_modified'] is False and binding['accepted_selected_modules']==169
 assert binding['source_commit']==original_pin['source_commit'] and binding['run_id']==str(original_pin['run_id'])
 assert binding['ledger_sha256']==expected_meta['kernel-replay-ok.json'] and binding['report_sha256']==expected_meta['verification.json']
 h,n=file_hash(delta);archives['delta169']={'sha256':h,'bytes':n,'path':'calculation/x07_adaptive_collision/recovery/accepted169/accepted169_delta.zip'}
 recovery.sort(key=lambda f:f['path'])
 result={'schema':1,'status':'EXACT_ORIGINAL169_CLOSURE_RECOVERABLE','original_source_commit':original_pin['source_commit'],'original_run_id':original_pin['run_id'],'toolchain':'leanprover/lean4:v4.19.0','selected_modules':169,'closure_modules':305,'closure_files':915,'previous_recovery':{'commit':'5f2e16bc0f1a3b957b30de243754992781855975','path':'calculation/x07_adaptive_collision/recovery/accepted137/recovery_map.json','sha256':'0a05d2c44b486163293f4abea598c5a42aa18af939f361339109b5aded36baac','unchanged_files':819},'archives':archives,'original_dependency_archive':original_pin,'files':recovery,'original_metadata':metadata,'original_binding':binding,'numeric_source_normalization':{**norm,'documented_checkpoint':'f4d79f40b43daf42120f8c4ea9f3328d7b1897cf','recovery_policy':'Use the exact hosted169 source bytes, without relabeling or modifying the original local source/receipt.'},'missing_components':[],'proof_processes_started':0,'active_lean_objects_restored':False,'native_ledger_entries_created_or_modified':False}
 dump(OUT/'recovery_map.json',result)
 with zipfile.ZipFile(delta) as zd:
  assert len(zd.namelist())==33
  for f in recovery:
   z=zd if f['archive']=='delta169' else zs[f['archive']]
   assert member_hash(z,f['member'])==(f['sha256'],f['bytes']),f['path']
 receipt={'schema':1,'status':'PASS_EXACT_BYTE_RECOVERY_ONLY','recovery_map_sha256':file_hash(OUT/'recovery_map.json')[0],'generator_sha256':file_hash(Path(__file__))[0],'closure_modules':305,'closure_files_checked':915,'original_metadata_files_checked':6,'file_origin_counts':dict(counts),'new_delta_file_count':33,'new_delta_files_by_suffix':dict(Counter(Path(x['path']).suffix for x in recovery if x['archive']=='delta169')),'new_delta_uncompressed_bytes':sum(x['bytes'] for x in recovery if x['archive']=='delta169'),'new_object_bytes_duplicated':0,'all32_new_objects_reused_exactly':True,'original_binding':binding,'numeric_source_normalization':norm,'missing_components':[],'proof_processes_started':0,'proofs_recompiled':0,'proofs_replayed':0,'active_lean_objects_restored':False,'native_ledger_entries_created_or_modified':False,'limitation':'Exact recovery of existing accepted169 bytes only. Original local receipts retain their original verification statuses; acceptance derives from the unchanged official169 report and ledger.'}
 dump(OUT/'recovery_receipt.json',receipt)
 print(json.dumps({'status':receipt['status'],'counts':dict(counts),'delta_files':33,'delta_sha256':file_hash(delta)[0],'delta_bytes':delta.stat().st_size,'map_sha256':receipt['recovery_map_sha256'],'receipt_sha256':file_hash(OUT/'recovery_receipt.json')[0],'missing_components':[]}))
finally:
 for z in zs.values():z.close()
