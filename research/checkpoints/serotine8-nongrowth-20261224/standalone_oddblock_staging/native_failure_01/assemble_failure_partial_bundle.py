#!/usr/bin/env python3
"""Original failed ZIP intake; no extraction of accepted imports or native calls."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile,zipfile
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
stage=cp/'standalone_oddblock_staging/native_failure_01'
original=stage/'serotine8_oddblock_51684199606_original.zip'
prefix='_temp/r8-oddblock-run/'
def ident(b):
 return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,b):
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def data(v):return (json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
with original.open('rb') as stream:sha=hashlib.file_digest(stream,'sha256').hexdigest()
assert sha=='02ef93988472871b692880292f9fdbc82c70286526c364fd36961dfd48d0673d'
assert original.stat().st_size==27202207
z=zipfile.ZipFile(original);names=set(z.namelist())
assert len(names)==len(z.infolist())==305
inventory=[]
for row in z.infolist():
 assert not row.is_dir() and not row.filename.startswith('/') and '..' not in Path(row.filename).parts
 with z.open(row) as f:member_sha=hashlib.file_digest(f,'sha256').hexdigest()
 inventory.append({'path':row.filename,'bytes':row.file_size,'sha256':member_sha,'zip_crc32':format(row.CRC,'08x')})
def read(path):return z.read(prefix+path)
control=json.loads(read('evidence/control.json'));result=json.loads(read('evidence/result.json'))
dm=json.loads(read('evidence/dependency_manifest.json'));snapshots=json.loads(read('evidence/snapshots.json'))
assert result['status']=='FAILED_NO_COHORT_ACCEPTANCE' and result['native_processes']==5
assert result['old_compiles']==result['old_replays']==0 and len(result['completed'])==2
assert control['original_module_count']==len(dm['module_bindings'])==86
assert ident(read('evidence/control.json'))['sha256']=='10edc14dc76a3aa7816979b5b7b2cf620d73bdfb81b732f89820ef8351b6a7a0'
assert ident(read('evidence/dependency_manifest.json'))['sha256']=='7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d'
assert ident(read('ImportedExpandedAudit.lean'))['sha256']=='c6734f1d81ffa2802995f86e499be862b54f1396f0b64cc9e1ba21d29e904eba'
old_pairs=0;present_traces=0
for row in dm['module_bindings']:
 source=read(row['source_path']);obj=read('work/new_lib/'+row['module'].replace('.','/')+'.olean')
 assert ident(source)['sha256']==row['source_sha256'] and len(source)==row['source_bytes']
 assert ident(obj)['sha256']==row['object_sha256'] and len(obj)==row['object_bytes']
 old_pairs+=1
 if row.get('trace_path') and prefix+row['trace_path'] in names:
  tb=read(row['trace_path']);assert ident(tb)['sha256']==row['trace_sha256'];present_traces+=1
entries={};bindings=[];records=[]
for target,completed in zip(control['targets'][:2],result['completed']):
 module=target['module'];rel=module.replace('.','/')
 source=read('work/new_sources/'+rel+'.lean');obj=read('work/new_lib/'+rel+'.olean')
 assert completed['module']==module and ident(source)['sha256']==target['sha256']==completed['source_sha256']
 assert ident(obj)['sha256']==completed['object_sha256'] and len(obj)==completed['object_bytes']
 assert completed['status']=='COMPILED_AND_OFFICIALLY_REPLAYED_EXPANDED_AUDIT_PENDING'
 entries['sources/'+rel+'.lean']=source;entries['lib/'+rel+'.olean']=obj;stages={}
 for name in ['compile','replay']:
  path='targets/'+module+'/evidence/'+name;receipt=read(path+'.json');log=read(path+'.log');r=json.loads(receipt)
  assert r['status']=='PASS' and r['exit_code']==0
  assert r['source_sha256']==target['sha256'] and r['object_sha256']==completed['object_sha256']
  assert r['log_sha256']==ident(log)['sha256'] and r['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
  if name=='replay':assert r['input_object_sha256']==completed['object_sha256']
  entries['original_receipts/'+path+'.json']=receipt;entries['original_receipts/'+path+'.log']=log
  stages[name]={'receipt_path':'original_receipts/'+path+'.json',**ident(receipt),'log_path':'original_receipts/'+path+'.log','log_sha256':ident(log)['sha256'],'seconds':r['seconds']}
  records.append({'module':module,**r})
 bindings.append({'module':module,'source_path':'sources/'+rel+'.lean','source_sha256':ident(source)['sha256'],'source_bytes':len(source),'object_path':'lib/'+rel+'.olean','object_sha256':ident(obj)['sha256'],'object_bytes':len(obj),'trace_path':None,'trace_status':'ABSENT_ORIGINAL_STANDALONE_OBJECT_NO_SYNTHETIC_TRACE','imports':target['imports'],'endpoints':target['endpoints'],'stages':stages,'status':'STRICT_COMPILE_OFFICIAL_REPLAY_PASS_EXPANDED_AUDIT_PENDING'})
witness=control['targets'][2];wmod=witness['module'];wrel=wmod.replace('.','/')
failed=json.loads(read('targets/'+wmod+'/evidence/compile.json'))
assert failed['status']=='TIMEOUT' and failed['exit_code']==124
assert failed['seconds']>=1200 and failed['source_sha256']==witness['sha256']
assert failed['log_sha256']==hashlib.sha256(b'').hexdigest()
assert read('targets/'+wmod+'/evidence/compile.log')==b''
assert prefix+'work/new_lib/'+wrel+'.olean' not in names
assert not any(n.startswith(prefix+'cohort_audit/') for n in names)
for path in ['evidence/control.json','evidence/result.json','evidence/progress.json','evidence/dependency_manifest.json','evidence/dependency-reuse.json','evidence/snapshots.json','evidence/preparation.json','targets/'+wmod+'/evidence/compile.json','targets/'+wmod+'/evidence/compile.log']:
 entries['original_receipts/'+path]=read(path)
entries['original_failed_source/'+wrel+'.lean']=read('work/new_sources/'+wrel+'.lean')
entries['ImportedExpandedAudit.lean']=read('ImportedExpandedAudit.lean')
hydration=[n for n in names if n.endswith('/r8-runtime-hydration.json')]
prep=[n for n in names if n.endswith('/r8-oddblock-preflight/evidence/preparation.json')]
assert len(hydration)==len(prep)==1
entries['original_receipts/runtime_hydration.json']=z.read(hydration[0])
entries['original_receipts/preflight_preparation.json']=z.read(prep[0])
job=(stage/'original_job.log').read_bytes()
assert ident(job)['sha256']=='362196716296820974c25df66734540e65f0f4f4b5b74d6e11f778a1a615f118'
assert b'c6a940f1a9061e8708ffe4574c0c6a091697019a' in job
entries['original_job.log']=job
manifest={'schema':'p196-original-actions-artifact-byte-inventory-v1','original_artifact_id':17808792532,'original_run':51684199606,'original_job':159766662734,'source_commit':'c6a940f1a9061e8708ffe4574c0c6a091697019a','original_zip':{'bytes':original.stat().st_size,'sha256':sha},'archive_members':inventory,'member_count':len(inventory),'status':'ALL_ORIGINAL_ZIP_MEMBERS_STREAM_HASHED_CRC_CHECKED_NO_EXTRACTION'}
entries['original_artifact_manifest.json']=data(manifest)
raw=io.BytesIO()
with gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0,compresslevel=9) as gz:
 with tarfile.open(fileobj=gz,mode='w|',format=tarfile.USTAR_FORMAT) as tar:
  for name,content in sorted(entries.items()):
   row=tarfile.TarInfo(name);row.size=len(content);row.mtime=row.uid=row.gid=0;row.uname=row.gname='';row.mode=0o644
   tar.addfile(row,io.BytesIO(content))
payload=raw.getvalue();assert len(payload)<3*1024*1024
bundle={'schema':'p196-original-two-partial-proof-cache-v1','status':'PARTIAL_STRICT_COMPILE_OFFICIAL_REPLAY_PASS_EXPANDED_AUDIT_PENDING','original_run':51684199606,'original_job':159766662734,'original_artifact_id':17808792532,'original_source_commit':'c6a940f1a9061e8708ffe4574c0c6a091697019a','original_artifact_sha256':sha,'original_control_sha256':result['control_sha256'],'original_native_processes':5,'successful_compile_replay_processes':4,'failed_native_processes':1,'module_count':2,'pending_endpoint_count':3,'full_unchanged_cohort_audit_endpoint_count':4,'full_unchanged_audit_sha256':control['audit']['sha256'],'bindings':bindings,'archive_members':[{'path':n,**ident(b)} for n,b in sorted(entries.items())],'files':{'original_partial_two_module_cache.tar.gz':ident(payload)},'old_compiles':0,'old_replays':0,'native_processes_in_this_intake':0,'expanded_audit_passed':False,'cohort_accepted':False,'no_synthetic_traces':True,'qualification':'Portable subset of actual original source/object/stage bytes. It is not the original Actions ZIP and is not a complete cohort acceptance.'}
assert ident(entries['original_failed_source/'+wrel+'.lean'])['sha256']==witness['sha256']
observed=0;index={x['path']:x for x in inventory}
for path,digest in snapshots.items():
 rel=path.removeprefix('/home/runner/work/')
 if rel in index:assert index[rel]['sha256']==digest;observed+=1
compile_axioms={}
import re
for binding in bindings:
 log=entries[binding['stages']['compile']['log_path']].decode()
 for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S):
  axioms=[x.strip() for x in body.replace('\n',' ').split(',') if x.strip()]
  assert set(axioms)<={'propext','Classical.choice','Quot.sound'};compile_axioms[name]=axioms
assert set(compile_axioms)=={ep for row in bindings for ep in row['endpoints']}
intake={'schema':'p196-oddblock-original-native-failure-intake-v1','status':'ORIGINAL_WITNESS_TIMEOUT_TWO_STRICT_REPLAYED_MODULES_FULL_AUDIT_PENDING','source_commit':'c6a940f1a9061e8708ffe4574c0c6a091697019a','run_id':51684199606,'job_id':159766662734,'artifact_id':17808792532,'original_archive':{'path':str(original),'sha256':sha,'bytes':original.stat().st_size,'member_count':len(inventory)},'control_sha256':result['control_sha256'],'result':{'member':prefix+'evidence/result.json',**ident(read('evidence/result.json'))},'progress':{'member':prefix+'evidence/progress.json',**ident(read('evidence/progress.json'))},'actual_native_processes':5,'passed_compilations':2,'passed_official_replays':2,'failed_compilations':1,'expanded_audit_executed':False,'cohort_accepted':False,'failed_module':wmod,'failed_stage':failed,'failed_compile_log_bytes':0,'actual_failed_declaration':'UNKNOWN_EMPTY_ORIGINAL_LOG','passed_bindings':bindings,'passed_stage_records':records,'source_compile_axiom_reports_only':compile_axioms}
intake.update({'original86_source_and_unified_object_pairs_verified':old_pairs,'original_genuine_trace_bindings':75,'original_trace_bytes_directly_present_in_zip':present_traces,'original_absent_trace_bindings':11,'snapshot_file_count':len(snapshots),'snapshot_members_directly_rechecked_in_zip':observed,'remaining_snapshot_qualification':'Packet files, original external archive, runtime files and hidden Lake trace/object members not separately transported by this Actions artifact remain bound by their original receipts; no new direct-byte validation is claimed for absent entries. All86 unified imported object copies and source pairs were verified above.','portable_partial_cache':bundle['files']['original_partial_two_module_cache.tar.gz'],'portable_archive_member_count':len(entries),'new_native_processes':0,'new_preparation_invocations':0,'new_remote_calls':0,'old_import_extractions':0,'source_repair_causality':'A structural clock replacement may remove an inspected reduction cost; the original empty timeout log does not identify the declaration.'})
save(stage/'original_artifact_manifest.json',data(manifest))
save(stage/'original_partial_two_module_cache.tar.gz',payload)
save(stage/'original_partial_two_module_cache_manifest.json',data(bundle))
save(stage/'artifact_intake.json',data(intake))
z.close()
print(json.dumps({'intake':ident(data(intake)),'portable_archive':ident(payload),'portable_manifest':ident(data(bundle)),'original_zip_members':len(inventory),'portable_members':len(entries),'old_pairs':old_pairs,'direct_traces':present_traces,'snapshot_count':len(snapshots),'snapshot_matches':observed,'native_processes':0,'preparation_invocations':0,'failure':{'module':wmod,'exit_code':failed['exit_code'],'seconds':failed['seconds']}}))

