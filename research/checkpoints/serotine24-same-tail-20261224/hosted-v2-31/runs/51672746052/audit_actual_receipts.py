#!/usr/bin/env python3
"""Read actual hosted receipts, files and journals; launch no proof program."""
from pathlib import Path
import hashlib,json,math,re,zipfile
ROOT=Path(__file__).resolve().parent
P=ROOT/'snapshot'
PREFIX='/workspace/scratch/ee28969dc423/evidence/continuation_v2_repair002_gate/'
MODULE='P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2'
SOURCE='8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
OBJECT='3573a339cc568f81de912a74345b4aa589ab30db3c18223859088a57c58c611a'
CONTROLLER='d97263d569355c8d49eada20c32352dc18d24490618bdac5c15f9a6fb6e743b6'
LIMITS={'address_space_bytes':3221225472,'cpu_seconds':1200,'threads':1,'wall_seconds':1200}
LEAN='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
CHECKER='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def local(path):
 assert path.startswith(PREFIX),path
 q=P/'gate'/path[len(PREFIX):]
 if not q.exists() and q.suffix=='.lean':q=Path(str(q)+'.txt')
 assert q.is_file() and not q.is_symlink(),q
 return q
archive=ROOT/'final_artifact.zip'
assert archive.stat().st_size==9320303 and sha(archive)=='0392cb43e94ce1193f80d010c6578f06714496603928e74820834749c1389b8b'
catalog=read(P/'artifact_manifest.json')
assert len(catalog['files'])==220
paths=set()
for row in catalog['files']:
 q=P/row['snapshot'];assert q.is_file() and not q.is_symlink()
 assert q.stat().st_size==row['bytes'] and sha(q)==row['sha256']
 assert not str(q).endswith('.lean');paths.add(row['snapshot'])
assert len(paths)==220
assert {str(q.relative_to(P)) for q in P.rglob('*') if q.is_file()}==paths|{'artifact_manifest.json'}
full=read(P/'gate/hosted_full_gate_acceptance.json')
assert full['status']=='FULL_GATE_PASS' and full['module']==MODULE
assert full['source_sha256']==SOURCE and full['object_sha256']==OBJECT and full['controller_sha256']==CONTROLLER
assert full['limits']==LIMITS and full['github_run_id']=='51672746052' and full['github_sha']=='dad91ef97b7d25f8e33ed56c49b45cba83eff277'
assert (full['accepted_compile_stages'],full['accepted_same_object_replay_stages'],full['accepted_audit_groups'],full['accepted_stage_count'])==(1,1,11,13)
assert full['old_proofs_rebuilt']==full['old_proofs_replayed']==0 and not full['separate_six_included']
assert sha(P/'gate/gate.py')==CONTROLLER
assert sha(P/'gate/input_manifest.json')=='a7884d25e9368d58a10624e8d48ec917d5dea21cf8b523d2037249e7e1067d56'
assert sha(P/'gate/endpoints.json')=='8d3b62e22757a77e4fdce0736bc5a111cac634d3a0d53baacc0206d92cba5cde'
source=P/'new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt'
obj=P/'new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.olean'
assert sha(source)==SOURCE and sha(obj)==OBJECT
assert sha(P/'gate/attempts/compile/attempt001/candidate.olean')==OBJECT
endpoints=full['endpoints'];assert len(endpoints)==len(set(endpoints))==31
assert read(P/'gate/endpoints.json')['endpoints']==endpoints
stages=['compile','replay']+['audit-group%02d'%i for i in range(11)]
assert set(full['receipts'])==set(stages)
allowed={'propext','Classical.choice','Quot.sound'}
summary=[];imported={};previous=None;snapshot_bytes=None
for index,stage in enumerate(stages):
 ref=full['receipts'][stage];receipt=local(ref['path']);assert sha(receipt)==ref['sha256'];d=read(receipt)
 assert d['stage']==stage and d['module']==MODULE and d['status']=='PASS' and d['returncode']==0
 assert d['native_processes_started']==1 and d['limits']==LIMITS and d['controller_sha256']==CONTROLLER
 assert d['execution_error'] is None and d['verification_errors']==[]
 for flag in ['timed_out','deadline_overrun','collection_deadline_overrun','postcheck_deadline_overrun']:assert d[flag] is False
 assert d['one_cpu_affinity']==[0] and d['environment']['LEAN_NUM_THREADS']==d['environment']['OMP_NUM_THREADS']=='1'
 assert d['source_before_sha256']==d['source_after_sha256']==d['snapshot_before_sha256']==d['snapshot_after_sha256']==SOURCE
 assert d['object_sha256']==OBJECT
 if stage!='compile':assert d['object_before_sha256']==d['object_after_sha256']==OBJECT
 before,after=local(d['inputs_before']['path']),local(d['inputs_after']['path'])
 assert sha(before)==d['inputs_before']['sha256']==sha(after)==d['inputs_after']['sha256']==full['input_snapshot_sha256']
 assert before.read_bytes()==after.read_bytes()
 if snapshot_bytes is None:snapshot_bytes=before.read_bytes()
 assert snapshot_bytes==before.read_bytes()
 log=local(d['log']);assert sha(log)==d['log_sha256'];text=log.read_text()
 assert not re.search(r'\b(sorryAx|error:|warning:)\b',text)
 symbols=endpoints if stage=='compile' else [] if stage=='replay' else endpoints[3*(index-2):3*(index-2)+3]
 assert d['symbols']==symbols
 if stage=='replay':assert d['command']==[CHECKER,MODULE] and text==''
 else:
  assert d['command'][0]==LEAN and '-j1' in d['command'] and '-DwarningAsError=true' in d['command']
  pairs=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
  axioms={n:[a.strip() for a in v.split(',') if a.strip()] for n,v in pairs}
  assert len(pairs)==len(axioms)==len(symbols) and set(axioms)==set(symbols)
  assert all(set(a)<=allowed for a in axioms.values()) and axioms==d['axioms']
  if stage.startswith('audit'):
   audit=local(d['audit_source']);assert sha(audit)==d['audit_source_sha256']
   expected='import '+MODULE+'\nset_option Elab.async false\n'+''.join('#print axioms '+s+'\n' for s in symbols)
   assert audit.read_text()==expected;imported.update(axioms)
 completion=receipt.parent/'completion.json';c=read(completion)
 assert c['status']=='PASS' and c['stage_receipt']==ref and c['object_sha256']==OBJECT and c['limits']==LIMITS
 inv=P/'gate/invocations'/('attempt%03d'%(index+1))
 observation=read(inv/('observed-stage-%02d.json'%index));final=read(inv/'final.json')
 assert observation['status']==final['status']=='STAGE_COMPLETIONS_OBSERVED'
 assert len(observation['stage_completions'])==1 and observation['stage_completions']==final['stage_completions']
 item=observation['stage_completions'][0]
 assert item['stage_receipt']==ref and sha(local(item['completion_receipt']['path']))==item['completion_receipt']['sha256']==sha(completion)
 assert final['stage_index']==index and final['github_run_id']=='51672746052' and final['controller_sha256']==CONTROLLER
 times=[d['stage_started_monotonic'],d['child_started_monotonic'],d['wait_started_monotonic'],d['child_collected_monotonic'],d['completed_monotonic'],c['validation_finished_monotonic']]
 if stage=='compile':times.append(c['promotion_finished_monotonic'])
 else:assert c['promotion_finished_monotonic'] is None
 times.extend([c['completed_monotonic'],item['observed_monotonic']])
 assert all(isinstance(t,(int,float)) and math.isfinite(t) for t in times) and times==sorted(times)
 deadline=d['stage_deadline_monotonic'];assert deadline-d['stage_started_monotonic']==1200
 assert c['stage_deadline_monotonic']==item['stage_deadline_monotonic']==deadline and times[-1]<=deadline
 if previous is not None:assert times[0]>previous
 previous=times[-1]
 summary.append({'stage':stage,'pid':d['child_pid'],'seconds_to_observation':times[-1]-times[0],'receipt_sha256':sha(receipt),'completion_sha256':sha(completion),'observed_journal_sha256':sha(inv/('observed-stage-%02d.json'%index)),'endpoints':symbols})
assert set(imported)==set(endpoints)
inputs=json.loads(snapshot_bytes);assert inputs['input_pair_count']==155 and len(inputs['imports'])==155
report={'schema':'p196-v2-repair002-actual-receipt-intake-v1','status':'ACTUAL_ALL13_SEALS_JOURNALS_IMPORTS_PASS',
 'reviewer':'/root/fullwidth_boundary actual outcome intake','run_id':51672746052,'job_id':159728878009,
 'source_sha256':SOURCE,'object_sha256':OBJECT,'module':MODULE,'controller_sha256':CONTROLLER,
 'acceptance_receipt_sha256':sha(P/'gate/hosted_full_gate_acceptance.json'),'artifact_id':17803657775,
 'original_artifact_sha256':sha(archive),'exact_archive_leaves':221,'source_bytes':source.stat().st_size,'object_bytes':obj.stat().st_size,
 'accepted_stages':13,'accepted_endpoints':31,'import_pairs':155,'pinned_input_files':len(inputs['files']),
 'all26_input_snapshots_identical':True,'actual_native_processes':13,'new_native_processes_during_intake':0,
 'old_proofs_rebuilt_or_replayed':0,'same_object_all_stages':True,'all_stage_deadlines_observed':True,
 'sum_seconds_to_observation':sum(s['seconds_to_observation'] for s in summary),'stages':summary,
 'imported_axioms':imported,'P196':'UNRESOLVED','prior_failures_remain_failures':[51660725300,51667654234]}
(ROOT/'actual_receipt_intake.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
carrier=ROOT/'verified_acceptance_carrier.zip'
with zipfile.ZipFile(carrier,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for path in sorted(P.rglob('*')):
  if path.is_file():
   rel=str(path.relative_to(P));i=zipfile.ZipInfo(rel,(2026,12,24,0,0,0));i.compress_type=zipfile.ZIP_DEFLATED;i.external_attr=0o100644<<16
   z.writestr(i,path.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(carrier) as z:
 assert len(z.namelist())==221
 for name in z.namelist():assert z.read(name)==(P/name).read_bytes()
print(json.dumps({'report_sha256':sha(ROOT/'actual_receipt_intake.json'),'status':report['status'],'object_sha256':OBJECT,'object_bytes':obj.stat().st_size,'pinned_inputs':len(inputs['files']),'total_stage_seconds':report['sum_seconds_to_observation'],'carrier_bytes':carrier.stat().st_size,'carrier_sha256':sha(carrier)}))
