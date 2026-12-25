"""Audit genuine hosted twenty-one-module evidence; execute no proof or network."""
from pathlib import Path
from datetime import datetime,timezone
import argparse,hashlib,json,re,zipfile
sha=lambda b:hashlib.sha256(b).hexdigest()
def axioms(text):
 p=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
 assert not p.sub('',text).strip()
 result={}
 for m in p.finditer(text):
  assert m[1] not in result
  result[m[1]]=[x.strip() for x in (m[2] or '').split(',') if x.strip()]
 return result
ap=argparse.ArgumentParser()
ap.add_argument('--directory',required=True);ap.add_argument('--commit',required=True)
ap.add_argument('--run',required=True,type=int);ap.add_argument('--job',required=True,type=int)
ap.add_argument('--artifact',required=True,type=int)
ap.add_argument('--expected-pins-sha256',required=True)
ap.add_argument('--expected-runner-sha256',required=True)
a=ap.parse_args();root=Path(a.directory).resolve();e=root/'evidence'
run=json.loads((root/'run_metadata.json').read_text())
jobs=json.loads((root/'jobs_metadata.json').read_text())
arts=json.loads((root/'artifact_metadata.json').read_text())
assert run['id']==a.run and run['head_sha']==a.commit and run['status']=='completed'
assert run['conclusion'] in ['success','failure'] and run['run_attempt']==1
assert len(jobs)==1 and jobs[0]['id']==a.job and jobs[0]['run_id']==a.run
assert jobs[0]['status']=='completed' and jobs[0]['conclusion']==run['conclusion']
art=next(x for x in arts if x['id']==a.artifact)
archive=root/('artifact'+str(a.artifact)+'.zip')
assert archive.stat().st_size==art['size_in_bytes']
ziphash=sha(archive.read_bytes());assert art['digest']=='sha256:'+ziphash
assert art['workflow_run']['id']==a.run and art['workflow_run']['head_sha']==a.commit
raw,praw=(e/'receipt.json').read_bytes(),(e/'pins.json').read_bytes()
r,p=json.loads(raw),json.loads(praw)
assert sha(praw)==a.expected_pins_sha256
assert r['workflow_commit']==a.commit and str(r['workflow_run'])==str(a.run) and str(r['workflow_attempt'])=='1'
assert r['pins_sha256']==sha(praw)
assert r['runner_sha256']==sha((e/'frozen_packet/runner.py').read_bytes())==a.expected_runner_sha256
assert not r['canonical_whole_project_pass'] and not r.get('p196_proved_or_disproved',False)
assert not r['complete_certificate_verified']
assert p['module_count']==21 and sum(len(x['audited_endpoints']) for x in p['modules'])==43
assert len(p['dependencies'])==93 and len(p['accepted_research_modules'])==68 and len(p['accepted_phase_modules'])==7
assert r['exact_transitive_dependency_count']==169
assert r['accepted_dependencies']==p['dependencies'] and r['dependency_count']==93
assert r['original_job_provenance_only_dependencies']==p['original_job_provenance_only_dependencies']
assert r['provenance_only_objects_materialized']==r['provenance_only_native_stages']==0
assert p['original_job_provenance_only_dependencies']==[] and p['original_job_provenance_compatibility']=={}
assert p['schema']=='p196-r13-fourteenth-audit-continuation-v3'
assert r['prior_restoration_failure_preserved'] and r['prior_restoration_failure']==p['prior_restoration_failure']
assert p['prior_restoration_failure']['run_id']==51690293759
assert p['prior_restoration_failure']['new_native_processes']==0 and p['prior_restoration_failure']['accepted_new_modules']==[]
assert r['required_original93_closure_bound'] is True
assert r['required_original93_pins_sha256']=='a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
provenance_checks=r['original_job_provenance_checks']
assert len(provenance_checks)==len(p['accepted_research_artifacts'])
assert {x['artifact_label'] for x in provenance_checks}==set(p['accepted_research_artifacts'])
for check in provenance_checks:
 assert check['original_pins_sha256']==p['accepted_research_artifacts'][check['artifact_label']]['pins_sha256']
 assert check['unused_original_provenance_only']==[] and check['unused_objects_materialized']==check['native_processes']==0
assert p['accepted_sharp_guard_module']['module']=='P196Research70.BSharpFrontierTime'
for collection,rows in [('accepted_research_objects',p['accepted_research_modules']),('accepted_phase_objects',p['accepted_phase_modules']),('accepted_sharp_guard_objects',[p['accepted_sharp_guard_module']])]:
 states={x['module']:x for x in r[collection]}
 assert len(states)==len(rows)
 for row in rows:
  q=states[row['module']]
  assert q['current_native_stages']==0 and q['source_sha256']==row['source_sha256'] and q['object_sha256']==row['object_sha256']
assert r['accepted_research_native_stages_repeated']==r['accepted_phase_native_stages_repeated']==r['accepted_sharp_guard_native_stages_repeated']==0
assert r['prior_compilations_reused']==76
assert r['accepted_sharp_guard_objects'][0]['original_dependency_files_bound']==249
for key in ['compiler_sha256','checker_sha256','checker_source_commit']:
 assert r['runtime_reuse'][key]==p['runtime'][key]
with zipfile.ZipFile(archive) as z:
 members=[x.filename for x in z.infolist() if not x.is_dir()]
 assert len(members)==len(set(members))
 ex=json.loads((root/'extraction_receipt.json').read_text())
 assert {x['path'] for x in ex['members']}==set(members)
 for item in ex['members']:
  original=z.read(item['path'])
  assert len(original)==item['bytes'] and sha(original)==item['sha256']
  if item['extracted']:
   b=(e/item['path']).read_bytes()
   assert b==original
partial=p['prior_compile_replay']; prior_raw={}
with zipfile.ZipFile(archive) as z:
 for name,identity in partial['files'].items():
  data=z.read('original_candidate_evidence/'+name)
  assert data==(e/'frozen_packet'/identity['path']).read_bytes()
  assert len(data)==identity['bytes'] and sha(data)==identity['sha256']
  prior_raw[name]=data
old_report=json.loads(prior_raw['receipt.json']); old_pins=json.loads(prior_raw['pins.json'])
old_pin=partial['artifact_pin']
assert old_pin['run_id']==51691883935 and old_pin['artifact_id']==17811735655
assert old_report['status']=='FAILED' and old_report['native_processes_started']==3
assert old_report['proof_module_compilations']==old_report['mathematical_module_replays']==1
assert old_report['imported_audit_compilations']==0
assert [x['exit'] for x in old_report['steps']]==[0,0,1]
assert old_report['modules'][0]['status']=='STARTING'
assert 'object_sha256_after_audit' not in old_report['modules'][0]
assert sha(prior_raw['receipt.json'])==old_pin['receipt_sha256']
assert sha(prior_raw['pins.json'])==old_pin['pins_sha256']
assert sha(prior_raw['frozen_packet/runner.py'])==old_pin['runner_sha256']
assert old_report['workflow_commit']==old_pin['source_commit']
assert str(old_report['workflow_run'])==str(old_pin['run_id'])
assert old_report['modules'][0]['object_sha256_before_replay']==partial['object_sha256']
assert old_report['modules'][0]['object_sha256_after_replay']==partial['object_sha256']
assert r['partial_compilations_reused']==r['partial_replays_reused']==1
assert r['prior_partial_native_stage_evidence']['original_successful_native_steps']==old_report['steps'][:2]
assert r['prior_partial_native_stage_evidence']['original_failed_imported_audit_step']==old_report['steps'][2]
assert r['prior_partial_native_stage_evidence']['original_post_failed_audit_hash_recorded'] is False
for stage in old_report['steps']:
 assert sha(prior_raw['logs/'+stage['label']+'.log'])==stage['log_sha256']
for name,h in p['prepared_files'].items():assert sha((e/'frozen_packet'/name).read_bytes())==h
states={x['module']:x for x in r['modules']};steps={x['label']:x for x in r['steps']}
assert len(states)==len(r['modules']) and len(steps)==len(r['steps'])
assert list(states)==[x['module'] for x in p['modules'][:len(states)]]
expected_labels=[str(i).zfill(2)+'_'+t['module']+'_'+phase for i,t in enumerate(p['modules']) for phase in (['imported_audit'] if i==0 else ['compile','replay','imported_audit'])]
assert list(steps)==expected_labels[:len(steps)]
accepted=[];allaxioms={};previous=None;checked_steps=[]
for st in r['steps']:
 candidates=[(i,t,ph) for i,t in enumerate(p['modules']) for ph in ['compile','replay','imported_audit'] if st['label']==str(i).zfill(2)+'_'+t['module']+'_'+ph]
 assert len(candidates)==1
 ix,target,phase=candidates[0];cmd=st['command'];module=target['module']
 if phase=='replay':
  assert len(cmd)==2 and Path(cmd[0]).name=='lean4checker' and cmd[1]==module
 else:
  assert Path(cmd[0]).name=='lean' and '-j1' in cmd and '-DwarningAsError=true' in cmd
  assert ('-o' in cmd)==(phase=='compile')
  if phase=='compile':
   assert cmd[-1].endswith(module.replace('.','/')+'.lean')
   assert cmd[cmd.index('-o')+1].endswith(module.replace('.','/')+'.olean')
 log=(e/'logs'/(st['label']+'.log')).read_bytes()
 assert sha(log)==st['log_sha256'] and st['limits']==p['resource_limits']
 assert all(st.get(k) for k in ['pid','cwd','environment','requested_at_utc','started_at_utc','finished_at_utc'])
 start,finish=datetime.fromisoformat(st['started_at_utc']),datetime.fromisoformat(st['finished_at_utc'])
 assert start<=finish and (previous is None or previous<=start);previous=finish
 assert all(st['environment'][k]=='1' for k in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE'])
 assert ':' not in st['environment']['LEAN_PATH'] and st['environment']['LEAN_SYSROOT']
 checked_steps.append(st)
for index,t in enumerate(p['modules']):
 m=t['module']
 if m not in states:continue
 state=states[m];src=(e/'frozen_packet'/t['source_file']).read_bytes()
 assert len(src)==t['source_bytes'] and sha(src)==t['source_sha256']==state['source_sha256']
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',src.decode())
 if state['status'] not in ['COMPILE_REPLAY_IMPORTED_AUDIT_PASSED','PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED']:continue
 op='candidate_objects/'+m.replace('.','/')+'.olean';obj=(e/op).read_bytes()
 assert state['same_object'] and state['object_sha256_after_audit']==sha(obj)
 if index==0:
  assert state['status']=='PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED'
  assert state['compile_mode']=='reuse_prior_compile_replay' and state['current_native_stages']==1
  assert state['current_compile_processes']==state['current_replay_processes']==0
  assert state['restored_object_sha256']==sha(obj)==partial['object_sha256']
  assert len(obj)==partial['object_bytes']==203224
  assert state['prior_native_stage_evidence']==r['prior_partial_native_stage_evidence']
  assert state['prior_native_stage_evidence']['artifact_pin']==old_pin
 else:
  assert state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert all(state[k]==sha(obj) for k in ['object_sha256_before_replay','object_sha256_after_replay'])
 names=[t['namespace']+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',src.decode(),re.M)]
 assert names==t['audited_endpoints']
 auditraw=(e/'frozen_packet'/t['audit_file']).read_bytes()
 assert len(auditraw)==t['audit_bytes'] and sha(auditraw)==t['audit_sha256']
 auditsource=auditraw.decode()
 assert re.findall(r'^import\s+([^\s]+)',auditsource,re.M)==[m]
 assert re.findall(r'^\s*#print\s+axioms\s+([^\s]+)\s*$',auditsource,re.M)==names
 assert len(re.findall(r'^\s*example\b',auditsource,re.M))==len(names)
 passed=[]
 for phase in (['imported_audit'] if index==0 else ['compile','replay','imported_audit']):
  label=str(index).zfill(2)+'_'+m+'_'+phase;st=steps[label];log=(e/'logs'/(label+'.log')).read_bytes()
  assert st['status']=='PASSED' and st['exit']==0 and not st['wall_timeout']
  cmd=st['command']
  if phase=='replay':assert len(cmd)==2 and Path(cmd[0]).name=='lean4checker' and cmd[1]==m
  else:
   assert Path(cmd[0]).name=='lean' and '-j1' in cmd and '-DwarningAsError=true' in cmd
   assert ('-o' in cmd)==(phase=='compile')
   if phase=='compile':
    assert cmd[-1].endswith(m.replace('.','/')+'.lean') and cmd[cmd.index('-o')+1].endswith(m.replace('.','/')+'.olean')
   else:
    found=axioms(log.decode())
    assert found==state['axioms'] and set(found)==set(names)
    assert all(set(xs)<=set(p['allowed_axioms']) for xs in found.values())
    assert not set(found).intersection(allaxioms);allaxioms.update(found)
  passed.append(st)
 accepted.append(dict(historical_compile_replay_evidence=state.get('prior_native_stage_evidence'),module=m,module_status=state['status'],source_file_in_artifact='frozen_packet/'+t['source_file'],source_bytes=len(src),source_sha256=sha(src),object_file_in_artifact=op,object_bytes=len(obj),object_sha256=sha(obj),audit_file_in_artifact='frozen_packet/'+t['audit_file'],audit_bytes=len(auditraw),audit_sha256=sha(auditraw),audit_format='complete_typed_examples_and_print_axioms',audited_endpoints=names,axioms=state['axioms'],original_steps=passed,current_native_stages=0))
assert len(accepted)==sum(x['status'] in ['COMPILE_REPLAY_IMPORTED_AUDIT_PASSED','PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED'] for x in states.values())
if run['conclusion']=='success':
 assert r['status']=='FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED'
 assert len(accepted)==21 and len(allaxioms)==43 and len(steps)==61
 assert r['proof_module_compilations']==r['mathematical_module_replays']==20 and r['imported_audit_compilations']==21
 assert r['all_requested_module_gates_passed'] and r['native_processes_started']==61
 assert r['fourteenth_requested_interfaces_verified'] and r['conditional_actual196_history_interfaces_verified']
 assert r['local_prefix_control_interfaces_verified'] and not r['unconditional_fourteenth_branch_excluded']
else:
 assert r['status']=='FAILED' and not r['all_requested_module_gates_passed']
assert r['native_processes_started']==len(steps)
artifact_pin=dict(artifact_id=a.artifact,run_id=a.run,run_attempt=1,source_commit=a.commit,expected_conclusion=run['conclusion'],aggregate_status=r['status'],zip_sha256=ziphash,pins_sha256=sha(praw),receipt_sha256=sha(raw),runner_sha256=r['runner_sha256'])
review=dict(status='ORIGINAL_NATIVE_EVIDENCE_AUDIT_PASSED',scope='data-only inspection of genuine original logs and exact source/object bytes',reviewed_at_utc=datetime.now(timezone.utc).isoformat(),original_run_id=a.run,original_aggregate_status=r['status'],original_failure_preserved=r['status']=='FAILED',artifact_pin=artifact_pin,original_modules_accepted=len(accepted),original_native_steps_checked=len(steps),original_public_axiom_outputs=len(allaxioms),axioms=allaxioms,accepted_modules=accepted,new_native_processes=0,ref_mutations=0,p196_resolved=False,canonical_whole_project_pass=False)
(root/'evidence_review.json').write_text(json.dumps(review,indent=2)+'\n')
(root/'accepted_tuples.json').write_text(json.dumps(dict(artifact_pin=artifact_pin,modules=accepted),indent=2)+'\n')
print(json.dumps(dict(status=review['status'],accepted_modules=len(accepted),native_steps=len(steps),original_status=r['status'],review_sha256=sha((root/'evidence_review.json').read_bytes()))))
