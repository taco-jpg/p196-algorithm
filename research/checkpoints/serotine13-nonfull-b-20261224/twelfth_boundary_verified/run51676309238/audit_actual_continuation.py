"""Audit genuine selective hosted twelfth-continuation evidence; execute no proof or network."""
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
assert sha(praw)=='ed651df1d2ff3bfec83c2bc47f2c3ed4dbcae1a138b6b1b021b747675a9f8f49'
assert r['workflow_commit']==a.commit and str(r['workflow_run'])==str(a.run) and str(r['workflow_attempt'])=='1'
assert r['pins_sha256']==sha(praw)
assert r['runner_sha256']==sha((e/'frozen_packet/runner.py').read_bytes())=='1d23af27ed851f91a62a723c3c82b38455812b459ac058941961cd8f17eaa08f'
assert not r['canonical_whole_project_pass'] and not r.get('p196_proved_or_disproved',False)
assert not r['complete_certificate_verified']
assert p['module_count']==5 and sum(len(x['audited_endpoints']) for x in p['modules'])==24
assert len(p['dependencies'])==93 and len(p['accepted_research_modules'])==57 and len(p['accepted_phase_modules'])==7
assert r['exact_transitive_dependency_count']==157
for collection,rows in [('accepted_research_objects',p['accepted_research_modules']),('accepted_phase_objects',p['accepted_phase_modules'])]:
 states={x['module']:x for x in r[collection]}
 assert len(states)==len(rows)
 for row in rows:
  q=states[row['module']]
  assert q['current_native_stages']==0 and q['source_sha256']==row['source_sha256'] and q['object_sha256']==row['object_sha256']
assert r['accepted_research_native_stages_repeated']==r['accepted_phase_native_stages_repeated']==0
for key in ['compiler_sha256','checker_sha256','checker_source_commit']:
 assert r['runtime_reuse'][key]==p['runtime'][key]
with zipfile.ZipFile(archive) as z:
 members=[x.filename for x in z.infolist() if not x.is_dir()]
 assert len(members)==len(set(members))
 ex=json.loads((root/'extraction_receipt.json').read_text())
 assert {x['path'] for x in ex['members']}==set(members)
 for item in ex['members']:
  if item['extracted']:
   b=(e/item['path']).read_bytes()
   assert len(b)==item['bytes'] and sha(b)==item['sha256'] and b==z.read(item['path'])
for name,h in p['prepared_files'].items():assert sha((e/'frozen_packet'/name).read_bytes())==h
states={x['module']:x for x in r['modules']};steps={x['label']:x for x in r['steps']}
assert len(states)==len(r['modules']) and len(steps)==len(r['steps'])
assert list(states)==[x['module'] for x in p['modules'][:len(states)]]
accepted=[];allaxioms={};previous=None;checked_steps=[]
for st in r['steps']:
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
 if state['status']!='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED':continue
 op='candidate_objects/'+m.replace('.','/')+'.olean';obj=(e/op).read_bytes()
 assert state['same_object'] and all(state[k]==sha(obj) for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
 names=[t['namespace']+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',src.decode(),re.M)]
 assert names==t['audited_endpoints']
 assert (e/'frozen_packet'/t['audit_file']).read_text()=='import '+m+'\n'+''.join('#print axioms '+x+'\n' for x in names)
 passed=[]
 for phase in ['compile','replay','imported_audit']:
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
 accepted.append(dict(module=m,module_status=state['status'],source_file_in_artifact='frozen_packet/'+t['source_file'],source_bytes=len(src),source_sha256=sha(src),object_file_in_artifact=op,object_bytes=len(obj),object_sha256=sha(obj),audited_endpoints=names,axioms=state['axioms'],original_steps=passed,current_native_stages=0))
assert len(accepted)==sum(x['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' for x in states.values())
if run['conclusion']=='success':
 assert r['status']=='TWELFTH_BOUNDARY_PHASE_AND_CONTROL_CONTINUATION_PASSED'
 assert len(accepted)==5 and len(allaxioms)==24 and len(steps)==15
 assert all(r[k]==5 for k in ['proof_module_compilations','mathematical_module_replays','imported_audit_compilations'])
 assert r['all_requested_module_gates_passed'] and r['native_processes_started']==15
 assert r['twelfth_necessary_conditions_verified'] and r['finite_different_seed_control_verified']
 assert not r['twelfth_exclusion_claimed']
 assert not r['dependent_actual196_history_verified'] and r['original_twelfth_profiles_reused']
else:
 assert r['status']=='FAILED' and not r['all_requested_module_gates_passed']
assert r['native_processes_started']==len(steps)
artifact_pin=dict(artifact_id=a.artifact,run_id=a.run,run_attempt=1,source_commit=a.commit,expected_conclusion=run['conclusion'],aggregate_status=r['status'],zip_sha256=ziphash,pins_sha256=sha(praw),receipt_sha256=sha(raw),runner_sha256=r['runner_sha256'])
review=dict(status='ORIGINAL_NATIVE_EVIDENCE_AUDIT_PASSED',scope='data-only inspection of genuine original logs and exact source/object bytes',reviewed_at_utc=datetime.now(timezone.utc).isoformat(),original_run_id=a.run,original_aggregate_status=r['status'],original_failure_preserved=r['status']=='FAILED',artifact_pin=artifact_pin,original_modules_accepted=len(accepted),original_native_steps_checked=len(steps),original_public_axiom_outputs=len(allaxioms),axioms=allaxioms,accepted_modules=accepted,new_native_processes=0,ref_mutations=0,p196_resolved=False,canonical_whole_project_pass=False)
(root/'evidence_review.json').write_text(json.dumps(review,indent=2)+'\n')
(root/'accepted_tuples.json').write_text(json.dumps(dict(artifact_pin=artifact_pin,modules=accepted),indent=2)+'\n')
print(json.dumps(dict(status=review['status'],accepted_modules=len(accepted),native_steps=len(steps),original_status=r['status'],review_sha256=sha((root/'evidence_review.json').read_bytes()))))
