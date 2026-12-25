"""Audit genuine hosted fifteen-module backward evidence; execute no proof or network."""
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
def declaration_source(source):
    """Blank Lean comments while preserving line boundaries and quoted strings."""
    out, index, depth, quoted = [], 0, 0, False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair == '/-':
                depth += 1
                out.extend('  ')
                index += 2
            elif pair == '-/':
                depth -= 1
                out.extend('  ')
                index += 2
            else:
                out.append('\n' if char == '\n' else ' ')
                index += 1
        elif quoted:
            out.append(char)
            index += 1
            if char == '\\' and index < len(source):
                out.append(source[index])
                index += 1
            elif char == '"':
                quoted = False
        elif pair == '/-':
            depth = 1
            out.extend('  ')
            index += 2
        elif pair == '--':
            end = source.find('\n', index)
            end = len(source) if end < 0 else end
            out.extend(' ' * (end - index))
            index = end
        else:
            out.append(char)
            quoted = char == '"'
            index += 1
    assert depth == 0 and not quoted, 'closed source comments and strings'
    return ''.join(out)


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
assert p['module_count']==15 and sum(len(x['audited_endpoints']) for x in p['modules'])==35
assert len(p['dependencies'])==93 and len(p['accepted_research_modules'])==82 and len(p['accepted_phase_modules'])==7
assert r['exact_transitive_dependency_count']==186
assert r['accepted_dependencies']==p['dependencies'] and r['dependency_count']==93
assert r['original_job_provenance_only_dependencies']==p['original_job_provenance_only_dependencies']
assert r['provenance_only_objects_materialized']==r['provenance_only_native_stages']==0
assert p['original_job_provenance_only_dependencies']==[] and p['original_job_provenance_compatibility']=={}
assert p['schema']=='p196-r13-backward-boundary-repair-v2'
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
for collection,rows in [('accepted_research_objects',p['accepted_research_modules']),('accepted_phase_objects',p['accepted_phase_modules']),('accepted_sharp_guard_objects',[p['accepted_sharp_guard_module']]),('accepted_fourteenth_prefix_objects',p['accepted_fourteenth_prefix_modules'])]:
 states={x['module']:x for x in r[collection]}
 assert len(states)==len(rows)
 for row in rows:
  q=states[row['module']]
  assert q['current_native_stages']==0 and q['source_sha256']==row['source_sha256'] and q['object_sha256']==row['object_sha256']
assert r['accepted_research_native_stages_repeated']==r['accepted_phase_native_stages_repeated']==r['accepted_sharp_guard_native_stages_repeated']==0
assert r['prior_compilations_reused']==93
assert r['accepted_sharp_guard_objects'][0]['original_dependency_files_bound']==249
assert r['accepted_fourteenth_prefix_native_stages_repeated']==0
assert len(p['accepted_fourteenth_prefix_modules'])==3
assert r['prior_control_failure_preserved'] and r['prior_control_failure']==p['prior_control_failure']
with zipfile.ZipFile(archive) as z:
 previous={name:z.read('original_fourteenth_prefix_evidence/'+name) for name in p['prior_control_failure']['files']}
 for name,identity in p['prior_control_failure']['files'].items():
  assert len(previous[name])==identity['bytes'] and sha(previous[name])==identity['sha256']
  assert previous[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 prior=json.loads(previous['receipt.json']); prior_pins=json.loads(previous['pins.json'])
 pin=p['accepted_fourteenth_prefix_artifact']
 assert pin['run_id']==51693959393 and pin['artifact_id']==17811897390
 assert sha(previous['receipt.json'])==pin['receipt_sha256']
 assert sha(previous['pins.json'])==pin['pins_sha256']
 assert sha(previous['frozen_packet/runner.py'])==pin['runner_sha256']
 assert prior['status']=='FAILED' and prior['native_processes_started']==8
 assert [x['exit'] for x in prior['steps']]==[0]*7+[1]
 for i,row in enumerate(p['accepted_fourteenth_prefix_modules']):
  state=prior['modules'][i]
  assert state['module']==row['module'] and state['status']==row['module_status']
  assert state['source_sha256']==row['source_sha256']
  assert state['object_sha256_after_audit']==row['object_sha256'] and state['same_object']
  for phase in (['imported_audit'] if i==0 else ['compile','replay','imported_audit']):
   label=str(i).zfill(2)+'_'+row['module']+'_'+phase
   st=next(x for x in prior['steps'] if x['label']==label)
   log=z.read('original_fourteenth_prefix_evidence/logs/'+label+'.log')
   assert st['exit']==0 and st['status']=='PASSED' and not st['wall_timeout']
   assert sha(log)==st['log_sha256']
   if phase=='imported_audit':assert axioms(log.decode())==state['axioms']
  if i==0:
   historical=prior_pins['prior_compile_replay']
   old={name:z.read('original_fourteenth_prefix_evidence/original_candidate_evidence/'+name) for name in historical['files']}
   for name,identity in historical['files'].items():assert len(old[name])==identity['bytes'] and sha(old[name])==identity['sha256']
   old_report=json.loads(old['receipt.json'])
   assert old_report['status']=='FAILED' and [x['exit'] for x in old_report['steps']]==[0,0,1]
   assert 'object_sha256_after_audit' not in old_report['modules'][0]
   assert state['prior_native_stage_evidence']['original_successful_native_steps']==old_report['steps'][:2]
   assert state['prior_native_stage_evidence']['original_post_failed_audit_hash_recorded'] is False
   for st in old_report['steps'][:2]:assert sha(old['logs/'+st['label']+'.log'])==st['log_sha256']
assert r['prior_memory_failure_preserved'] and r['prior_memory_failure']==p['prior_memory_failure']
with zipfile.ZipFile(archive) as z:
 memory={name:z.read('frozen_packet/'+identity['path']) for name,identity in p['prior_memory_failure']['files'].items()}
 for name,identity in p['prior_memory_failure']['files'].items():
  assert len(memory[name])==identity['bytes'] and sha(memory[name])==identity['sha256']
  assert memory[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 original=json.loads(memory['receipt.json']);original_pins=json.loads(memory['pins.json'])
 memory_pin=p['accepted_research_artifacts']['accepted_fourteenth_completed']
 assert memory_pin['run_id']==51696656971 and memory_pin['artifact_id']==17813333648
 assert sha(memory['receipt.json'])==memory_pin['receipt_sha256'] and sha(memory['pins.json'])==memory_pin['pins_sha256']
 assert sha(memory['frozen_packet/runner.py'])==memory_pin['runner_sha256']
 assert original['status']=='FAILED' and original['native_processes_started']==25
 assert [step['exit'] for step in original['steps']]==[0]*24+[1]
 assert memory['logs/08_P196Research13.BFourteenthComplementaryGrowthPrefix_compile.log']==b'INTERNAL PANIC: out of memory\n'
 assert original['steps'][-1]['log_sha256']==sha(memory['logs/08_P196Research13.BFourteenthComplementaryGrowthPrefix_compile.log'])
 for name in ['receipt.json','pins.json']:
  assert z.read('original_research_evidence/accepted_fourteenth_completed/'+name)==memory[name]
 assert z.read('original_research_evidence/accepted_fourteenth_completed/runner.py')==memory['frozen_packet/runner.py']
 selected=[row for row in p['accepted_research_modules'] if row['artifact_label']=='accepted_fourteenth_completed']
 assert [row['module'] for row in selected]==[row['module'] for row in original_pins['modules'][1:8]]
 assert r['accepted_completed_but_unneeded_modules']==['P196Research13.BFourteenthNongrowthPrefixControl']
 for index,row in enumerate(selected,1):
  state,target=original['modules'][index],original_pins['modules'][index]
  assert state['module']==row['module']==target['module']
  assert state['status']==row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert state['same_object'] and all(state[key]==row['object_sha256'] for key in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
  assert row['source_sha256']==state['source_sha256']==target['source_sha256']
  current_source=(e/'frozen_packet'/row['source_file']).read_bytes()
  assert len(current_source)==row['source_bytes'] and sha(current_source)==row['source_sha256']
  binding=row['full_type_audit'];current_audit=(e/'frozen_packet'/binding['file']).read_bytes()
  assert len(current_audit)==binding['bytes']==target['audit_bytes'] and sha(current_audit)==binding['sha256']==target['audit_sha256']
  assert row['audited_endpoints']==target['audited_endpoints']
  for phase in ['compile','replay','imported_audit']:
   label=str(index).zfill(2)+'_'+row['module']+'_'+phase
   step=next(st for st in original['steps'] if st['label']==label)
   log=z.read('original_research_evidence/accepted_fourteenth_completed/logs/'+label+'.log')
   assert step['status']=='PASSED' and step['exit']==0 and not step['wall_timeout'] and step['limits']==p['resource_limits']
   assert sha(log)==step['log_sha256']
   if phase=='imported_audit':
    found=axioms(log.decode());assert found==state['axioms'] and set(found)==set(row['audited_endpoints'])
    assert all(set(v)<=set(p['allowed_axioms']) for v in found.values())
assert r['prior_center_failure_preserved'] and r['prior_center_failure']==p['prior_center_failure']
with zipfile.ZipFile(archive) as z:
 center={name:z.read('frozen_packet/'+identity['path']) for name,identity in p['prior_center_failure']['files'].items()}
 for name,identity in p['prior_center_failure']['files'].items():
  assert len(center[name])==identity['bytes'] and sha(center[name])==identity['sha256']
  assert center[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 original=json.loads(center['receipt.json']);original_pins=json.loads(center['pins.json'])
 pin=p['prior_center_failure']['artifact_pin']
 assert pin['run_id']==51700223923 and pin['artifact_id']==17814282946
 assert pin['source_commit']=='de0d6c209a2d0682ab293bf6ca00e8ac6af96a93'
 assert pin['zip_sha256']=='11954560e0584aaaed52bf03d3b25b9421121244661dc69b45743baef579791f'
 assert sha(center['receipt.json'])==pin['receipt_sha256'] and sha(center['pins.json'])==pin['pins_sha256']
 assert sha(center['frozen_packet/runner.py'])==pin['runner_sha256']
 assert original['status']=='FAILED' and original['native_processes_started']==10
 assert [step['exit'] for step in original['steps']]==[0]*9+[1]
 failed='03_P196Research13.BThirteenthComplementaryCenterSpec_compile'
 assert original['steps'][-1]['label']==failed
 assert sha(center['logs/'+failed+'.log'])==original['steps'][-1]['log_sha256']=='d2f0da13bdd02733f10f9e4db415f7fe0f5aa17460ad0d12b0f892f684e2d3a1'
 assert r['newly_completed_unused_interfaces']==[row['module'] for row in original_pins['modules'][:3]]
 assert r['newly_completed_unused_native_stages']==r['newly_completed_unused_objects_restored']==0
 for index,(target,state) in enumerate(zip(original_pins['modules'][:3],original['modules'][:3])):
  assert state['module']==target['module'] and state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert state['same_object'] and state['object_sha256_before_replay']==state['object_sha256_after_replay']==state['object_sha256_after_audit']
  source=(e/'frozen_packet'/target['source_file']).read_bytes()
  audit=(e/'frozen_packet'/target['audit_file']).read_bytes()
  assert sha(source)==target['source_sha256']==state['source_sha256'] and len(source)==target['source_bytes']
  assert sha(audit)==target['audit_sha256'] and len(audit)==target['audit_bytes']
  for phase in ['compile','replay','imported_audit']:
   label=str(index).zfill(2)+'_'+target['module']+'_'+phase
   step=next(x for x in original['steps'] if x['label']==label);log=center['logs/'+label+'.log']
   assert step['status']=='PASSED' and step['exit']==0 and not step['wall_timeout'] and step['limits']==p['resource_limits']
   assert sha(log)==step['log_sha256']
   if phase=='imported_audit':
    found=axioms(log.decode());assert found==state['axioms'] and set(found)==set(target['audited_endpoints'])
    assert all(set(xs)<=set(p['allowed_axioms']) for xs in found.values())
assert r['prior_history_acceptance']==p['prior_history_acceptance']
assert r['completed_history_native_stages_repeated']==r['completed_history_unused_objects_restored']==0
assert r['completed_history_inputs_selected']==['P196Research13.BOriginalTerminalWidthBounds','P196Research13.BDeltaOneFourteenthHistory']
with zipfile.ZipFile(archive) as z:
 history={name:z.read('frozen_packet/'+identity['path']) for name,identity in p['prior_history_acceptance']['files'].items()}
 for name,identity in p['prior_history_acceptance']['files'].items():
  assert len(history[name])==identity['bytes'] and sha(history[name])==identity['sha256']
  assert history[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 original_history=json.loads(history['receipt.json']);history_pins=json.loads(history['pins.json'])
 hp=p['accepted_research_artifacts']['accepted_fourteenth_history']
 assert hp==p['prior_history_acceptance']['artifact_pin'] and hp['run_id']==51702638104 and hp['artifact_id']==17815821404
 assert sha(history['receipt.json'])==hp['receipt_sha256'] and sha(history['pins.json'])==hp['pins_sha256']
 assert sha(history['frozen_packet/runner.py'])==hp['runner_sha256']
 assert original_history['status']=='FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED'
 assert original_history['all_requested_module_gates_passed'] and original_history['native_processes_started']==21
 assert [step['exit'] for step in original_history['steps']]==[0]*21
 for name in ['receipt.json','pins.json']:
  assert z.read('original_research_evidence/accepted_fourteenth_history/'+name)==history[name]
 assert z.read('original_research_evidence/accepted_fourteenth_history/runner.py')==history['frozen_packet/runner.py']
 selected=[row for row in p['accepted_research_modules'] if row['artifact_label']=='accepted_fourteenth_history']
 assert [row['module'] for row in selected]==r['completed_history_inputs_selected']
 for row in selected:
  index=next(i for i,t in enumerate(history_pins['modules']) if t['module']==row['module'])
  state,target=original_history['modules'][index],history_pins['modules'][index]
  assert state['status']==row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert state['same_object'] and all(state[key]==row['object_sha256'] for key in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
  assert row['source_sha256']==state['source_sha256']==target['source_sha256']
  binding=row['full_type_audit'];aud=(e/'frozen_packet'/binding['file']).read_bytes()
  assert len(aud)==binding['bytes']==target['audit_bytes'] and sha(aud)==binding['sha256']==target['audit_sha256']
  for phase in ['compile','replay','imported_audit']:
   label=str(index).zfill(2)+'_'+row['module']+'_'+phase
   step=next(st for st in original_history['steps'] if st['label']==label)
   log=z.read('original_research_evidence/accepted_fourteenth_history/logs/'+label+'.log')
   assert step['exit']==0 and step['status']=='PASSED' and not step['wall_timeout'] and step['limits']==p['resource_limits']
   assert sha(log)==step['log_sha256']
   if phase=='imported_audit':assert axioms(log.decode())==state['axioms']
assert r['prior_sharp_failure']==p['prior_sharp_failure']
assert r['original_sharp_aggregate_failure_preserved'] and r['accepted_from100_native_stages_repeated']==0
with zipfile.ZipFile(archive) as z:
 context={name:z.read('frozen_packet/'+identity['path']) for name,identity in p['prior_sharp_failure']['files'].items()}
 for name,identity in p['prior_sharp_failure']['files'].items():
  assert len(context[name])==identity['bytes'] and sha(context[name])==identity['sha256']
  assert context[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 orig,op=json.loads(context['receipt.json']),json.loads(context['pins.json'])
 pin=p['accepted_research_artifacts']['accepted_from100_width']
 assert pin==p['prior_sharp_failure']['artifact_pin'] and pin['run_id']==51705308456 and pin['artifact_id']==17817165879
 assert sha(context['receipt.json'])==pin['receipt_sha256']=='2c36a2f94fd8500589e54f887a1ffae8dd1d672f021382b42c881c99b74ce46d'
 assert sha(context['pins.json'])==pin['pins_sha256'] and sha(context['frozen_packet/runner.py'])==pin['runner_sha256']
 assert orig['status']=='FAILED' and orig['native_processes_started']==4 and [st['exit'] for st in orig['steps']]==[0,0,0,1]
 assert orig['phase']=='01_P196Research13.BOriginalTime113_compile' and not orig['all_requested_module_gates_passed']
 assert sha(context['logs/'+orig['phase']+'.log'])=='627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120'
 for name in ['receipt.json','pins.json']:assert z.read('original_research_evidence/accepted_from100_width/'+name)==context[name]
 assert z.read('original_research_evidence/accepted_from100_width/runner.py')==context['frozen_packet/runner.py']
 selected=[row for row in p['accepted_research_modules'] if row['artifact_label']=='accepted_from100_width']
 assert len(selected)==1 and selected[0]['module']=='P196Research13.BOriginalFrom100WidthBounds'
 row=selected[0];state,target=orig['modules'][0],op['modules'][0]
 assert state['status']==row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object']
 assert all(state[key]==row['object_sha256']=='8dc74fba4e28f8bfb4750f571ff7b068417c2f39f2c2ec756019ebb6c22d5039' for key in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
 source=(e/'frozen_packet'/row['source_file']).read_bytes();binding=row['full_type_audit'];audit=(e/'frozen_packet'/binding['file']).read_bytes()
 assert sha(source)==row['source_sha256']==target['source_sha256']==state['source_sha256'] and len(source)==row['source_bytes']
 assert sha(audit)==binding['sha256']==target['audit_sha256'] and len(audit)==binding['bytes']==target['audit_bytes']
 assert binding['typed_examples']==2 and target['audited_endpoints']==row['audited_endpoints']
 for phase,step in zip(['compile','replay','imported_audit'],orig['steps'][:3]):
  label='00_'+row['module']+'_'+phase;assert step['label']==label
  log=z.read('original_research_evidence/accepted_from100_width/logs/'+label+'.log')
  assert step['exit']==0 and step['status']=='PASSED' and not step['wall_timeout'] and step['limits']==p['resource_limits']
  assert sha(log)==step['log_sha256']
  if phase=='imported_audit':assert axioms(log.decode())==state['axioms'] and set(state['axioms'])==set(row['audited_endpoints'])
assert r['prior_sharp_acceptance']==p['prior_sharp_acceptance']
assert r['completed_sharp_native_stages_repeated']==r['completed_sharp_unused_objects_restored']==0
with zipfile.ZipFile(archive) as z:
 prior=p['prior_sharp_acceptance'];pin=prior['artifact_pin']
 assert pin['run_id']==51707712817 and pin['artifact_id']==17818100721
 assert pin['receipt_sha256']=='656b668d51b3d89d96ed2057cd24b66829bd7f3281a73c9c9de55a52d963a0c5'
 context={name:z.read('frozen_packet/'+identity['path']) for name,identity in prior['files'].items()}
 for name,identity in prior['files'].items():
  assert len(context[name])==identity['bytes'] and sha(context[name])==identity['sha256']
  assert context[name]==(e/'frozen_packet'/identity['path']).read_bytes()
 orig,op=json.loads(context['receipt.json']),json.loads(context['pins.json'])
 assert orig['status']=='SHARP_REMAINING_WIDTH_CONTROL_GATES_PASSED' and orig['native_processes_started']==33
 assert orig['all_requested_module_gates_passed'] and len(orig['modules'])==11
 assert [step['exit'] for step in orig['steps']]==[0]*33
 assert sha(context['pins.json'])==pin['pins_sha256'] and sha(context['frozen_packet/runner.py'])==pin['runner_sha256']
 for name in ['receipt.json','pins.json']:
  assert z.read('original_research_evidence/accepted_sharp_interfaces/'+name)==context[name]
 assert z.read('original_research_evidence/accepted_sharp_interfaces/runner.py')==context['frozen_packet/runner.py']
 selected=[row for row in p['accepted_research_modules'] if row['artifact_label']=='accepted_sharp_interfaces']
 assert [row['module'] for row in selected]==r['completed_sharp_inputs_selected'] and len(selected)==4
 assert sum(len(row['audited_endpoints']) for row in selected)==9
 for row in selected:
  index=next(i for i,target in enumerate(op['modules']) if target['module']==row['module'])
  target,state=op['modules'][index],orig['modules'][index]
  assert row['source_sha256']==target['source_sha256']==state['source_sha256']
  assert state['status']==row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert state['same_object'] and all(state[key]==row['object_sha256'] for key in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
  source=(e/'frozen_packet'/row['source_file']).read_bytes();binding=row['full_type_audit'];audit=(e/'frozen_packet'/binding['file']).read_bytes()
  assert len(source)==row['source_bytes'] and sha(source)==row['source_sha256']
  assert len(audit)==binding['bytes']==target['audit_bytes'] and sha(audit)==binding['sha256']==target['audit_sha256']
  for phase in ['compile','replay','imported_audit']:
   label=str(index).zfill(2)+'_'+row['module']+'_'+phase
   step=next(st for st in orig['steps'] if st['label']==label)
   log=z.read('original_research_evidence/accepted_sharp_interfaces/logs/'+label+'.log')
   assert step['status']=='PASSED' and step['exit']==0 and not step['wall_timeout'] and step['limits']==p['resource_limits']
   assert sha(log)==step['log_sha256']
   if phase=='imported_audit':assert axioms(log.decode())==state['axioms'] and set(state['axioms'])==set(row['audited_endpoints'])
assert r['prior_boundary_failure']==p['prior_boundary_failure'] and r['prior_boundary_failure_preserved']
assert r['original_boundary_failed_modules_reused']==r['original_boundary_native_stages_reused']==0
with zipfile.ZipFile(archive) as z:
 bf=p['prior_boundary_failure'];bp=bf['artifact_pin']
 assert bp['run_id']==51712209722 and bp['artifact_id']==17820040548 and bp['aggregate_status']=='FAILED'
 assert bp['zip_sha256']=='ff282309aea4b870c09c4a11ae60308021cb49cdda0ea43e540ab89794a13686'
 br={name:z.read('frozen_packet/'+i['path']) for name,i in bf['files'].items()}
 for name,i in bf['files'].items():
  assert len(br[name])==i['bytes'] and sha(br[name])==i['sha256']
  assert br[name]==(e/'frozen_packet'/i['path']).read_bytes()
 oldr,oldp=json.loads(br['receipt.json']),json.loads(br['pins.json'])
 assert sha(br['receipt.json'])==bp['receipt_sha256']=='1a04d49eaa0c7112874db374fd93948bd27f7615e0ce28baf69dcf4d8e17be11'
 assert sha(br['pins.json'])==bp['pins_sha256'] and sha(br['frozen_packet/runner.py'])==bp['runner_sha256']
 assert oldr['status']=='FAILED' and oldr['native_processes_started']==1 and [x['exit'] for x in oldr['steps']]==[1]
 assert oldr['phase']=='00_P196Research13.BThirteenthBackwardBoundarySpec_compile' and not oldr['all_requested_module_gates_passed']
 assert all(oldr[k]==0 for k in ['proof_module_compilations','mathematical_module_replays','imported_audit_compilations'])
 assert sha(br['logs/'+oldr['phase']+'.log'])=='97bc4b1056c1e5cb7b7733ded80283714e9494c85040109514bb47cd5e902180'
 candidate=br['frozen_packet/'+oldp['modules'][0]['source_file']]
 for f in p['boundary_source_repair']['replacements']:
  before,after=f['before'].encode(),f['after'].encode();assert candidate.count(before)==1;candidate=candidate.replace(before,after,1)
 assert candidate==(e/'frozen_packet'/p['modules'][0]['source_file']).read_bytes()
 assert sha(candidate)=='eed14b0538d7d8a645607db75e6d7970fa16b6848cf35b505ff95747f95a464a'
 assert p['modules'][1:]==oldp['modules'][1:]
 for x,y in zip(p['modules'],oldp['modules']):assert x['audit_sha256']==y['audit_sha256'] and x['audited_endpoints']==y['audited_endpoints']
 for k in ['dependencies','accepted_research_modules','accepted_phase_modules','accepted_sharp_guard_module','accepted_fourteenth_prefix_modules','runtime','resource_limits']:assert p[k]==oldp[k]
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
for name,h in p['prepared_files'].items():assert sha((e/'frozen_packet'/name).read_bytes())==h
states={x['module']:x for x in r['modules']};steps={x['label']:x for x in r['steps']}
assert len(states)==len(r['modules']) and len(steps)==len(r['steps'])
assert list(states)==[x['module'] for x in p['modules'][:len(states)]]
expected_labels=[str(i).zfill(2)+'_'+t['module']+'_'+phase for i,t in enumerate(p['modules']) for phase in ['compile','replay','imported_audit']]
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
 if state['status']!='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED':continue
 op='candidate_objects/'+m.replace('.','/')+'.olean';obj=(e/op).read_bytes()
 assert state['same_object'] and all(state[k]==sha(obj) for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
 names=[t['namespace']+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',declaration_source(src.decode()),re.M)]
 assert names==t['audited_endpoints']
 auditraw=(e/'frozen_packet'/t['audit_file']).read_bytes()
 assert len(auditraw)==t['audit_bytes'] and sha(auditraw)==t['audit_sha256']
 auditsource=auditraw.decode()
 assert re.findall(r'^import\s+([^\s]+)',auditsource,re.M)==[m]
 assert re.findall(r'^\s*#print\s+axioms\s+([^\s]+)\s*$',auditsource,re.M)==names
 assert len(re.findall(r'^\s*example\b',auditsource,re.M))==len(names)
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
 accepted.append(dict(module=m,module_status=state['status'],source_file_in_artifact='frozen_packet/'+t['source_file'],source_bytes=len(src),source_sha256=sha(src),object_file_in_artifact=op,object_bytes=len(obj),object_sha256=sha(obj),audit_file_in_artifact='frozen_packet/'+t['audit_file'],audit_bytes=len(auditraw),audit_sha256=sha(auditraw),audit_format='complete_typed_examples_and_print_axioms',audited_endpoints=names,axioms=state['axioms'],original_steps=passed,current_native_stages=0))
assert len(accepted)==sum(x['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' for x in states.values())
if run['conclusion']=='success':
 assert r['status']=='THIRTEENTH_BACKWARD_AND_EMPTY_SUFFIX_GATES_PASSED'
 assert len(accepted)==15 and len(allaxioms)==35 and len(steps)==45
 assert all(r[k]==15 for k in ['proof_module_compilations','mathematical_module_replays','imported_audit_compilations'])
 assert r['all_requested_module_gates_passed'] and r['native_processes_started']==45
 assert r['requested_backward_history_interfaces_verified'] and r['requested_ordered_word_and_residue_interfaces_verified']
 assert r['requested_empty_suffix_certificates_verified'] and not r['unconditional_fourteenth_branch_excluded']
else:
 assert r['status']=='FAILED' and not r['all_requested_module_gates_passed']
assert r['native_processes_started']==len(steps)
artifact_pin=dict(artifact_id=a.artifact,run_id=a.run,run_attempt=1,source_commit=a.commit,expected_conclusion=run['conclusion'],aggregate_status=r['status'],zip_sha256=ziphash,pins_sha256=sha(praw),receipt_sha256=sha(raw),runner_sha256=r['runner_sha256'])
review=dict(status='ORIGINAL_NATIVE_EVIDENCE_AUDIT_PASSED',scope='data-only inspection of genuine original logs and exact source/object bytes',reviewed_at_utc=datetime.now(timezone.utc).isoformat(),original_run_id=a.run,original_aggregate_status=r['status'],original_failure_preserved=r['status']=='FAILED',artifact_pin=artifact_pin,original_modules_accepted=len(accepted),original_native_steps_checked=len(steps),original_public_axiom_outputs=len(allaxioms),axioms=allaxioms,accepted_modules=accepted,new_native_processes=0,ref_mutations=0,p196_resolved=False,canonical_whole_project_pass=False)
(root/'evidence_review.json').write_text(json.dumps(review,indent=2)+'\n')
(root/'accepted_tuples.json').write_text(json.dumps(dict(artifact_pin=artifact_pin,modules=accepted),indent=2)+'\n')
print(json.dumps(dict(status=review['status'],accepted_modules=len(accepted),native_steps=len(steps),original_status=r['status'],review_sha256=sha((root/'evidence_review.json').read_bytes()))))
