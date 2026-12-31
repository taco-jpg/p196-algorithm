#!/usr/bin/env python3
"""Pure, explicit namespace-repair successor. Never invokes Lean or its checker."""
from pathlib import Path
import ast,copy,difflib,hashlib,json,os
W=Path(__file__).resolve().parent
O=W.parent/'root110-six-continuations-native-v1'
L=W.parent.parent
REPAIR=L/'p196-root111-59514selected-qualified-repair-5c8c105226cc'
PEER=L/'p196-root111-59514-selected-namespace-delta-review-5c8c105226cc'
R=Path('/dev/shm/p196-5c8c-root111-six-continuations-v2')
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def fp(p):return pin(Path(p).read_bytes())
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def put(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,('Prepared bytes differ',str(p))
 else:p.write_bytes(b)
 return dict(relative_path=rel,**pin(b))
def obj(rel,v):return put(rel,(json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode())
def cp(p,rel):return put(rel,Path(p).read_bytes())
assert os.sched_getaffinity(0)=={6}
assert not (W/'controls/config.json').exists() and not R.exists()
oldc=json.loads((O/'controls/config.json').read_bytes())
oldm=json.loads((O/'controls/manifest.json').read_bytes())
assert fp(O/'controls/manifest.json')['git_blob']=='6c8165d25fa2d011465d1b2c206baed66225422c'
oldfiles={x['relative_path']:x for x in oldm['files']}
assert len(oldfiles)==155
for rel,p in oldfiles.items():assert fp(O/rel)==normal(p),rel
skip={'controls/config.json','controls/common.py','controls/ram_guard.py','controls/source_peer.py','stage/restoration.json','readiness.json','readiness_attempt01.json','prepare_metadata.py','make_controls.py','control_adaptation.json','control_adaptation.diff','README.md'}
for rel,p in oldfiles.items():
 if rel not in skip:cp(O/rel,rel)
for name in ['controls/config.json','controls/manifest.json','controls/common.py','controls/source_peer.py','controls/ram_guard.py','control_adaptation.json','control_adaptation.diff','README.md','prepare_metadata.py','make_controls.py','readiness.json','stage/restoration.json']:
 cp(O/name,'reference/previous_six/'+name)
for p in sorted(REPAIR.rglob('*')):
 if p.is_file():cp(p,'input/namespace_repair/'+str(p.relative_to(REPAIR)))
for p in sorted(PEER.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:cp(p,'peers/namespace_delta/'+str(p.relative_to(PEER)))
assert fp(PEER/'path_map.json')['git_blob']=='a4f8031b0c7fb8bb69f46f2e4f12b1ac6ffd8922'
assert fp(REPAIR/'BFiveNineFiveFourteenSelectedReturn.lean')['git_blob']=='fc08f9bf778b00784eaafe8d9f12c18f48339d93'
assert fp(REPAIR/'BFiveNineFiveFourteenSelectedReturn.full3.audit.lean')['git_blob']=='6662a00150b07e9a56c25a979046644ab8d9f034'
plan=json.loads((REPAIR/'dependency_plan.json').read_bytes())
original_plan=json.loads((O/oldc['targets'][0]['source_plan_path']).read_bytes())
pc,pn=copy.deepcopy(original_plan),copy.deepcopy(plan)
for z in (pc,pn):z['target'].pop('source');z['target'].pop('audit')
assert pc==pn
first=oldc['targets'][0]
for kind in ('source','audit'):
 source=REPAIR/('BFiveNineFiveFourteenSelectedReturn'+('.lean' if kind=='source' else '.full3.audit.lean'))
 # The original candidate remains in the complete repair packet and old context.
 dest=W/first[kind+'_path'];assert fp(dest)==normal(first[kind]);dest.write_bytes(source.read_bytes())
 assert fp(dest)==normal(plan['target'][kind])
selected_plan=cp(REPAIR/'dependency_plan.json','input/source_plans/59514selected.namespace_v2.json')
attempt=O/'stage/attempts/BFiveNineFiveFourteenSelectedReturn/attempt01'
failure={str(p.relative_to(attempt)):cp(p,'input/failed_original_attempt/'+str(p.relative_to(attempt))) for p in sorted(attempt.rglob('*')) if p.is_file()}
outcome=json.loads((attempt/'outcome.json').read_bytes());action=json.loads((attempt/'strict-build.json').read_bytes())
assert outcome['status']=='FAILED_PRESERVED' and outcome['actions']==[action]
assert action['name']=='strict-build' and action['exit_code']==1 and action['status']=='failed' and not action['wall_timeout']
assert action['log_sha256']==fp(attempt/'strict-build.log')['sha256']=='2e086dd74deeec6f157a033c3cdecc26bf9f22dc83f50c9a5f3c76b943d2ca6b'
assert not (O/'stage/accepted.json').exists() and not (O/'stage/completion.json').exists()
assert [p.name for p in (O/'stage/attempts').iterdir()]==['BFiveNineFiveFourteenSelectedReturn']
raw=Path(oldc['ram_stage'])/'lib/P196/Direct196Overflow/BFiveNineFiveFourteenSelectedReturn.olean'
capture=obj('input/original_failure_capture.json',dict(schema='p196.six-continuations.original-failure-capture.v1',original_root=str(O),original_session=80385,status='FAILED_PRESERVED',actual_actions=1,passed_actions=0,later_targets={t['module']:'NOT_RUN' for t in oldc['targets'][1:]},accepted_registry_exists=False,completion_exists=False,target_object_present=raw.exists(),target_object=fp(raw) if raw.exists() else None,files=failure,native_actions=0,accepted_dependency_replays=0))
ref=obj('input/previous_frozen_reference.json',dict(schema='p196.six-continuations.immutable-original-reference.v1',root=str(O),manifest=fp(O/'controls/manifest.json'),files=oldm['files'],original_path_map=fp(O/'path_map.json'),original_config=fp(O/'controls/config.json'),original_source_peer=fp(O/'controls/source_peer.py'),original_provider_inventory=fp(O/'input/providers.json'),original_failure_capture=capture,old_context_is_unchanged=True))
c=copy.deepcopy(oldc)
c.update(schema='p196.six-continuations.fixed-native.namespace-retry.v2',status='REVIEWED_NAMESPACE_RETRY_ALL_SIX_NATIVE_PENDING',ram_stage=str(R),persistent_evidence_root=str(W/'stage'))
c['targets'][0]['source']=plan['target']['source'];c['targets'][0]['audit']=plan['target']['audit'];c['targets'][0]['source_plan_path']=selected_plan['relative_path']
for n,root in c['retained_provider_reference_roots'].items():
 if root==str(O):c['retained_provider_reference_roots'][n]=str(W)
c['namespace_retry']=dict(original_context=str(O),original_reference=ref,source_plan=selected_plan,delta_map=dict(relative_path='peers/namespace_delta/path_map.json',**fp(PEER/'path_map.json')),delta_report=dict(relative_path='peers/namespace_delta/review.json',**fp(PEER/'review.json')),repair_record=dict(relative_path='input/namespace_repair/repair_record.json',**fp(REPAIR/'repair_record.json')),original_failed_attempt=capture,source_repair_author='/root',independent_delta_reviewer='/root/issue_frontier',historical_whole_peer='77c08ddb3f99d45e9183e9d32c25c18199a7fa9f',provider_inventory_unchanged=True,other_five_targets_unchanged=True,original_stage_reused_as_acceptance=False)
extra=[dict(relative_path=str(p.relative_to(W)),**fp(p)) for root in [W/'input/namespace_repair',W/'input/failed_original_attempt'] for p in sorted(root.rglob('*')) if p.is_file()]
extra += [ref,capture,selected_plan]
assert not set(x['relative_path'] for x in extra)&set(x['relative_path'] for x in c['authority_inputs'])
c['authority_inputs']+=extra
obj('controls/config.json',c)
oldcommon=(O/'controls/common.py').read_text();common=oldcommon.replace(hashlib.sha256((O/'controls/config.json').read_bytes()).hexdigest(),hashlib.sha256((W/'controls/config.json').read_bytes()).hexdigest(),1)
assert common!=oldcommon and common[common.index('def check_inputs('):]==oldcommon[oldcommon.index('def check_inputs('):]
put('controls/common.py',common.encode())
ram=(O/'controls/ram_guard.py').read_text();assert ram.count(oldc['ram_stage'])==1
put('controls/ram_guard.py',ram.replace(oldc['ram_stage'],str(R),1).encode())
assert (W/'controls/source_peer.py').is_file(),'Write the namespace adapter before running preparation'
ast.parse((W/'controls/source_peer.py').read_text())
assert (W/'controls/run_six_continuations.py').read_bytes()==(O/'controls/run_six_continuations.py').read_bytes()
assert (W/'controls/provider_authority.py').read_bytes()==(O/'controls/provider_authority.py').read_bytes()
assert (W/'controls/scope_authority.py').read_bytes()==(O/'controls/scope_authority.py').read_bytes()
assert (W/'input/providers.json').read_bytes()==(O/'input/providers.json').read_bytes()
for old,new in zip(oldc['targets'][1:],c['targets'][1:]):
 assert old==new
 for kind in ('source','audit'):assert (W/new[kind+'_path']).read_bytes()==(O/old[kind+'_path']).read_bytes()
diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original/common.py',tofile='retry/common.py'))
diff+='\n'+''.join(difflib.unified_diff((O/'controls/source_peer.py').read_text().splitlines(True),(W/'controls/source_peer.py').read_text().splitlines(True),fromfile='original/source_peer.py',tofile='retry/source_peer.py'))
diff+='\n'+''.join(difflib.unified_diff(ram.splitlines(True),(W/'controls/ram_guard.py').read_text().splitlines(True),fromfile='original/ram_guard.py',tofile='retry/ram_guard.py'))
put('control_adaptation.diff',diff.encode())
obj('control_adaptation.json',dict(schema='p196.six-continuations.namespace-retry-control-delta.v2',original_manifest=fp(O/'controls/manifest.json'),original_first_strict_failure=fp(attempt/'outcome.json'),new_source=fp(W/c['targets'][0]['source_path']),new_audit=fp(W/c['targets'][0]['audit_path']),selected_delta_peer=fp(PEER/'path_map.json'),whole_runner_literal=True,four_action_and_registration_block_literal=True,shared_check_inputs_literal=True,provider_authority_literal=True,provider_inventory_literal=True,scope_authority_literal=True,other_five_sources_audits_targets_literal=True,original_source_peer_invoked_on_unchanged_original_context=True,new_delta_checked_against_current_source_audit=True,new_ram_location=str(R),native_actions=0,accepted_dependency_replays=0))
put('README.md',b'''# Six-continuation namespace retry\n\nThe original80385 attempt failed its first strict action at an ambiguous parent opening. Its complete failed outcome/action/log and original selected source/audit remain literal under input/failed_original_attempt; the later five targets were not run. No acceptance or completion is inferred.\n\nThis fresh context selects Root's exact fully qualified parent references, with the original373-check whole review retained historically and Frontier's completed38-check/six-assessment namespace delta added separately. The original repair record's IN_PROGRESS peer label remains historical; the actual completed peer is bound in the new configuration.\n\nAll other five sources/audits, all127 accepted supplier rows, the entire runner/four-gate/registration block, scope authority, provider authority, shared input checks, tool hashes, allowed axioms and1200-second/8GiB/one-thread limits are literal. The private RAM location and persistent output root are new. Every supplier source/object copy is hash checked; no supplier is compiled or replayed.\n\nThe exact original source-peer helper runs read-only on its frozen original inputs. The new adapter separately checks the selected namespace delta and its forward/inverse, complete selected contract, unchanged provider plan and actual failed first attempt. Original pending source-plan labels and historical three-gate or reproduction qualifications remain unchanged.\n\nOnly Root may invoke controls/run_six_continuations.py on CPU7 after pure CPU6 preparation, preflight and sealing. Every new target needs all four real gates before registration; a failure stops the cohort. This preparation performs no Lean/checker action.\n''')
for rel,p in oldfiles.items():assert fp(O/rel)==normal(p),('Original changed',rel)
print(json.dumps(dict(status='NAMESPACE_RETRY_PREPARED_NO_NATIVE',targets=6,providers=127,graph_nodes=133,original_frozen_files=155,original_actual_actions=1,original_passed_actions=0,namespace_delta_peer=fp(PEER/'path_map.json'),config=fp(W/'controls/config.json'),native_actions=0)))
