#!/usr/bin/env python3
"""Capture actual composite acceptance and original failure without native action."""
from pathlib import Path
import base64,hashlib,importlib.util,json,zlib
E=Path(__file__).resolve().parent;B=E.parent/'p196-research-scratch-5c8c105226cc';W=B/'root110-twelve-four-two-audit-only-v2';H=B/'root108-twelve-four-two-native-v1';F=E.parent/'p196-root111-1242-failure-5c8c105226cc';N='P196.Direct196Overflow.BTwelveFourTwoObstruction'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
rows=[]
def cp(p,rel,origin):
 b=Path(p).read_bytes();q=E/rel;q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert q.read_bytes()==b
 else:q.write_bytes(b)
 x=dict(relative_path=rel,origin=origin,**pin(b));rows.append(x);return x
c=json.loads((W/'controls/config.json').read_bytes());reg=json.loads((W/'stage/accepted.json').read_bytes());a=reg[N];O=Path(a['outcome']).parent;o=json.loads((O/'outcome.json').read_bytes());comp=json.loads((W/'stage/completion.json').read_bytes());old=H/'stage/attempts/BTwelveFourTwoObstruction/attempt01';prior=json.loads((old/'outcome.json').read_bytes())
assert list(reg)==[N] and o['status']==comp['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4 and o['new_actions_executed']==1 and o['reused_successful_action_count']==3
assert o['actions'][:3]==prior['actions'][:3] and o['original_failed_audit_action']==prior['actions'][3] and o['new_actions']==o['actions'][3:]
assert prior['status']=='FAILED_PRESERVED' and prior['actions'][3]['wall_timeout'] is True and prior['actions'][3]['exit_code']==-9 and (old/'full-type-audit.log').read_bytes()==b''
assert pin((old/'outcome.json').read_bytes())['git_blob']=='39ee572683c44ea708041994d5035cb25e8b99f0'
assert all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in o['actions']) and o['original_successful_gate_reruns']==0
assert comp['successful_proof_actions']==4 and comp['new_proof_actions']==1 and comp['reused_original_successful_actions']==3
s=importlib.util.spec_from_file_location('unchanged_axiom_parser',W/'controls/reference_gate_utility.py');u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
for i,action in enumerate(o['actions']):
 log=Path(action['log']);record=log.with_suffix('.json');assert json.loads(record.read_bytes())==action and hashlib.sha256(log.read_bytes()).hexdigest()==action['log_sha256']
 assert action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1' and action['cpu_affinity']==[7]
 if i in (0,2,3):assert u.audit_axioms(log.read_text(),o['endpoints'])==o['axioms']
 cp(record,f'passed_actions/{i+1:02d}-{action["name"]}.json','ORIGINAL_PASS_REUSED' if i<3 else 'ACTUAL_NEW_FOURTH_PASS');cp(log,f'passed_actions/{i+1:02d}-{action["name"]}.log','ORIGINAL_PASS_REUSED' if i<3 else 'ACTUAL_NEW_FOURTH_PASS')
for p in sorted(old.iterdir()):
 if p.is_file():cp(p,'original_failed_attempt/'+p.name,'ORIGINAL_FAILED_CONTEXT_UNCHANGED')
for p in sorted(O.iterdir()):
 if p.is_file():cp(p,'audit_only_attempt/'+p.name,'ACTUAL_AUDIT_ONLY_CONTINUATION')
for rel in ['stage/accepted.json','stage/completion.json','controls/config.json','controls/manifest.json','controls/run_audit_only.py']:
 cp(W/rel,'continuation/'+rel,'ACTUAL_FROZEN_CONTINUATION')
for k in ('source','audit','object'):
 assert normal(o[k])==normal(a[k])==normal(prior[k]) and pin(Path(o[k]['path']).read_bytes())==normal(o[k])
raw=Path(o['object']['path']).read_bytes();p=E/'raw/P196/Direct196Overflow/BTwelveFourTwoObstruction.olean';p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw);assert pin(p.read_bytes())==normal(o['object'])
carrier=json.loads((F/'raw_object_carrier.json').read_bytes());assert zlib.decompress(base64.b64decode(carrier['data']))==raw and carrier['logical_object']==normal(o['object'])
cr=cp(F/'raw_object_carrier.json','original_raw_object_carrier.json','EXACT_PREEXISTING_CARRIER_STATUS_AT_CAPTURE_PRESERVED');assert cr['git_blob']=='7500edaee2753f70140d26f69532d56f929da12a'
capture=dict(schema='p196.1242.composite-acceptance-capture.v2',status='ACTUAL_SCOPED_RESEARCH_ACCEPTANCE',module=N,full_theorem_assertions=1,definition_signatures=0,successful_required_actions=4,new_actions=1,reused_original_passes=3,original_successful_gate_reruns=0,original_failure_map='11aaf28d5ff25a83ca8d9f932f30a292e7cc823f',control_capsule='bdfe5a908daae19a24c7f2feb6ac9b7ddd7dc74f',original125_control_capsule='f60fde3272c764405abf0f7f22ac9152f444176b',object=normal(o['object']),persistent_raw_path=str(p),raw_carrier=cr,carrier_qualification='Original carrier status records its earlier failed capture. The identical raw bytes acquire current acceptance only through the new composite outcome, not by changing that old status.',original_failed_outcome=c['original_outcome'],composite_outcome=pin((O/'outcome.json').read_bytes()),accepted_registry=pin((W/'stage/accepted.json').read_bytes()),completion=pin((W/'stage/completion.json').read_bytes()),source_audit_object_bytes_unchanged=True,historical_qualifications_preserved=True,native_actions_by_exporter=0,accepted_dependency_replays=0)
(E/'capture.json').write_text(json.dumps(capture,indent=2)+'\n')
rows.append(dict(relative_path='capture.json',origin='ACTUAL_COMPOSITE_CAPTURE',**pin((E/'capture.json').read_bytes())));rows.append(dict(relative_path='capture_acceptance.py',origin='EXPORT_SCRIPT',**pin(Path(__file__).read_bytes())))
(E/'publication_plan.json').write_text(json.dumps(dict(workspace=str(E),rows=rows),indent=2)+'\n');print(json.dumps({'status':capture['status'],'paths':len(rows),'unique_bodies':len({x['git_blob'] for x in rows}),'raw':normal(o['object']),'composite':capture['composite_outcome']}))
