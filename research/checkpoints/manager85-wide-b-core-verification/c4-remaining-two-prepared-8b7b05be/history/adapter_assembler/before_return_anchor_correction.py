#!/usr/bin/env python3
"""Data-only exact R88 receipt adapter; no proof, network, or ref invocation."""
import ast, copy, difflib, hashlib, json, os, shutil, tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
MGR=BASE.parent
R88=MGR/'recovered88_task'
ORIGINAL=R88/'retry_terminal_review/failure_handoff/original'
ATTEMPT='r88joint2_retry_20261225T040013Z'
OLD_GATE='dc00f2dda4c6aa8f1b1666ddccbbf24877f1c28e6a83477377848595e9cd1ac0'
OLD_MANIFEST='c5102107a7afc995e643b47e34fd3ff4fc321d9ac1cb16f5ce850bb16c09dd2e'
INPUTS={
 'result':(ORIGINAL/'evidence/actual-result.json','actual-result.json',3423,
  'b55d41af40cca7e42319e6fde3109ff51c862c0b529bfaf065e4c8af8b431bf5',
  R88/'prepared_packet/attempts'/ATTEMPT/'evidence/actual-result.json'),
 'stage':(ORIGINAL/'evidence/01-physical-one-compile.json','01-physical-one-compile.json',3266,
  '180d3f208a8a45d0b8342e60f9da5f46e15bd4f4d0b73fe6383c67c02c2647ab',
  R88/'prepared_packet/attempts'/ATTEMPT/'evidence/01-physical-one-compile.json'),
 'outer':(ORIGINAL/'launch/outer_terminal.json','outer_terminal.json',3478,
  'bbb40444a60eed06802f5adac06a3b69f3364c65cb08e2dcac27f2939eebfaa9',
  R88/'activation_preparation/launch_binding_02/outer_terminal.json'),
 'review':(R88/'retry_terminal_review/independent_terminal_review.json','independent_terminal_review.json',28099,
  'e91a5102604b26980486598cf5cc8a007a3362e0dffdf6f22d5fb3548aeedb74',
  R88/'retry_terminal_review/independent_terminal_review.json'),
 'start':(ORIGINAL/'launch/actual_start_event.json','actual_start_event.json',1571,
  'e8cab87786c4bad053e708b08792fe4695da9f9466ad6ab98834e0ac633eca2e',
  R88/'activation_preparation/launch_binding_02/actual_start_event.json'),
 'grant':(ORIGINAL/'launch/grant.final.json','grant.final.json',4221,
  '3ec8e5f93865d0901c8219c0edde9bf05af5917e82b15cf8eb18c4750197a7cb',
  R88/'activation_preparation/launch_binding_02/grant.final.json'),
 'release':(R88/'retry_terminal_review/actual_terminal_release_event.json','actual_terminal_release_event.json',2675,
  '224d2938b759191db4020e93671c842f8f81edbf94aab3d0dd7efd47b8afbf2d',
  R88/'retry_terminal_review/actual_terminal_release_event.json'),
 'release_observation':(R88/'retry_terminal_review/root_release_observation.json','root_release_observation.json',737,
  'ed670cc873ec536f19805cf1c63039457e47243955cf9b846af50d8ee2dee962',
  R88/'retry_terminal_review/root_release_observation.json'),
}
EVIDENCE={'schema':'manager85-c4-priority-r88-native-evidence-v1',
 'attempt_label':ATTEMPT,'start_event':6533,'grant_event':6531,
 'outer_session':16338,'terminal_release_event':6554,'terminal_state':'FAILED','new_accepted_endpoints':0,
 'files':{role:{'path':'priority_r88/'+name,'bytes':size,'sha256':digest,
                'original_path':str(origin)}
          for role,(_,name,size,digest,origin) in INPUTS.items()}}

def sha(raw):return hashlib.sha256(raw).hexdigest()
def encoded(value):return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def atomic(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 fd,name=tempfile.mkstemp(prefix='.'+path.name+'.',dir=path.parent)
 try:
  with os.fdopen(fd,'wb') as out:out.write(raw);out.flush();os.fsync(out.fileno())
  os.replace(name,path)
 finally:
  if os.path.exists(name):os.unlink(name)
def once(text,old,new):
 assert text.count(old)==1,(old[:100],text.count(old))
 return text.replace(old,new,1)

VALIDATOR=r'''
def priority_native_receipts(args,c):
    """Consume the genuine R88 aggregate/nested stage/outer exit and its exact review."""
    spec=c['priority_terminal_evidence']
    need(spec==R88_NATIVE_EVIDENCE,'Exact completed R88 retry evidence changed')
    values={}
    for role,row in spec['files'].items():
        raw=read(io.member(args.packet,row['path']))
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],
             'Original R88 receipt changed: '+role)
        values[role]=json.loads(raw)
    def origin(role):
        row=spec['files'][role]
        return {'path':row['original_path'],'bytes':row['bytes'],'sha256':row['sha256']}
    result,stage,outer,review,grant=(values[k] for k in ('result','stage','outer','review','grant'))
    need(result['schema']=='manager88-fixed-marker-one-2-2-actual-result-v1'
         and result['status']=='FAILED_OR_BLOCKED_COMPLETED_PREFIX_PRESERVED'
         and result['new_acceptance_claimed'] is False
         and result['native_processes_started']==result['spawn_attempts']==1
         and result['grant']==origin('grant'),
         'Original R88 aggregate/grant boundary changed')
    need(len(result['native_stages'])==1
         and result['native_stages'][0]=={
             'stage':'01-physical-one-compile','status':'FAILED_OR_INCOMPLETE','receipt':origin('stage')},
         'Original R88 aggregate does not bind its genuine nested receipt')
    need(stage['stage']=='01-physical-one-compile' and stage['kind']=='compile'
         and stage['module']=='P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation'
         and stage['status']=='FAILED_OR_INCOMPLETE' and stage['exit_code']==-9
         and stage['timed_out'] is True and stage['cleanup_error'] is None
         and stage['spawn_attempted'] is True
         and stage['native_processes_started']==stage['spawn_attempts']==1
         and stage['cwd']==str(Path(spec['files']['stage']['original_path']).parent.parent/'work')
         and isinstance(stage['finished_at_utc'],str) and stage['finished_at_utc']
         and stage['finished_at_utc']<=result['finished_at']
         and 0<=stage['cleanup_seconds']==stage['cumulative_cleanup_seconds']==result['cleanup_seconds']
         and stage['native_seconds']==stage['cumulative_native_seconds']==result['native_seconds']
         and stage['log_bytes']==0
         and stage['log_sha256']=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
         'Actual R88 failed compile/owned-group cleanup receipt is incomplete')
    need(outer['exit_code']==1 and json.loads(outer['output'])==result,
         'Actual R88 outer exit/output does not bind the same complete result')
    need(review['schema']=='manager85-r88-retry-two-two-independent-terminal-review-v1'
         and review['status']=='VERIFIED_FAILED_FIRST_COMPILE_TIMEOUT_ZERO_ACCEPTED'
         and review['failed_checks']==0 and len(review['checks'])==62
         and all(row['passed'] is True for row in review['checks'])
         and review['attempt']==spec['attempt_label']
         and review['execution_owner']==85 and review['task']==RECOVERED_TASK and review['fence']==2
         and review['start_event']==spec['start_event']==6533
         and review['grant_event']==spec['grant_event']==6531
         and review['outer_session']==spec['outer_session']==16338 and review['outer_exit']==1
         and review['actual_result']==origin('result') and review['actual_stage']==origin('stage')
         and review['actual_grant']==origin('grant')
         and review['cleanup']['status']=='RECORDED_OWNED_GROUP_KILL_AND_CHILD_WAIT_COMPLETED'
         and review['actual_native']['accepted_modules']==review['actual_native']['accepted_endpoints']==0
         and review['actual_native']['cleanup_error'] is None
         and review['actual_native']['cleanup_seconds']==stage['cleanup_seconds']
         and all(origin(k) in review['evidence_files'] for k in ('result','stage','outer','start','grant')),
         'Exact independent R88 failure/cleanup review missing')
    need(grant['schema']=='manager85-recovered88-marker-one-2-2-activation-v1'
         and grant['status']=='AUTHORIZED_SINGLE_ATTEMPT'
         and grant['task_id']==RECOVERED_TASK and grant['owner']==85 and grant['fence']==2
         and grant['attempt_label']==spec['attempt_label']
         and grant['manifest_sha256']==result['manifest_sha256']
         and actual_event(grant['actual_final_grant_event'],85,PRIORITY_ORDER_EVENT)==6531
         and actual_event(values['start']['event'],85,6531)==6533
         and values['start']['event']['replyTo']==6531,
         'Actual R88 retry grant/start identity changed')
    observation=values['release_observation']
    need(actual_event(values['release'],85,6533,('message','result'))==6554
         and values['release']['replyTo']==6533
         and spec['files']['review']['sha256'] in values['release']['payload']['text']
         and observation['schema']=='manager85-r88-retry-current-slot-release-observation-v1'
         and observation['attempt']==spec['attempt_label']
         and observation['outer_session']==16338 and observation['actual_outer_exit']==1
         and observation['lock_nonblocking_acquired_and_released'] is True
         and observation['lock_bytes_unchanged'] is True
         and observation['review_sha256']==spec['files']['review']['sha256'],
         'Original R88 root release/observed slot boundary changed')
    return values

'''

def render(source):
 source=once(source,'\nTARGET_PINS =','\nR88_NATIVE_EVIDENCE = '+repr(EVIDENCE)+'\nTARGET_PINS =')
 source=once(source,'\ndef authorize(args,c):',VALIDATOR+'def authorize(args,c):')
 source=once(source,'    return c\n\ndef actual_event',
              '    priority_native_receipts(args,c)\n    return c\n\ndef actual_event')
 source=once(source,"    handoff=load(Path(a['serialized_handoff_path']),a['serialized_handoff_sha256'])",
              "    priority=priority_native_receipts(args,c)\n    handoff=load(Path(a['serialized_handoff_path']),a['serialized_handoff_sha256'])")
 source=once(source,"         and handoff['terminal_state'] in ('SUCCESS','FAILED','CANCELLED','INTERRUPTED'),",
              "         and handoff['terminal_state']=='FAILED'\n         and handoff['native_evidence_sha256']==sha((json.dumps(c['priority_terminal_evidence'],ensure_ascii=False,sort_keys=True,indent=2)+'\\n').encode()),")
 source=once(source,"    need(isinstance(label,str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,100}',label) is not None,",
              "    need(label==c['priority_terminal_evidence']['attempt_label']\n         and handoff['start_event']==priority['start']['event']\n         and handoff['terminal_event']==handoff['release_event']==priority['release'],")
 source=once(source,'    io.copy(read(args.packet/"input-manifest.json"),args.output/"input-manifest.json")',
              '    io.copy(read(args.packet/"input-manifest.json"),args.output/"input-manifest.json")\n    for record in c[\'priority_terminal_evidence\'][\'files\'].values():\n        io.copy(read(io.member(args.packet,record[\'path\'])),io.member(args.output,record[\'path\']))')
 return source

def main():
 old=(BASE/'packet/gate.py').read_bytes();old_manifest=(BASE/'packet/input-manifest.json').read_bytes()
 assert sha(old)==OLD_GATE and sha(old_manifest)==OLD_MANIFEST
 assert not (ROOT/'packet').exists(),'Refuse to overwrite a frozen adapter packet'
 raws={}
 for role,(path,_,size,digest,_) in INPUTS.items():
  raw=path.read_bytes();assert len(raw)==size and sha(raw)==digest,(role,path)
  raws[role]=raw
 source=render(old.decode())
 before={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 after={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 changes=sorted(k for k in before if before[k]!=after[k])
 assert changes==['authorize','main','packet'],changes
 assert set(after)-set(before)=={'priority_native_receipts'}
 stage=Path(tempfile.mkdtemp(prefix='.adapter.',dir=ROOT))
 try:
  shutil.copytree(BASE/'packet',stage/'packet');packet=stage/'packet'
  atomic(packet/'gate.py',source.encode())
  for role,raw in raws.items():atomic(packet/EVIDENCE['files'][role]['path'],raw)
  manifest=json.loads(old_manifest);manifest['priority_terminal_evidence']=EVIDENCE
  manifest['files']=[{'path':str(p.relative_to(packet)),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
                    for p in sorted(packet.rglob('*')) if p.is_file() and p.name!='input-manifest.json']
  atomic(packet/'input-manifest.json',encoded(manifest))
  assert manifest['accepted_imports']==json.loads(old_manifest)['accepted_imports']
  assert manifest['targets']==json.loads(old_manifest)['targets']
  os.replace(packet,ROOT/'packet')
 finally:shutil.rmtree(stage,ignore_errors=True)
 packet=ROOT/'packet';controller_sha=sha((packet/'gate.py').read_bytes());manifest_sha=sha((packet/'input-manifest.json').read_bytes())
 for name in ['authorization.template.json','native_claim.template.json','fresh_census.template.json','serialized_handoff.template.json','final_grant.template.json']:
  raw=(BASE/name).read_text().replace(OLD_GATE,controller_sha).replace(OLD_MANIFEST,manifest_sha)
  value=json.loads(raw)
  if name=='serialized_handoff.template.json':
   value.update(attempt_label=ATTEMPT,start_event=json.loads(raws['start'])['event'],
    terminal_event=json.loads(raws['release']),release_event=json.loads(raws['release']),
    terminal_state='FAILED',cleanup_complete=True,native_processes_remaining=0,
    native_evidence_sha256=sha(encoded(EVIDENCE)),status='ACTUAL_RECOVERED2_TERMINAL_AND_RELEASED_TO_C4')
  atomic(ROOT/name,encoded(value))
 atomic(ROOT/'controller_delta.patch',''.join(difflib.unified_diff(old.decode().splitlines(True),source.splitlines(True),fromfile='dc00/gate.py',tofile='actual-r88-adapter/gate.py')).encode())
 status={'schema':'manager85-c4-r88-retry6533-adapter-preparation-v1',
  'status':'FROZEN_INACTIVE_AWAITING_NARROW_CONTROL_REVIEW_AND_FRESH_GRANT',
  'activation_enabled':False,'native_calls':0,'remote_calls':0,
  'baseline_controller_sha256':OLD_GATE,'baseline_manifest_sha256':OLD_MANIFEST,
  'controller_sha256':controller_sha,'manifest_sha256':manifest_sha,
  'closed_packet_files':len(manifest['files'])+1,
  'closed_packet_bytes':sum(p.stat().st_size for p in packet.rglob('*') if p.is_file()),
  'changed_existing_functions':changes,'new_function':'priority_native_receipts',
  'unchanged_native_stage_runtime_cleanup':True,
  'same_accepted89_rows':True,'same_targets2_endpoints3':True,
  'actual_priority_attempt':ATTEMPT,'actual_priority_start_event':6533,
  'actual_priority_native_grant_event':6531,'actual_priority_outer_exit':1,
  'actual_priority_review_sha256':INPUTS['review'][3],
  'actual_root_release_event':6554,'fresh_C4_claim_census_grant':None,'p196_decided':False}
 atomic(ROOT/'PREPARATION_STATUS.json',encoded(status))
 print(json.dumps(status,sort_keys=True))

if __name__=='__main__':main()
