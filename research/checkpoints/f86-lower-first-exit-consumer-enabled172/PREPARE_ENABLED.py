from pathlib import Path
import hashlib,json,shutil,time
R=Path(__file__).resolve().parent;P=R/'packet'
OP=Path('/workspace/scratch/uniform-lower-first-exit-consumer-retry172')
REVIEW=Path('/workspace/scratch/root468-first-exit-retry-controls172')
def pin(path):
 b=Path(path).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def transfer(path,name):
 dst=P/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dst);assert dst.read_bytes()==Path(path).read_bytes()
base=json.loads((OP/'PUBLICATION_COMPLETE.json').read_text())
assert base['candidate']['commit']=='eeee70a8927d0fd168fb0a1a12b16a63eed8407b'
assert base['readback']['commit']=='e7271e2b755dc396109d3e888a82b05908efaf71'
authority=json.loads((REVIEW/'ROOT_CONSUMER_RETRY_GRANT.json').read_text())
review=json.loads((REVIEW/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert authority['approved_preparation_commit']==review['approved_preparation_commit']==base['candidate']['commit']
assert authority['native_enabled'] is True and authority['new_processes_allowed']==3
assert authority['task']['agentNumber']==468 and authority['task']['fence']==1
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert authority['runner']==review['runner']==pin(OP/'verify_three_stages.py')
assert authority['inputs']==review['inputs']==pin(OP/'INPUT_BINDINGS.json')
assert authority['prior_consumed_seconds']=='539.00140347399588' and authority['prior_comparable_native_seconds']=='344.15344160399588'
assert authority['accepted_carrier_stages_allowed']==0
for n in ['verify_three_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json',
 'CHECKED_CARRIER_REUSE.json','RUNNER_EXACT_DELTA.json','INPUT_MAP_EXACT_DELTA.json','STAGE_PLAN.json','CURRENT_RETRY_DATA.json','ACTIVATION_REQUIREMENTS.json',
 'source/LowerFirstExitCarryPorts.lean','source/LowerFirstExitCarryPortsAudit.lean']:
 transfer(OP/n,n)
transfer(OP/'readback/SOURCE_READBACK.json','DISABLED_PREPARATION_READBACK.json')
transfer(REVIEW/'ROOT_CONSUMER_RETRY_GRANT.json','PRELAUNCH_AUTHORITY.json')
transfer(REVIEW/'ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_CURRENT_CONTROL_REVIEW.json')
transfer(REVIEW/'COMPLETE_BINDING.json','ROOT_COMPLETE_BINDING.json')
scope={'schema':1,'status':'ROOT_AUTHORIZED_ONE_CONSUMER_ATTEMPT_PENDING_ENABLED_READBACK',
 'approved_preparation':base['candidate'],'approved_preparation_readback':base['readback']['commit'],
 'root_authority':pin(P/'PRELAUNCH_AUTHORITY.json'),'root_control_review':pin(P/'ROOT_CURRENT_CONTROL_REVIEW.json'),
 'runner':pin(P/'verify_three_stages.py'),'inputs':pin(P/'INPUT_BINDINGS.json'),'operational_directory':str(OP),
 'source_commit':authority['source_commit'],'source_readback':authority['source_readback'],
 'checked_carrier_object':authority['checked_carrier_object'],'repeat_accepted_carrier_stages':0,
 'new_processes_allowed':3,'limits':authority['limits'],'stop_on_first_failure':True,
 'prior_full_history_lower_bound_seconds':authority['prior_consumed_seconds'],
 'prior_comparable_native_seconds':authority['prior_comparable_native_seconds'],'earliest_wrapper_overhead':'UNKNOWN',
 'original153_ledger_unchanged':True,'actual_new_session':None,'actual_new_result':None,
 'acyclic_binding':'Authority names the already-existing disabled preparation. The later enabled commit is named only in the external post-readback descriptor and activation consumption record.',
 'native_calls':0,'P196':'UNDECIDED'}
(P/'ENABLED_PRELAUNCH_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
(P/'README.md').write_text('# Root-authorized repaired FirstExit consumer\n\nThis immutable packet binds the exact current Root grant and independent current control review to the unchanged disabled preparation. Its only authorized sequence is repaired consumer compilation, same-object official replay and full unchanged literal audit. The accepted canonical carrier is an input; none of its stages may repeat. Complete enabled readback must precede installation of the external publication descriptor and the one launch. All lower history and the separate original153 ledger remain preserved.\n')
transfer(R/'PREPARE_ENABLED.py','PREPARE_ENABLED.py')
for n in ['ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json']:
 assert not (OP/n).exists(),n
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[{'path':n,**pin(P/n)} for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':scope['status'],'files':len(rows),'grant_remaining_ms':authority['task']['expiresAt']-time.time_ns()//1000000,'runner_unchanged':True,'inputs_unchanged':True,'native_calls':0}))
