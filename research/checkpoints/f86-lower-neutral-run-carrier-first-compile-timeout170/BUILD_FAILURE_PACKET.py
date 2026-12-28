from pathlib import Path
from decimal import Decimal
import hashlib,json,shutil
R=Path(__file__).resolve().parent;P=R/'packet';P.mkdir(exist_ok=True)
N=Path('/workspace/scratch/uniform-lower-carrier-first-exit-native-preparation-0001')
E=Path('/workspace/scratch/uniform-lower-carrier-first-exit-enabled-prelaunch170')
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
pairs=[(N/n,n) for n in ['verify_six_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_CURRENT_FINAL_REVIEW.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','01_compile.log','01_compile.resource.json']]
pairs += [(p,'source/'+p.name) for p in sorted((N/'source').iterdir()) if p.is_file()]
pairs += [(R/'EXEC_RECEIPTS.json','EXEC_RECEIPTS.json'),(E/'PUBLICATION_COMPLETE.json','reference/ENABLED_PUBLICATION_COMPLETE.json'),(E/'readback/SOURCE_READBACK.json','reference/ENABLED_SOURCE_READBACK.json'),(N/'PUBLICATION_COMPLETE.json','reference/DISABLED_PUBLICATION_COMPLETE.json'),(N/'packet/RUNNER_EXACT_DELTA.json','reference/RUNNER_EXACT_DELTA.json'),(Path(__file__),'BUILD_FAILURE_PACKET.py')]
checks=[]
def ck(n,b):checks.append(dict(name=n,passed=bool(b)))
for src,name in pairs:
 dst=P/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst);ck('whole '+name,src.read_bytes()==dst.read_bytes())
def read(n):return json.loads((P/n).read_text())
d=read('LEAN_VERIFICATION.json');s=d['stages'][0];i=read('INPUT_BINDINGS.json');h=read('PRIOR_ATTEMPT_HISTORY.json');e=read('EXEC_RECEIPTS.json')
ck('closed41603',e['closed'] and e['session_id']==41603 and e['terminal_exit_code']==1)
ck('sole carrier timeout',d['status']=='FAILED' and len(d['stages'])==d['native_processes_started']==1 and s['module']=='ExistingNeutralBandRunSupplier' and s['stage']=='compile' and s['returncode']==-9 and s['timed_out'])
ck('empty exact log',pin(P/s['log'])==s['log_binding'] and (P/s['log']).stat().st_size==0)
ck('exact resource',pin(P/s['resource_file'])==s['resource_binding'])
ck('exact62/1476/4 checks',d['input_precheck']==s['input_postcheck']==dict(input_objects=62,standard_objects=1471,runtime_components=5,source_files=4,exact=True))
ck('input metadata',pin(P/'INPUT_BINDINGS.json')==d['input_bindings'])
for k,x in i['sources'].items():ck('source '+k,pin(P/'source'/x['relative_path'])==x['binding'])
absence=[dict(module=t['module'],path=str(N/'objects'/(t['module']+'.olean')),exists=(N/'objects'/(t['module']+'.olean')).exists()) for t in i['targets']]
ck('no outputs',not d['generated_objects'] and not d['components'] and s['object'] is None and all(not x['exists'] for x in absence))
ck('whole history',d['history']==h)
ck('full cost',Decimal(d['full_history_cost_lower_bound_seconds'])==Decimal('358.00835215599588')+Decimal(d['current_full_wrapper_seconds']))
ck('native cost',Decimal(d['comparable_native_history_seconds'])==Decimal('235.68781026199588')+Decimal(s['native_interval_seconds']))
ck('no parent rerun or admission',d['accepted_parent_stages_rerun']==0 and not d['canonical_pool_admission'])
scope=dict(schema=1,status='CLOSED_FIRST_CARRIER_COMPILE_WALL_TIMEOUT',session_id=41603,first_stage=s,planned_stages=6,later_stages_not_started=5,outputs=absence,failure_cause='UNESTABLISHED',new_native_authority=False,original153_ledger_separate=h['original153_separate_ledger'],native_reruns=0,P196='UNDECIDED')
for k in ['current_charge_seconds','current_full_wrapper_seconds','full_history_cost_lower_bound_seconds','current_comparable_native_seconds','comparable_native_history_seconds','historical_first_wrapper_overhead']:scope[k]=d[k]
(P/'CURRENT_FAILURE_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
data=dict(schema=1,status='PASS_SAVED_FAILURE_CUSTODY_DATA',checks=len(checks),failed=sum(not x['passed'] for x in checks),records=checks,native_or_old_suite_reruns=0)
(P/'PRESERVATION_DATA.json').write_text(json.dumps(data,indent=2)+'\n');assert data['failed']==0
rows=[dict(path=str(p.relative_to(P)),**pin(p)) for p in sorted(P.rglob('*')) if p.is_file()]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps(dict(files={x['path']:(P/x['path']).read_text() for x in rows},rows=rows),ensure_ascii=False)+'\n')
print(json.dumps(dict(status=data['status'],checks=len(checks),failed=0,files=len(rows))))
