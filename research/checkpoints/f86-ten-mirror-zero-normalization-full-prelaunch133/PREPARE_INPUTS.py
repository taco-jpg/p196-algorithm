from pathlib import Path
from decimal import Decimal
import json,hashlib,shutil,os
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-full131');S=Path('/workspace/scratch/root64-ten-mirror-zero-normalization-source133/packet')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(B/n).write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
failed=read(O/'target_02/RUN.json');ck('failed_first_attempt_closed',failed['status']=='FAILED_COMPILE' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1 and not failed['stages'][0]['timed_out'])
ck('one_prior_launch',failed['processes_started']==1 and failed['launch_attempts']==1)
for name in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','REFINED_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json','ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json','AUTHOR_SOURCE_BINDINGS.json','PUBLIC_PEER_BINDINGS.json','ROOT_CURRENT_TARGET_REVIEW.json']:
 shutil.copyfile(O/name,B/name)
for name in ['source','peer']:shutil.copytree(O/name,B/name)
shutil.copytree(S,B/'mirror_source')
for i in [0,1]:
 (B/f'target_{i:02d}').mkdir(exist_ok=False);shutil.copyfile(O/f'target_{i:02d}/RUN.json',B/f'target_{i:02d}/RUN.json')
 r=read(B/f'target_{i:02d}/RUN.json');ck(f'predecessor{i}_threepass',r['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in r['stages']))
inputs=failed['input_objects'];ck('exact69_inputs',len(inputs)==69)
(B/'objects').mkdir(exist_ok=False)
for rel,pin in inputs.items():
 src=O/'objects'/rel;actual=fp(src);ck('input.'+rel,all(actual[k]==v for k,v in pin.items()))
 dst=B/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
 ck('hardlink.'+rel,os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev)
comp=read(B/'mirror_source/SOURCE_COMPARISON.json');ck('source_exact',comp['repaired_source']==fp(B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt'))
ck('audit_exact',comp['unchanged_audit']==failed['audit']==fp(B/'mirror_source/FULL_AUDIT_UNCHANGED.lean.txt'))
ck('one_private_change',comp['headers_unchanged']==22 and comp['complete_other_declarations_unchanged']==21 and comp['changed_declarations']==['mirror_future22_exclusion'] and comp['original17_14_five_unchanged'])
shutil.copyfile(O/'target_02/RUN.json',B/'PRIOR_FULL131_RUN.json');shutil.copyfile(O/'target_02/compile.log',B/'PRIOR_FULL131.log')
ck('prior_log_exact',fp(B/'PRIOR_FULL131.log')==failed['stages'][0]['log'])
cost=Decimal(str(failed['stages'][0]['seconds']));remaining=Decimal(1200)-cost
put('SAME_THEOREM_COST_LEDGER.json',{'schema':1,'status':'PRIOR_ACTUAL_COST_DEBITED_NO_SEQUENCE_RESET','theorem_module':failed['module'],'prior_attempts':1,'prior_recorded_wall_seconds':str(cost),'prior_report':fp(B/'PRIOR_FULL131_RUN.json'),'prior_log':fp(B/'PRIOR_FULL131.log'),'prior_failure_publication':'a8932a30aa54d7bf4022371a21d80b3da5ed7967','total_wall_ceiling_seconds':'1200','remaining_recorded_wall_seconds':str(remaining),'budget_origin':'A stricter cumulative ceiling for this same TenMirror theorem, chosen before its repair. Original131 per-process authority is preserved; no claim of a previously recorded cumulative allowance.','all_new_compile_replay_audit_stages_share_remaining':True,'active_cleanup_separation':'UNKNOWN in prior record; combined measured wall charge retained','stage_shutdown_reserve_seconds':'2','accepted_predecessor_replays':0,'prior_cost_reset':False})
put('PREDECESSOR_REUSE.json',{'status':'EXACT69_CHECKED_OBJECTS_HARDLINKED','input_count':69,'input_bindings':inputs,'checked_refined_result':'ace990685009f025dd3dbc6ec9100f52af5136bb','checked_refined_report':fp(B/'target_01/RUN.json'),'checked_forward_report':fp(B/'target_00/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})
put('ROOT_MIRROR_SOURCE_INPUT_REVIEW.json',{'schema':1,'status':'PASS_FOCUSED_SOURCE_AND69_INPUTS_PEER_PENDING','candidate':'18902ecd4bdc54e61cb8e49be3a6d71838a5295f','comparison':fp(B/'mirror_source/SOURCE_COMPARISON.json'),'source':comp['repaired_source'],'audit':comp['unchanged_audit'],'checks':checks,'count':len(checks),'failed':0,'native_processes':0,'P196':'UNDECIDED'})
put('PREPARATION_STATUS.json',{'status':'INPUTS_READY_GENUINE_PEER_PENDING','checks':len(checks),'inputs':69,'same_theorem_prior_cost_seconds':str(cost),'remaining_wall_seconds':str(remaining),'native_processes':0})
print(json.dumps({'status':'INPUTS_READY_GENUINE_PEER_PENDING','checks':len(checks),'inputs':69,'remaining_wall_seconds':str(remaining),'native_processes':0}))
