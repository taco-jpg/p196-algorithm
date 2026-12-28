from pathlib import Path
import json,hashlib,time
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-zero-normalization-full133')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(B/n).write_text(json.dumps(x,indent=2)+'\n')
claim=read(B/'CURRENT_CLAIM.json');mirror=read(B/'target_02/RUN.json');current=read(B/'ROOT_CURRENT_TARGET_REVIEW.json');budget=read(B/'SAME_THEOREM_COST_LEDGER.json');wrapper=read(B/'WRAPPER_CHANGE_REVIEW.json')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
ck('live_own_claim',claim['taskId']=='p196-r64-ten-mirror-fifteen-after-checked-mirror-full135' and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
ck('original_source_pass',current['status']=='PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS' and current['count']==154 and current['failed']==0)
ck('source_exact',fp(B/'CURRENT_TARGET_SOURCE.lean.txt')==current['source']);ck('audit_exact',fp(B/'CURRENT_TARGET_AUDIT.lean.txt')==current['audit'])
ck('original_genuine_exact',all(fp(B/'CURRENT_TARGET_GENUINE_REVIEW.json')[k]==current['original_genuine_review'][k] for k in ['bytes','sha256','git_blob_sha1']))
ck('wrapper_exact_inverse',wrapper['status']=='PASS_EXACT_INVERSE_AND_SYNTAX_ONLY' and wrapper['new']==fp(B/'RUN_TARGET_LOCAL.py') and wrapper['exact_inverse'])
ck('new_measurements_bound',wrapper['separate_new_lifecycle_and_child_cpu_measurements'] and wrapper['historical_unknowns_unchanged'])
ck('distinct_first_target',budget['prior_attempts']==0 and budget['prior_recorded_wall_seconds']=='0' and budget['theorem_module']!=mirror['module'])
ck('shared_total',budget['total_wall_ceiling_seconds']==budget['remaining_recorded_wall_seconds']=='1200' and budget['all_new_compile_replay_audit_stages_share_remaining'])
ck('unstarted',not (B/'target_03').exists() and not (B/'FIVE_LOCAL_AUTHORITY.json').exists())
ck('checked_mirror_cost_preserved',read(B/'CHECKED_MIRROR_COST_LEDGER.json')==mirror['same_theorem_cost_ledger'])
authority=read(O/'FIVE_LOCAL_AUTHORITY.json');ck('prior_authority_exact',fp(O/'FIVE_LOCAL_AUTHORITY.json')==mirror['authority'])
put('ROOT_FINAL_JOINS.json',{'status':'PASS_CURRENT_TARGET_INPUTS_AND_NEW_METRICS','checks':checks,'count':len(checks),'failed':0,'native_processes':0})
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'authorized_indices':[3],'selected_candidate':current['candidate']['commit'],'selected_genuine_review':current['original_genuine_review'],'checked_mirror_candidate':mirror['candidate'],'checked_mirror_source_review':fp(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'current_target_review':fp(B/'ROOT_CURRENT_TARGET_REVIEW.json'),'same_theorem_cost_ledger':fp(B/'SAME_THEOREM_COST_LEDGER.json'),'prior_same_theorem_attempts':0,'new_lifecycle_cpu_metrics':True,'scope':'First owned full original FifteenExclusion index3, original17/14/five and source/audit/genuine review unchanged,70 exact checked dependencies. Shared1200s total for all three stages.','authorization_basis':'Existing user-authorized research and actual precise own claim; original genuine source review; exact checked Mirror predecessor reused; distinct original theorem with measured shared cumulative ceiling.','native_processes_so_far':0})
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','index':3,'source_input_checks':154,'final_joins':len(checks),'inputs':70,'new_native_processes':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'};put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','files':len(manifest),'inputs':70,'checks':154,'final_joins':len(checks),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'new_native_processes':0}))
