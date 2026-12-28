from pathlib import Path
from decimal import Decimal
import json,hashlib,time
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-full131')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(B/n).write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
def plain(v):return {k:v[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
src=read(B/'mirror_source/SOURCE_COMPARISON.json');peer=read(B/'mirror_peer/INDEPENDENT_SOURCE_REVIEW.json');rb=read(B/'mirror_peer/SOURCE_READBACK.json');remote=read(B/'MIRROR_PEER_REMOTE_BINDINGS.json')
claim=read(B/'CURRENT_CLAIM.json');prior=read(B/'PRIOR_FULL131_RUN.json');refined=read(B/'target_01/RUN.json');inputs=read(B/'ROOT_MIRROR_SOURCE_INPUT_REVIEW.json');budget=read(B/'SAME_THEOREM_COST_LEDGER.json')
ck('live_own_claim',claim['taskId']=='p196-r64-ten-mirror-zero-normalization-full133' and claim['fence']==1 and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
ck('candidate_binding',peer['candidate']['commit']==inputs['candidate']=='18902ecd4bdc54e61cb8e49be3a6d71838a5295f')
ck('whole_remote_main',fp(B/'mirror_peer/INDEPENDENT_SOURCE_REVIEW.json')==remote['review']['binding'])
ck('whole_remote_readback',fp(B/'mirror_peer/SOURCE_READBACK.json')==remote['readback']['binding'])
ck('genuine_source_pass',peer['status']=='PASS_SCOPED_INDEPENDENT_ZERO_NORMALIZATION_SOURCE_REVIEW_UNCOMPILED' and peer['independent_verification']['checks']==131 and peer['independent_verification']['failed']==0)
ck('genuine_scope_independent',peer['independence']['current_patch_author']=='/root' and peer['independence']['reviewer']=='/root/cap_continuation' and not peer['independence']['current_patch_authored_by_reviewer'])
ck('prior_original_authority_retained',peer['independence']['original_mirror_authorship_by_reviewer'] and fp(B/'mirror_source/ORIGINAL_GENUINE_REVIEW.json')==src['original_genuine_review'])
ck('same_source',plain(peer['source'])==src['repaired_source']==fp(B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt'))
ck('same_audit',plain(peer['audit'])==src['unchanged_audit']==prior['audit']==fp(B/'mirror_source/FULL_AUDIT_UNCHANGED.lean.txt'))
ck('original17_14_five',peer['original_binders']==17 and peer['original_premises']==14 and peer['conclusion_implications']==5 and peer['additional_public_premises']==0)
ck('all_headers_and_other_bodies',peer['complete_headers_unchanged']==22 and peer['complete_other_declarations_unchanged']==21 and peer['changed_private_declaration']=='mirror_future22_exclusion')
ck('entire_public_unchanged',peer['entire_public_declaration_unchanged'] and not peer['public_proof_changed'])
ck('review_source_only',not peer['compiled'] and not peer['native_acceptance'] and not peer['candidate_correction_requested'])
ck('whole_readback_complete',rb['status']=='PASS_COMPLETE_WHOLE_REVIEW_READBACK' and rb['actual_file_count']==rb['coverage_count']==19 and rb['raw_sole_parent_verified'] and rb['no_outside_changes'])
ck('readback_matches_main',rb['review']['main']==remote['review']['binding'] and rb['review']['commit']==remote['review']['commit'])
ck('metadata_projection_checks',rb['review_checks']==131 and rb['metadata_projection_checks']==2)
ck('refined_saved_run',plain(peer['dependency_binding']['saved_run'])==fp(B/'target_01/RUN.json'))
ck('refined_exact_object',peer['dependency_binding']['exact_object']==refined['object'])
ck('root_source_input_pass',inputs['count']==147 and inputs['failed']==0 and inputs['source']==src['repaired_source'])
ck('prior_same_theorem_debit',budget['prior_report']==fp(B/'PRIOR_FULL131_RUN.json') and Decimal(budget['prior_recorded_wall_seconds'])==Decimal(str(prior['stages'][0]['seconds'])))
ck('shared_remaining',Decimal(budget['remaining_recorded_wall_seconds'])+Decimal(budget['prior_recorded_wall_seconds'])==1200 and budget['all_new_compile_replay_audit_stages_share_remaining'])
ck('no_new_launch',not (B/'target_02').exists() and not (B/'FIVE_LOCAL_AUTHORITY.json').exists())
put('ROOT_FINAL_JOINS.json',{'status':'PASS_CURRENT_FOCUSED_SOURCE_PEER_INPUTS_AND_DEBIT','checks':checks,'count':len(checks),'failed':0,'native_processes':0})
admission={'schema':1,'status':'PASS_ROOT_FOCUSED_SOURCE_ADMISSION','candidate':inputs['candidate'],'original_candidate':'2c8c25630d2917e10804a59fbc71ec21cd864eef','original_source':src['original_source'],'new_source':src['repaired_source'],'unchanged_audit':src['unchanged_audit'],'source_comparison':fp(B/'mirror_source/SOURCE_COMPARISON.json'),'root_source_input_review':fp(B/'ROOT_MIRROR_SOURCE_INPUT_REVIEW.json'),'genuine_review':remote['review']['binding'],'genuine_readback':remote['readback']['binding'],'genuine_peer':{'commit':remote['review']['commit'],'readback':remote['readback']['commit'],'root':remote['review']['root'],'checks':131,'metadata_projection_checks':2,'scope':'Independent assessment of Root one-line repair only; original Mirror proof retains fc2d review.'},'original17_14_five_preserved':True,'whole_public_declaration_preserved':True,'new_public_premises':0,'root_final_joins':fp(B/'ROOT_FINAL_JOINS.json'),'same_theorem_cost_ledger':fp(B/'SAME_THEOREM_COST_LEDGER.json'),'compiled':False,'native_processes':0,'P196':'UNDECIDED'}
put('MIRROR_REPAIR_ADMISSION.json',admission)
authority=read(O/'FIVE_LOCAL_AUTHORITY.json');assert fp(O/'FIVE_LOCAL_AUTHORITY.json')==prior['authority']
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'authorized_indices':[2],'selected_candidate':inputs['candidate'],'selected_genuine_review':admission['genuine_peer'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'mirror_repair_admission':fp(B/'MIRROR_REPAIR_ADMISSION.json'),'same_theorem_cost_ledger':fp(B/'SAME_THEOREM_COST_LEDGER.json'),'prior_same_theorem_attempts':1,'scope':'Focused TenMirror full133: one private zero-normalization line, unchanged original17/14/five public declaration and literal audit; same69 checked dependencies; prior146.652657s debited against shared1200s total.','authorization_basis':'Existing user-authorized research; actual precise own claim; exact focused source and genuine review; stricter cumulative same-theorem ceiling with actual prior cost retained.','native_processes_so_far':0})
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','candidate':inputs['candidate'],'index':2,'source_input_checks':147,'final_joins':len(checks),'genuine_source_checks':131,'genuine_metadata_checks':2,'inputs':69,'prior_same_theorem_attempts':1,'prior_wall_seconds':budget['prior_recorded_wall_seconds'],'remaining_wall_seconds':budget['remaining_recorded_wall_seconds'],'new_native_processes':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','files':len(manifest),'source_input_checks':147,'final_joins':len(checks),'genuine_checks':133,'inputs':69,'remaining_wall_seconds':budget['remaining_recorded_wall_seconds'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'new_native_processes':0}))
