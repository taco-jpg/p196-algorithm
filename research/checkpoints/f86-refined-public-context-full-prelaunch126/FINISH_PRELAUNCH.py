from pathlib import Path
import hashlib,json,shutil,time
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-refined-linked-full123');G=Path('/workspace/scratch/root64-refined-public-context125/packet')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):(B/n).write_text(json.dumps(v,indent=2)+'\n')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
local=read(B/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json');peer=read(B/'PUBLIC_PEER_BINDINGS.json');claim=read(B/'CURRENT_CLAIM.json')
ck('root146',local['status']=='PASS_SOURCE125_AND68_INPUTS_PEER_PENDING' and local['count']==146 and local['failed']==0)
ck('source',local['source']==fp(G/'FULL_SOURCE_REPAIRED.lean.txt'))
ck('audit',local['audit']==fp(G/'FULL_AUDIT_UNCHANGED.lean.txt'))
ck('comparison',local['comparison']==fp(G/'SOURCE_COMPARISON.json'))
ck('wrapper',local['wrapper']==fp(B/'RUN_TARGET_LOCAL.py'))
ck('candidate',local['candidate']==peer['candidate']=='419e070516a4d4c1c1c416be33849064081915fc')
ck('whole_peer_main',peer['whole_remote_main'] and fp(peer['main_local'])==peer['main_binding'])
ck('whole_peer_readback',peer['whole_remote_readback'] and fp(peer['readback_local'])==peer['readback_binding'])
ck('genuine_zero_failed',peer['checks']>0 and peer['failed']==0 and peer['independent'] and peer['author_source_changed']==False)
ck('current_claim',claim['taskId']=='p196-r64-refined-public-context-full126' and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
ck('zero_launches',not (B/'target_01').exists())
ck('same68',read(B/'PREDECESSOR_REUSE.json')['input_count']==68)
shutil.copyfile(peer['main_local'],B/'peer/PUBLIC_PROOF_INDEPENDENT_REVIEW.json');shutil.copyfile(peer['readback_local'],B/'peer/PUBLIC_PROOF_SOURCE_READBACK.json')
ad=read(O/'REFINED_REPAIR_ADMISSION.json')
ad.update({'candidate':local['candidate'],'new_source':local['source'],'unchanged_audit':local['audit'],'public_proof_genuine_peer_main':fp(B/'peer/PUBLIC_PROOF_INDEPENDENT_REVIEW.json'),'root_current_public_source_inputs':fp(B/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json'),'whole_public_suffix_unchanged':False,'whole_public_type_unchanged':True,'public_proof_changed':True,'all49_other_declarations_unchanged':True,'current_source_comparison':fp(G/'SOURCE_COMPARISON.json'),'full_compiled':False})
ad['inherited_root202_previous_source_and_inputs']=ad.pop('root202_source_inputs')
ad['genuine_peer']['public_proof']={'commit':peer['commit'],'readback':peer['readback_commit'],'checks':peer['checks'],'scope':'Exactly three final-public-proof edits; inherited full source components byte-identical.'}
ad['root_final_checks']=checks;ad['root_final_check_count']=len(checks);put('REFINED_REPAIR_ADMISSION.json',ad)
authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'selected_candidate':local['candidate'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'refined_repair_admission':fp(B/'REFINED_REPAIR_ADMISSION.json'),'current_source_review':fp(B/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json'),'public_source_comparison':fp(G/'SOURCE_COMPARISON.json'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'genuine_peer':ad['genuine_peer'],'scope':'Distinct full126 index1 only, exact source125 and original17/14/five type/audit; all68 checked inputs reused. Closed114/117/121/123/124 remain closed.','authorization_basis':'Existing user-authorized local research, live own exact claim, independently reviewed public proof delta, unchanged inherited component reviews and Root146 source/input checks plus final joins.','native_processes_so_far':0})
ck('same_resource_limits',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
ck('only_index1',authority['authorized_indices']==[1])
ck('original_manifest',authority['targets']==fp(B/'EXACT_FIVE_TARGETS.json'))
ck('same_scalar_inputs',authority['checked_scalar_inputs']==fp(B/'CHECKED_SCALAR_INPUTS.json'))
ad['root_final_checks']=checks;ad['root_final_check_count']=len(checks);put('REFINED_REPAIR_ADMISSION.json',ad);authority['refined_repair_admission']=fp(B/'REFINED_REPAIR_ADMISSION.json')
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','candidate':local['candidate'],'root_source_input_checks':146,'root_final_joins':len(checks),'native_processes':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','files':len(manifest),'joins':len(checks),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'native_processes':0}))
