from pathlib import Path
import hashlib,json,shutil,time
B=Path(__file__).resolve().parent;G=Path('/workspace/scratch/root64-refined-linked-normalization122/packet');M=Path('/workspace/scratch/root64-middle-predecessor-full106/full_local')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(B/n).write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
new=read(B/'ROOT_NEW_SOURCE_REVIEW.json');peers=read(B/'PEER_JOIN_BINDINGS.json')
ck('root202',new['status']=='PASS_ROOT_NEW_SOURCE_AND68_INPUTS_PEER_PENDING' and new['count']==202 and new['failed']==0)
ck('same_source',new['source']==fp(G/'FULL_SOURCE_REPAIRED.lean.txt'))
ck('same_audit',new['audit']==fp(G/'FULL_AUDIT_UNCHANGED.lean.txt'))
ck('same_wrapper',new['wrapper']==fp(B/'RUN_TARGET_LOCAL.py'))
ck('exact_candidate',peers['candidate']==new['candidate']=='bc8b112b98e9ddcaf86d538a7d777928b25e6097')
ck('genuine_disjoint_reviews',set(peers['reviews'])=={'calls','future22','middle'} and peers['all_exact_source_components_bound'] and peers['no_unreviewed_changed_declaration'])
(B/'peer').mkdir(exist_ok=True)
names={'calls':'INDEPENDENT_SOURCE_REVIEW.json','future22':'FUTURE22_INDEPENDENT_SOURCE_REVIEW.json','middle':'MIDDLE_EXACT_REUSE_REVIEW.json'}
for label,n in names.items():
 item=peers['reviews'][label];ck(label+'.whole_remote_main',item['whole_remote_main'] and fp(item['main_local'])==item['main_binding'])
 ck(label+'.whole_remote_readback',item['whole_remote_readback'] and fp(item['readback_local'])==item['readback_binding'])
 ck(label+'.zero_failures',item['failed']==0 and item['checks']>0)
 shutil.copyfile(item['main_local'],B/'peer'/n);shutil.copyfile(item['readback_local'],B/'peer'/(label+'_SOURCE_READBACK.json'))
claim=read(B/'CURRENT_CLAIM.json')
ck('current_own_claim',claim['taskId']=='p196-r64-refined-linked-full-local' and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
ck('never_launched',not (B/'target_01').exists())
ck('68inputs',read(B/'PREDECESSOR_REUSE.json')['input_count']==68)
admission={'schema':1,'status':'PASS_ROOT_FULL_SOURCE_ADMISSION','candidate':new['candidate'],'new_source':new['source'],'unchanged_audit':new['audit'],'genuine_peer':{k:{'commit':v['commit'],'readback':v['readback_commit'],'checks':v['checks']} for k,v in peers['reviews'].items()},'genuine_peer_main':fp(B/'peer/INDEPENDENT_SOURCE_REVIEW.json'),'future22_genuine_peer_main':fp(B/'peer/FUTURE22_INDEPENDENT_SOURCE_REVIEW.json'),'middle_reuse_main':fp(B/'peer/MIDDLE_EXACT_REUSE_REVIEW.json'),'root202_source_inputs':fp(B/'ROOT_NEW_SOURCE_REVIEW.json'),'root_final_checks':checks,'root_final_check_count':len(checks),'failed':0,'public_arguments':17,'original_premises':14,'original_implications':5,'new_public_hypotheses':0,'whole_public_suffix_unchanged':True,'original50_headers_unchanged':True,'reused_scalar_objects':3,'full_compiled':False,'P196':'UNDECIDED'}
put('REFINED_REPAIR_ADMISSION.json',admission)
authority=read('/workspace/scratch/root64-refined-three-scalars-full121/FIVE_LOCAL_AUTHORITY.json')
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'refined_repair_admission':fp(B/'REFINED_REPAIR_ADMISSION.json'),'checked_scalar_inputs':fp(B/'CHECKED_SCALAR_INPUTS.json'),'current_source_review':fp(B/'ROOT_NEW_SOURCE_REVIEW.json'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'selected_candidate':new['candidate'],'genuine_peer':admission['genuine_peer'],'scope':'Distinct full123 index1 only. Exact linked source122 with original17/14/five unchanged.65 predecessor inputs plus3 already checked scalar objects, no accepted proof rerun. Closedfull114/diagnostic117/full121 remain closed.','authorization_basis':'Existing user-authorized local research, current own exact claim, genuine disjoint source component reviews and Root202 input/source checks plus final joins.','publication_status':'PRELAUNCH_COMPLETE_FOR_IMMUTABLE_PUBLICATION_BEFORE_LAUNCH','native_processes_so_far':0})
ck('fixed_resources',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
ck('middle_bound',authority['middle_run']==fp(M/'RUN.json'))
ck('original_manifest_bound',authority['targets']==fp(B/'EXACT_FIVE_TARGETS.json'))
ck('index1only',authority['authorized_indices']==[1])
admission['root_final_checks']=checks;admission['root_final_check_count']=len(checks);put('REFINED_REPAIR_ADMISSION.json',admission);authority['refined_repair_admission']=fp(B/'REFINED_REPAIR_ADMISSION.json')
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','candidate':new['candidate'],'native_processes':0,'root_source_checks':202,'root_final_joins':len(checks),'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','joins':len(checks),'files':len(manifest),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'native_processes':0}))
