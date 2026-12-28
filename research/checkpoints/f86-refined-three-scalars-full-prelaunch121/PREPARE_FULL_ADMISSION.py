from pathlib import Path
import hashlib,json,shutil,time
B=Path(__file__).resolve().parent
G=Path('/workspace/scratch/root64-refined-rows-scalar120/packet')
C=Path('/workspace/scratch/cap-refined-private45-46-review-0001')
M=Path('/workspace/scratch/root64-middle-predecessor-full106/full_local')
checks=[]
def fp(p):
 b=Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(Path(p).read_text())
def put(n,v):(B/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def ck(n,v):
 checks.append({'check':n,'pass':bool(v)})
 assert v,n
def core(p):return {k:v for k,v in p.items() if k in ('bytes','sha256','git_blob_sha1','mode')}
pre=read(B/'ROOT_PRELIMINARY_SOURCE_REVIEW.json')
ck('preliminary263',pre['status']=='PASS_ROOT_SOURCE_AND_SCALAR_BINDINGS_PEER_PENDING' and pre['check_count']==263 and pre['failed']==0)
ck('full_source_unchanged_after_preliminary',fp(G/'FULL_SOURCE_REPAIRED.lean.txt')==pre['source'])
ck('full_audit_unchanged_after_preliminary',fp(G/'FULL_AUDIT_UNCHANGED.lean.txt')==pre['unchanged_audit'])
ck('wrapper_unchanged',fp(B/'RUN_TARGET_LOCAL.py')==pre['wrapper'])
(B/'peer').mkdir(exist_ok=True)
for source,dest in [('INDEPENDENT_SOURCE_REVIEW.json','INDEPENDENT_SOURCE_REVIEW.json'),('INDEPENDENT_DATA_CHECKS.json','INDEPENDENT_DATA_CHECKS.json'),('PUBLICATION_COMPLETE.json','PUBLICATION_COMPLETE.json'),('publication_readback/SOURCE_READBACK.json','SOURCE_READBACK.json'),('prior42/INDEPENDENT_SOURCE_REVIEW.json','PRIOR42_INDEPENDENT_SOURCE_REVIEW.json')]:
 shutil.copy2(C/source,B/'peer'/dest)
r=read(B/'peer/INDEPENDENT_SOURCE_REVIEW.json');complete=read(B/'peer/PUBLICATION_COMPLETE.json')
for rec,local in zip(read(B/'REMOTE_PEER_READBACK121.json')['records'][:2],['INDEPENDENT_SOURCE_REVIEW.json','SOURCE_READBACK.json']):
 ck('remote_whole.'+local,rec['whole'] and fp(B/'peer'/local)==rec['binding'] and rec['blob']==rec['binding']['git_blob_sha1'])
ck('candidate_exact',r['candidate']['commit']==pre['candidate']==complete['candidate']['commit'])
ck('peer_publication_complete',complete['status']=='PASS_COMPLETE_GENUINE_REVIEW_AND_READBACK' and complete['review']['commit']=='af4403fd9169308a26349451d9fe189fcea9e0fe' and complete['readback']['commit']=='9496304280ba6e457618083d7e2c3b86c2f55a9b')
ck('peer_main_pin',core(complete['main'])==fp(B/'peer/INDEPENDENT_SOURCE_REVIEW.json'))
ck('peer370',r['static_verification']['check_count']==370 and r['static_verification']['failed']==0)
ck('peer_data_pin',core(r['static_verification']['report'])==fp(B/'peer/INDEPENDENT_DATA_CHECKS.json'))
ck('same_new_source',core(r['source'])==pre['source'])
ck('same_original_audit',core(r['audit'])==pre['unchanged_audit'])
ck('same_original_public',r['original_binders']==17 and r['original_premises']==14 and r['conclusion_implications']==5 and r['additional_public_premises']==0 and r['new_public_premises']==[])
ck('whole_public_suffix',r['entire_public_suffix_unchanged'] and r['public_statement_unchanged'] and not r['public_proof_changed'])
ck('all47_headers44_other_bodies',r['original_declarations']['count']==47 and r['original_declarations']['unchanged_headers']==47 and r['original_declarations']['unchanged_complete_bodies']==44 and r['total_current_declarations']==50)
ck('prior42_reused',r['inherited_genuine_review']['review']['commit']=='3686c021571ba63cbff251cc5d700200e94ec729' and r['inherited_genuine_review']['check_count']==221 and r['inherited_genuine_review']['failed']==0 and r['inherited_genuine_review']['current_reexecutions']==0)
ck('prior42_exact_body',fp(B/'peer/PRIOR42_INDEPENDENT_SOURCE_REVIEW.json')==core(r['inherited_genuine_review']['main']))
for item,current in zip(r['standalone_checked_evidence'],pre['checked_scalar_stages'][1:]):
 for name,key in [('source','source'),('literal_audit','audit'),('object','object'),('complete_actual_run','report')]:ck(item['declaration']+'.'+name,core(item[name])==current[key])
 ck(item['declaration']+'.all3actualstages',item['stages']==current['stages'])
ck('full_not_previously_compiled',r['status']=='PASS_UNCOMPILED' and not r['compiled'] and not r['native_acceptance'] and r['new_object'] is None)
ck('private45_exact_parent',r['private45_supplier']['commit']=='1102b8bd5e661c33fac7ad90a74d0e00025ee4f2')
claim=read(B/'CURRENT_CLAIM.json')
ck('own_current_full_claim',claim['taskId']=='p196-r64-refined-three-scalars-local-full' and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
ck('no_target_or_object',not (B/'target_01').exists() and not (B/'objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.olean').exists())
admission={'schema':1,'status':'PASS_ROOT_FULL_SOURCE_ADMISSION','candidate':pre['candidate'],'new_source':pre['source'],'unchanged_audit':pre['unchanged_audit'],'genuine_peer':complete['review']['commit'],'genuine_peer_readback':complete['readback']['commit'],'genuine_peer_main':fp(B/'peer/INDEPENDENT_SOURCE_REVIEW.json'),'genuine_peer_readback_body':fp(B/'peer/SOURCE_READBACK.json'),'prior42_genuine_peer':r['inherited_genuine_review'],'root_preliminary':fp(B/'ROOT_PRELIMINARY_SOURCE_REVIEW.json'),'root_join_checks':checks,'root_join_count':len(checks),'root_join_failed':0,'original_binders':17,'original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'full_source_compiled':False,'accepted_dependency_rebuilds':0,'previous_stage_reruns':0,'P196':'UNDECIDED'}
put('REFINED_REPAIR_ADMISSION.json',admission)
authority=read('/workspace/scratch/root64-refined-full114/FIVE_LOCAL_AUTHORITY.json')
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'refined_repair_admission':fp(B/'REFINED_REPAIR_ADMISSION.json'),'current_source_review':fp(B/'ROOT_PRELIMINARY_SOURCE_REVIEW.json'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'selected_candidate':pre['candidate'],'genuine_peer':complete['review']['commit'],'publication_status':'PRELAUNCH_COMPLETE_TO_BE_PUBLISHED_BEFORE_FIRST_LAUNCH','scope':'Distinct full121 index1 attempt of exact three-scalar repaired Refined module. Original17/14/five unchanged;65 existing inputs reused. Prior full114 and diagnostic117 remain closed failures. Only compile, official replay and original literal audit for this one target are authorized.','authorization_basis':'Existing user research instruction, current exact own task, genuine221 inherited plus370 additive source review and fresh263 source/scalar checks plus Root peer joins.'})
ck('middle_input_current',authority['middle_run']==fp(M/'RUN.json'))
ck('original_manifest_current',authority['targets']==fp(B/'EXACT_FIVE_TARGETS.json'))
ck('limits_unchanged',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
admission['root_join_checks']=checks;admission['root_join_count']=len(checks)
put('REFINED_REPAIR_ADMISSION.json',admission)
authority['refined_repair_admission']=fp(B/'REFINED_REPAIR_ADMISSION.json')
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','candidate':pre['candidate'],'native_processes':0,'genuine_extension_review':complete['review']['commit'],'root_preliminary_checks':263,'root_join_checks':len(checks),'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','root_joins':len(checks),'files':len(manifest),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'native_processes':0}))
