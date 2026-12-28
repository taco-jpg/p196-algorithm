from pathlib import Path
import hashlib,json,shutil,os,difflib
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-refined-linked-full123');G=Path('/workspace/scratch/root64-refined-public-context125/packet')
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(Path(p).read_text())
def put(n,v):(B/n).write_text(json.dumps(v,indent=2)+'\n')
assert read(O/'target_01/RUN.json')['status']=='FAILED_COMPILE'
original=(O/'RUN_TARGET_LOCAL.py').read_text();s=original
old="G=pathlib.Path('/workspace/scratch/root64-refined-linked-normalization122/packet')";new="G=pathlib.Path('/workspace/scratch/root64-refined-public-context125/packet')";assert s.count(old)==1;s=s.replace(old,new)
old="assert refined['candidate']=='bc8b112b98e9ddcaf86d538a7d777928b25e6097'";new="assert refined['candidate']=='419e070516a4d4c1c1c416be33849064081915fc'";assert s.count(old)==1;s=s.replace(old,new)
old="assert refined['future22_genuine_peer_main']==fp(B/'peer/FUTURE22_INDEPENDENT_SOURCE_REVIEW.json')"
new=old+"\nassert refined['public_proof_genuine_peer_main']==fp(B/'peer/PUBLIC_PROOF_INDEPENDENT_REVIEW.json')\nassert authority['public_source_comparison']==fp(G/'SOURCE_COMPARISON.json')\nassert authority['current_source_review']==fp(B/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json')\nclaim=read(B/'CURRENT_CLAIM.json')\nassert claim['taskId']==authority['task_id'] and claim['agentNumber']==64 and claim['fence']==authority['fence'] and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000)"
assert s.count(old)==1;s=s.replace(old,new);compile(s,'RUN_TARGET_LOCAL.py','exec')
(B/'RUN_TARGET_LOCAL.py').write_text(s)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='closed123/RUN_TARGET_LOCAL.py',tofile='full126/RUN_TARGET_LOCAL.py')))
for n in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json']:shutil.copyfile(O/n,B/n)
shutil.copytree(O/'peer',B/'peer')
shutil.copyfile(O/'REFINED_REPAIR_ADMISSION.json',B/'PRIOR_REFINED_ADMISSION123.json')
shutil.copyfile(O/'ROOT_NEW_SOURCE_REVIEW.json',B/'PRIOR_ROOT_SOURCE_INPUT_REVIEW123.json')
(B/'target_00').mkdir(exist_ok=False);shutil.copyfile(O/'target_00/RUN.json',B/'target_00/RUN.json')
old_reuse=read(O/'PREDECESSOR_REUSE.json');assert old_reuse['input_count']==68
(B/'objects').mkdir(exist_ok=False);inputs=old_reuse['input_bindings'];checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
for rel,pin in inputs.items():
 src=O/'objects'/rel;actual=fp(src);ck('exact_input.'+rel,all(actual[k]==v for k,v in pin.items()))
 dst=B/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
 ck('same_inode.'+rel,os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev)
comparison=read(G/'SOURCE_COMPARISON.json')
ck('current_source',comparison['source_after']==fp(G/'FULL_SOURCE_REPAIRED.lean.txt'))
ck('exact_prior_source',comparison['source_before']==read(O/'REFINED_REPAIR_ADMISSION.json')['new_source'])
ck('original_audit',comparison['audit']==fp(G/'FULL_AUDIT_UNCHANGED.lean.txt')==read(O/'REFINED_REPAIR_ADMISSION.json')['unchanged_audit'])
ck('fifty_headers',comparison['all50_headers_byte_identical'])
ck('forty_nine_bodies',comparison['all49_other_complete_declarations_byte_identical'])
ck('whole_type_prefix',comparison['whole_prefix_through_public_type_byte_identical'])
ck('complete_inverse',comparison['full_inverse_restores_old_bytes'])
ck('only_three_edits',len(comparison['edits'])==3 and comparison['private_bodies_changed']==comparison['imports_changed']==0)
ck('original17_14_five',comparison['original_arguments']==17 and comparison['original_premises']==14 and comparison['original_leading_implications']==5 and comparison['additional_public_hypotheses']==0)
ck('no_native_process',not (B/'target_01').exists())
put('PREDECESSOR_REUSE.json',{'status':'EXACT68_PREVIOUSLY_CHECKED_OBJECTS_HARDLINKED','input_count':68,'input_bindings':inputs,'previous_reuse_report':fp(O/'PREDECESSOR_REUSE.json'),'forward_report':fp(B/'target_00/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})
put('ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json',{'status':'PASS_SOURCE125_AND68_INPUTS_PEER_PENDING','candidate':'419e070516a4d4c1c1c416be33849064081915fc','source':comparison['source_after'],'audit':comparison['audit'],'comparison':fp(G/'SOURCE_COMPARISON.json'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'checks':checks,'count':len(checks),'failed':0,'public_proof_changed':True,'whole_public_type_unchanged':True,'all49_other_bodies_unchanged':True,'native_processes':0,'P196':'UNDECIDED'})
put('PREPARATION_STATUS.json',{'status':'PUBLIC125_SOURCE_AND68_INPUTS_PREPARED_PEER_PENDING','native_processes':0,'authority_created':False,'P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_SOURCE125_AND68_INPUTS_PEER_PENDING','checks':len(checks),'inputs':68,'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'native_processes':0}))
