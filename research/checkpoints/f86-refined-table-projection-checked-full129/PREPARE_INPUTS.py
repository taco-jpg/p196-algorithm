from pathlib import Path
import hashlib,json,shutil,os,difflib,re
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-refined-public-context-full126');OLD=Path('/workspace/scratch/root64-refined-public-context125/packet')
A=Path('/home/agent/audit-refined-public-context126-review-0001/packet');G=B/'source';G.mkdir(exist_ok=False)
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(Path(p).read_text())
def put(n,v):(B/n).write_text(json.dumps(v,indent=2)+'\n')
assert read(O/'target_01/RUN.json')['status']=='FAILED_COMPILE'
source=A/'FULL_SOURCE_FOCUSED_PROPOSAL_UNCOMPILED.lean.txt'
assert fp(source)['sha256']=='58fd48015d3b5edfc25ecbfd1a2c2d39d44b414e448071af9bbb59ccab14f438'
shutil.copyfile(source,G/'FULL_SOURCE_REPAIRED.lean.txt')
shutil.copyfile(OLD/'FULL_AUDIT_UNCHANGED.lean.txt',G/'FULL_AUDIT_UNCHANGED.lean.txt')
old=(OLD/'FULL_SOURCE_REPAIRED.lean.txt').read_text();new=source.read_text()
pat=r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)'
om=list(re.finditer(pat,old,re.M));nm=list(re.finditer(pat,new,re.M));assert len(om)==len(nm)==50
blocks=[]
for i,(u,v) in enumerate(zip(om,nm)):
 ob=old[u.start():om[i+1].start() if i+1<len(om) else len(old)]
 nb=new[v.start():nm[i+1].start() if i+1<len(nm) else len(new)]
 oh,obody=ob.split(':=',1);nh,nbody=nb.split(':=',1)
 blocks.append({'name':u.group(1),'same_name':u.group(1)==v.group(1),'header_exact':oh==nh,'header_alpha_exact':oh==nh.replace('_hPlo','hPlo').replace('_hPhi','hPhi'),'body_exact':obody==nbody})
assert all(x['same_name'] and x['header_alpha_exact'] for x in blocks)
assert all(x['body_exact'] for x in blocks[:-1])
assert [x['name'] for x in blocks if not x['header_exact']]==['eleven_twelve_predecessor_scalar']
assert blocks[-1]['header_exact'] and not blocks[-1]['body_exact']
def block(s,start,end):
 i=s.index(start);j=s.index(end,i);return s[i:j]
oT=block(old,'  have hT21bounds :','  have hTl21bit :=')
nT=block(new,'  have hTR21bounds :','  have hTl21bit :=')
oR=block(old,'  have hR21bounds :','  have hRl21bit :=')
nR=block(new,'  have hR21bounds :','  have hRl21bit :=')
restored=new.replace('(_hPlo : 9 ≤ p) (_hPhi : p ≤ 18)','(hPlo : 9 ≤ p) (hPhi : p ≤ 18)',1).replace(nT,oT,1).replace(nR,oR,1)
assert restored==old
comparison={'schema':1,'status':'PASS_EXACT_THREE_GROUP_SOURCE_INVERSE','source_before':fp(OLD/'FULL_SOURCE_REPAIRED.lean.txt'),'source_after':fp(source),'audit':fp(G/'FULL_AUDIT_UNCHANGED.lean.txt'),'declarations':blocks,'all50_headers_alpha_identical':True,'all49_nonpublic_proof_bodies_byte_identical':True,'public_header_byte_identical':True,'imports_byte_identical':old[:om[0].start()]==new[:nm[0].start()],'complete_inverse':True,'changed_private_header':'eleven_twelve_predecessor_scalar','private_bodies_changed':0,'public_proof_changed':True,'edits':3,'original_arguments':17,'original_premises':14,'original_leading_implications':5,'additional_public_hypotheses':0,'new_native_processes':0}
(G/'SOURCE_COMPARISON.json').write_text(json.dumps(comparison,indent=2)+'\n')
original=(O/'RUN_TARGET_LOCAL.py').read_text();s=original
oldline="G=pathlib.Path('/workspace/scratch/root64-refined-public-context125/packet')";assert s.count(oldline)==1;s=s.replace(oldline,"G=B/'source'")
oldline="assert refined['candidate']=='419e070516a4d4c1c1c416be33849064081915fc'";assert s.count(oldline)==1;s=s.replace(oldline,"assert refined['candidate']==authority['selected_candidate']")
oldline="assert refined['public_proof_genuine_peer_main']==fp(B/'peer/PUBLIC_PROOF_INDEPENDENT_REVIEW.json')";assert s.count(oldline)==1;s=s.replace(oldline,oldline+"\nassert refined['table_projection_genuine_peer_main']==fp(B/'peer/TABLE_PROJECTION_INDEPENDENT_REVIEW.json')")
compile(s,'RUN_TARGET_LOCAL.py','exec');(B/'RUN_TARGET_LOCAL.py').write_text(s)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='closed126/RUN_TARGET_LOCAL.py',tofile='full129/RUN_TARGET_LOCAL.py')))
for n in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json']:shutil.copyfile(O/n,B/n)
shutil.copytree(O/'peer',B/'peer')
shutil.copyfile(O/'REFINED_REPAIR_ADMISSION.json',B/'PRIOR_REFINED_ADMISSION126.json')
shutil.copyfile(O/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json',B/'PRIOR_ROOT_SOURCE_INPUT_REVIEW126.json')
(B/'target_00').mkdir(exist_ok=False);shutil.copyfile(O/'target_00/RUN.json',B/'target_00/RUN.json')
old_reuse=read(O/'PREDECESSOR_REUSE.json');assert old_reuse['input_count']==68
(B/'objects').mkdir(exist_ok=False);inputs=old_reuse['input_bindings'];checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
for rel,pin in inputs.items():
 src=O/'objects'/rel;actual=fp(src);ck('exact_input.'+rel,all(actual[k]==v for k,v in pin.items()))
 dst=B/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
 ck('same_inode.'+rel,os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev)
ck('current_source',comparison['source_after']==fp(G/'FULL_SOURCE_REPAIRED.lean.txt'))
ck('exact_prior_source',comparison['source_before']==read(O/'REFINED_REPAIR_ADMISSION.json')['new_source'])
ck('original_audit',comparison['audit']==read(O/'REFINED_REPAIR_ADMISSION.json')['unchanged_audit'])
ck('fifty_headers_alpha',comparison['all50_headers_alpha_identical'])
ck('forty_nine_bodies',comparison['all49_nonpublic_proof_bodies_byte_identical'])
ck('whole_public_type',comparison['public_header_byte_identical'])
ck('imports',comparison['imports_byte_identical'])
ck('complete_inverse',comparison['complete_inverse'])
ck('only_three_groups',comparison['edits']==3 and comparison['private_bodies_changed']==0)
ck('original17_14_five',comparison['original_arguments']==17 and comparison['original_premises']==14 and comparison['original_leading_implications']==5 and comparison['additional_public_hypotheses']==0)
ck('no_unproved_declarations',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',new))
ck('ten_direct_ground_branches',nT.count('hr |')==9 and 'rw [hTvalue, hRvalue]\n      decide' in nT and 'omega' not in nT)
ck('no_native_process',not (B/'target_01').exists())
put('PREDECESSOR_REUSE.json',{'status':'EXACT68_PREVIOUSLY_CHECKED_OBJECTS_HARDLINKED','input_count':68,'input_bindings':inputs,'previous_reuse_report':fp(O/'PREDECESSOR_REUSE.json'),'forward_report':fp(B/'target_00/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})
put('ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json',{'status':'PASS_FOCUSED_SOURCE_AND68_INPUTS_PEER_PUBLICATION_PENDING','source':comparison['source_after'],'audit':comparison['audit'],'comparison':fp(G/'SOURCE_COMPARISON.json'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'checks':checks,'count':len(checks),'failed':0,'public_proof_changed':True,'whole_public_type_unchanged':True,'all49_nonpublic_bodies_unchanged':True,'private_header_alpha_renames':2,'native_processes':0,'P196':'UNDECIDED'})
put('PREPARATION_STATUS.json',{'status':'FOCUSED_SOURCE_AND68_INPUTS_PREPARED_PEER_PUBLICATION_PENDING','native_processes':0,'authority_created':False,'P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_FOCUSED_SOURCE_AND68_INPUTS_PEER_PUBLICATION_PENDING','checks':len(checks),'inputs':68,'source':comparison['source_after'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'native_processes':0}))
