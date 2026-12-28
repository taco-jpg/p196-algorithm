import base64,gzip,hashlib,json,pathlib,shutil
root=pathlib.Path(__file__).resolve().parent;packet=root/'packet';packet.mkdir(exist_ok=False)
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-eighteen-filter-0001');prior=pathlib.Path('/workspace/scratch/cap-normal-sixteen-terminal-room-0001')
module='NormalSixteenTerminalRoom'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):
 p=packet/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
names=[module+'.lean',module+'Audit.lean','BUILD_SOURCE.py','SEAL_COMPONENT.py','NEW_LEMMAS.lean.txt','ACTUAL_BODY.lean.txt','PUBLIC_INTERFACES.json','PARENT_CONCLUSION_RETENTION.json','INPUT_OBJECT_BINDINGS.json','verify_three_stages.py','LEAN_VERIFICATION.json','EXACT_ATTEMPT2_REPAIR.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
for n in names:shutil.copyfile(root/n,packet/n)
hist=['BUILD_SOURCE.py','NEW_LEMMAS.lean.txt','ACTUAL_BODY.lean.txt',module+'.lean',module+'Audit.lean','PUBLIC_INTERFACES.json','PARENT_CONCLUSION_RETENTION.json','INPUT_OBJECT_BINDINGS.json','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']
for n in hist:
 p=packet/'history/attempt1'/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(prior/n,p)
refs={'NormalSixteenEighteenFilter.lean':parent/'NormalSixteenEighteenFilter.lean','NormalSixteenEighteenFilterAudit.lean':parent/'NormalSixteenEighteenFilterAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'LEAN_VERIFICATION.json','UniformNineEntry.lean':pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean')}
for n,p in refs.items():
 (packet/'references').mkdir(exist_ok=True);shutil.copyfile(p,packet/'references'/n)
save('REFERENCE_BINDINGS.json',{'schema':1,'parent':{'commit':'42597312e27b9d62218f9bb1f0c2a9eb931fd0d7','root':'research/checkpoints/f86-general-normal-sixteen-eighteen-filter','readback':'942bdb2041bd3cf99630e33a4a798c0222cc5518'},'original49_source':{'commit':'15ea64a76d9641bc547817268a071e334e83b16a','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},'rows':{n:fp(p.read_bytes()) for n,p in refs.items()}})
s=(root/(module+'.lean')).read_text();old=refs['NormalSixteenEighteenFilter.lean'].read_text();copies=[]
for n in ['row_bit','row_low','row_ng']:
 i=s.index('private theorem '+n);j=s.index('\nprivate theorem ',i+1);a=s[i:j].strip()
 oi=old.index('private theorem '+n);oj=old.index('\nprivate theorem ',oi+1);b=old[oi:oj].strip();assert a==b
 copies.append({'name':n,'current_start':i,'prior_start':oi,'whole_text':a,'fingerprint':fp(a)})
save('EXACT_PRIVATE_COPIES.json',{'schema':1,'count':3,'copies':copies,'head_derivation_note':'The four-line P0=10 consequence is the same direct folded-emission calculation already used in the checked lower-return boundary branch. It is followed by its P-to-U application to obtain U0=1.'})
d=json.loads((root/'EXACT_ATTEMPT2_REPAIR.json').read_text());before=d['changes'][0]['before'];after=d['changes'][0]['after'];failed=(prior/(module+'.lean')).read_text();assert failed.count(before)==1 and s==failed.replace(before,after,1);assert (root/(module+'Audit.lean')).read_bytes()==(prior/(module+'Audit.lean')).read_bytes();d['whole_source_before']=fp(failed);d['whole_source_after']=fp(s);d['whole_audit_unchanged']=fp((root/(module+'Audit.lean')).read_bytes());d['source_forward_inverse']={'before':before,'after':after};save('EXACT_ATTEMPT2_REPAIR.json',d)
binary=(root/(module+'.olean')).read_bytes();gz=gzip.compress(binary,mtime=0);parts=[]
for i,off in enumerate(range(0,len(gz),300000)):
 chunk=gz[off:off+300000];enc=base64.b64encode(chunk).decode()+'\n';name=f'object_segments/part-{i:04d}.txt';p=packet/name;p.parent.mkdir(exist_ok=True);p.write_text(enc);parts.append({'index':i,'offset':off,'path':name,'encoded':fp(enc),'decoded':fp(chunk)})
save('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','parts':parts,'gzip':fp(gz),'object':fp(binary)})
v=json.loads((root/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
save('COMPONENT_REPORT.json',{'schema':1,'status':v['status'],'source':v['source'],'audit':v['audit'],'object':v['object'],'public_interfaces':json.loads((root/'PUBLIC_INTERFACES.json').read_text()),'actual_arguments':51,'original49_plus_hOne_hNine':True,'whole_parent_source_and_literal_conclusions_retained':True,'new_public_assumptions':[],'new_width_premises':0,'derived_room':['33 <= V','35 <= L'],'SAME_next_ancestor':['A31+3=U31','P31=A31+10','Matched A V31(A31)'],'prior_terminal_V31_L33_case_excluded':True,'current_stage_seconds':[x['seconds'] for x in v['stages']],'failed_attempts_retained':[{'compile_seconds':2.0614957100005995,'returncode':1,'object':None,'replay':None,'audit':None,'finding':'L-to33 simplification changed T/R before low-carry equalities could rewrite. Fixed only the index transport.'}],'dependency_count':30,'axioms':v['axioms'],'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'native_or_provider_calls':0,'independent_review':None,'P196':'UNDECIDED'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED','new_module':module,'current_actual_arguments':51,'new_public_assumptions':[],'new_private_proofs':2,'exact_private_row_copies':3,'scope':'Both retained Q30 alternatives in the existing U28=1/U29=9 branch. The old parent conclusion remains whole; its terminal boundary alternative is now excluded, without a width premise.','original_provider_calls':0,'old_Lean_reruns':0,'old_finite_enumeration_reruns':0,'historical_full5145_runtime_equivalence_established':False,'full_original196_endpoint_acceptance':False,'native_gate_approval':False,'P196':'UNDECIDED'})
print(json.dumps({'files':sum(x.is_file() for x in packet.rglob('*')),'parts':len(parts),'source':v['source'],'audit':v['audit'],'object':v['object']}))
