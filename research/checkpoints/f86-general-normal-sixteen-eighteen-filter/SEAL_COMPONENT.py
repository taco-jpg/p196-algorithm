import base64,gzip,hashlib,json,pathlib,re,shutil
root=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-successor-future-0002')
packet=root/'packet';packet.mkdir(exist_ok=False)
module='NormalSixteenEighteenFilter'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):
 p=packet/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
names=[module+'.lean',module+'Audit.lean','BUILD_SOURCE.py','NEW_LEMMAS.lean.txt','ACTUAL_BODY.lean.txt','PUBLIC_INTERFACES.json','INPUT_OBJECT_BINDINGS.json','verify_three_stages.py','LEAN_VERIFICATION.json','PARENT_CONCLUSION_RETENTION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
for n in names:shutil.copyfile(root/n,packet/n)
refs={'NormalSixteenComplementaryEntry.lean':parent/'NormalSixteenComplementaryEntry.lean','NormalSixteenComplementaryEntryAudit.lean':parent/'NormalSixteenComplementaryEntryAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'LEAN_VERIFICATION.json','SAVED_NEW_FUTURE_PORTS.json':parent/'NEW_FUTURE_PORTS.json','UniformNineEntry.lean':pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean')}
for n,p in refs.items():
 (packet/'references').mkdir(exist_ok=True);shutil.copyfile(p,packet/'references'/n)
refrows={n:fp((packet/'references'/n).read_bytes()) for n in refs}
save('REFERENCE_BINDINGS.json',{'schema':1,'parent':{'commit':'af42ad18f6317a30c7264ab3a10de00b223208e6','root':'research/checkpoints/f86-general-normal-sixteen-complementary-entry','readback':'6dd9bef30fb85f7b1a44592c4c02b38fcc2ea986'},'original49_source':{'commit':'15ea64a76d9641bc547817268a071e334e83b16a','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},'rows':refrows,'finite_report_reuse':'Verbatim saved finite discovery from the previous component; no enumeration rerun. Current conclusions are proved in new Lean terms.'})
source=(packet/(module+'.lean')).read_text();old=refs['NormalSixteenComplementaryEntry.lean'].read_text();copies=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow']:
 marker='private theorem '+n;start=source.index(marker);end=source.find('\nprivate theorem ',start+len(marker))
 if n=='row_grow':end=source.index('\ndef EighteenNextRows',start)
 before_start=old.index(marker);before_end=old.find('\nprivate theorem ',before_start+len(marker))
 a=source[start:end].strip();b=old[before_start:before_end].strip();assert a==b
 copies.append({'name':n,'current_start':start,'prior_start':before_start,'normalized_boundary':'strip surrounding whitespace only','whole_text':a,'fingerprint':fp(a)})
save('EXACT_PRIVATE_COPIES.json',{'schema':1,'count':5,'copies':copies})
binary=(root/(module+'.olean')).read_bytes();compressed=gzip.compress(binary,mtime=0);parts=[]
for i,off in enumerate(range(0,len(compressed),300000)):
 chunk=compressed[off:off+300000];text=base64.b64encode(chunk).decode()+'\n';name=f'object_segments/part-{i:04d}.txt';p=packet/name;p.parent.mkdir(exist_ok=True);p.write_text(text)
 parts.append({'index':i,'offset':off,'path':name,'encoded':fp(text),'decoded':fp(chunk)})
save('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','parts':parts,'gzip':fp(compressed),'object':fp(binary)})
v=json.loads((root/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
save('COMPONENT_REPORT.json',{'schema':1,'status':v['status'],'source':v['source'],'audit':v['audit'],'object':v['object'],'public_interfaces':json.loads((root/'PUBLIC_INTERFACES.json').read_text()),'generic_arguments':12,'actual_arguments':51,'original49_plus_hOne_hNine':True,'whole_parent_source_and_literal_conclusions_retained':True,'new_width_premises':0,'six_correlated_rows':True,'grouped_final_U31_values':[4,9],'excluded_Q31_when_Q30_18':[8,12,13,17],'terminal_V31_L33_U31_3_retained':True,'SAME_A_P_U_witnesses':True,'prior_finite_report_reused_without_rerun':True,'current_stage_seconds':[s['seconds'] for s in v['stages']],'current_source_attempts':1,'current_failed_attempts':0,'dependency_count':v['dependency_count'],'axioms':v['axioms'],'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'native_or_provider_calls':0,'independent_review':None,'P196':'UNDECIDED'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED','new_module':module,'new_public_declarations':['future_eighteen_excludes_bad_next','same_u26_nine_one_nine_eighteen_next_rows'],'current_actual_arguments':51,'new_public_assumptions':[],'new_private_arithmetic_proofs':3,'exact_private_row_copies':5,'future_scope':'Only Q30=18. The Q30=9 conclusion and its complementary-entry result are retained unchanged through the whole parent conclusion. No RunFrame is assumed at 30 or 31.','original_provider_calls':0,'old_Lean_reruns':0,'old_finite_enumeration_reruns':0,'historical_full5145_runtime_equivalence_established':False,'full_original196_endpoint_acceptance':False,'native_gate_approval':False,'P196':'UNDECIDED'})
print(json.dumps({'files':sum(p.is_file() for p in packet.rglob('*')),'object_parts':len(parts),'object':fp(binary)}))
