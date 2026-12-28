import pathlib,json,hashlib,gzip,base64,difflib,re
r=pathlib.Path(__file__).resolve().parent;p=r/'packet';p.mkdir(exist_ok=False)
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):
 q=p/n;q.parent.mkdir(parents=True,exist_ok=True)
 if isinstance(v,(dict,list)):v=json.dumps(v,indent=2,ensure_ascii=False)+'\n'
 q.write_bytes(v.encode() if isinstance(v,str) else v)
for q in sorted(r.iterdir()):
 if q.is_file() and q.suffix!='.olean':put(q.name,q.read_bytes())
old=pathlib.Path('/workspace/scratch/cap-normal-sixteen-zero-cut-0001')
for name,out in [('NormalSixteenZeroCutExclusion.lean','Parent.lean'),('NormalSixteenZeroCutExclusionAudit.lean','ParentAudit.lean'),('PUBLIC_INTERFACES.json','PARENT_PUBLIC_INTERFACES.json'),('LEAN_VERIFICATION.json','PARENT_LEAN_VERIFICATION.json'),('readback/SOURCE_READBACK.json','PARENT_SOURCE_READBACK.json'),('PUBLICATION_IDENTITIES.json','PARENT_PUBLICATION_IDENTITIES.json')]:put('references/'+out,(old/name).read_bytes())
for directory,name,out in [('uniform-two-lower-mismatch-0001','TwoLowerMismatchTransition.lean','ExistingLowerMismatch.lean'),('root64-uniform-one-boundary','UniformOneBoundary.lean','ExistingTerminalRoom.lean')]:put('references/'+out,(pathlib.Path('/workspace/scratch')/directory/name).read_bytes())
failed=pathlib.Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0001')
for q in sorted(failed.iterdir()):
 if q.is_file():put('prior/failed_attempt1/'+q.name,q.read_bytes())
before=(failed/'NormalSixteenLowerWrapSuccessor.lean').read_text();after=(r/'NormalSixteenLowerWrapSuccessor.lean').read_text();ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes():
 if tag!='equal':ops.append({'before_start':i,'before_end':j,'after_start':k,'after_end':l,'before':before[i:j],'after':after[k:l]})
put('EXACT_SOURCE_REPAIR.json',{'schema':1,'baseline':fp(before),'current':fp(after),'operations':ops,'operation_coordinates':'Unicode text offsets; complete UTF-8 bodies and fingerprints bound.','public_header_unchanged':True,'literal_audit_whole_unchanged':True,'new_public_premises':0,'failed_attempt_preserved':True})
apis=[]
for file,name in [('references/ExistingTerminalRoom.lean','matched_terminal_room'),('references/ExistingLowerMismatch.lean','lower_mismatch_scalar')]:
 text=(p/file).read_text();m=re.search(r'^(?:private )?theorem '+name+r'\b[\s\S]*?(?=\n(?:private theorem|theorem|def) )',text,re.M);assert m
 body=m.group(0).rstrip()+'\n';apis.append({'name':name,'file':file,'whole_carrier':fp(text),'text':body,'fingerprint':fp(body)})
put('EXACT_REUSED_API_BINDINGS.json',{'schema':1,'bindings':apis,'same_terminal_room_object_already_imported':True,'lower_scalar_is_exact_private_copy_only':True,'incompatible_RunFrame_endpoint_not_invoked':True})
obj=(r/'NormalSixteenLowerWrapSuccessor.olean').read_bytes();z=gzip.compress(obj,compresslevel=9,mtime=0);parts=[]
for index,start in enumerate(range(0,len(z),300000)):
 b=z[start:start+300000];e=base64.b64encode(b)+b'\n';path=f'object_segments/part-{index:04d}.txt';put(path,e);parts.append({'index':index,'path':path,'offset':start,'encoded':fp(e),'decoded':fp(b)})
put('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-parts-of-single-gzip-member','parts':parts,'gzip':fp(z),'object':fp(obj)})
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());f=json.loads((failed/'LEAN_VERIFICATION.json').read_text())
put('COMPONENT_REPORT.json',{'schema':1,'status':'CHECKED_COMPONENT_FULL_ORIGINAL196_CONSUMER_UNCOMPILED','source':v['source'],'audit':v['audit'],'object':v['object'],'current_attempt':2,'actual_current_stage_seconds':[s['seconds'] for s in v['stages']],'prior_failed_compile_seconds':f['stages'][0]['seconds'],'actual_total_component_processes':4,'actual_arguments':51,'original49_plus_one_nine_preserved':True,'complete_parent_source_and_literal_conclusions_preserved':True,'extra_width_or_future_guards':0,'conditional_support':{'Q30=18':[3,4,9],'Q30=9':[4,5,6,9]},'terminal_case':'V=31,L=33,U31=3,P31=10','interior_case':'V>=33,L>=35,A31+3=U31,P31=A31+10,Matched A V31(A31)','Q30=9_forced_room':'V>=33,L>=35','all26_dependency_objects_unchanged':True,'independent_review':None,'accepted_pool_change':0,'provider_calls':0,'full_original196_consumer_compiled':False,'P196':'UNDECIDED'})
put('README.md','# SAME-history normal Q16 lower successor\n\nThe public theorem preserves the entire checked Q30=17-exclusion conclusion and all 51 original49-plus-two arguments. It proves U31 between3 and9, with supports {3,4,9} for Q30=18 and {4,5,6,9} for Q30=9.\n\nThe exact terminal-width case is included: V=31 forces L=33,U31=3,P31=10. Otherwise the SAME ancestors return to Matched A V31(A31), with A31+3=U31 and P31=A31+10. The existing matched_terminal_room theorem then forces V>=33,L>=35; the Q30=9 branch necessarily has this room. No extra public width or future-frame guard is assumed.\n\nSix exact private copies retain five row APIs and the existing lower-mismatch scalar. The incompatible RunFrame endpoint is not applied. Current compilation, official same-object replay and expanded literal imported audit all passed under strict60s CPU/wall,8GiB,oneCPU,64MiB stack. The first13.869s failure is preserved with exact corrective deltas; its missing private scalar lower-bound premise is supplied by already-derived SAME-history facts. All26 dependency objects remain exact.\n\nThis is a checked conditional component. The full original196 consumer is not compiled here; no native workflow, provider original or accepted-pool mutation occurred.\n')
inputs=sorted(x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file())
put('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'entrypoint':'CHECK_COMPONENT_DATA.py','command':['python3','CHECK_COMPONENT_DATA.py','PACKET_DIRECTORY','NEW_REPORT_PATH'],'input_paths':inputs,'input_count':len(inputs),'mode':'Pure saved DATA. No Lean, provider original, decoder, native workflow or historical-suite execution.'})
print(json.dumps({'packet':str(p),'files':len(inputs)+1,'gzip_bytes':len(z),'carrier_parts':len(parts),'source_repair_groups':len(ops)}))
