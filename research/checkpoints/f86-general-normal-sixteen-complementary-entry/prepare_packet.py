import pathlib,json,hashlib,gzip,base64,difflib,re
r=pathlib.Path(__file__).resolve().parent;p=r/'packet';p.mkdir(exist_ok=False)
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):
 q=p/n;q.parent.mkdir(parents=True,exist_ok=True)
 if isinstance(v,(dict,list)):v=json.dumps(v,indent=2,ensure_ascii=False)+'\n'
 q.write_bytes(v.encode() if isinstance(v,str) else v)
module='NormalSixteenComplementaryEntry'
for q in sorted(r.iterdir()):
 if q.is_file() and q.suffix!='.olean':put(q.name,q.read_bytes())
old=pathlib.Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002')
for name,out in [('NormalSixteenLowerWrapSuccessor.lean','Parent.lean'),('NormalSixteenLowerWrapSuccessorAudit.lean','ParentAudit.lean'),('PUBLIC_INTERFACES.json','PARENT_PUBLIC_INTERFACES.json'),('LEAN_VERIFICATION.json','PARENT_LEAN_VERIFICATION.json'),('readback/SOURCE_READBACK.json','PARENT_SOURCE_READBACK.json'),('PUBLICATION_IDENTITIES.json','PARENT_PUBLICATION_IDENTITIES.json')]:put('references/'+out,(old/name).read_bytes())
provider=pathlib.Path('/workspace/scratch/audit-complementary-future-nine-step-0001')
for name in ['ComplementaryFutureNineStep.lean','ComplementaryFutureNineStepAudit.lean','LEAN_VERIFICATION.json','compile.log','official_replay.log','imported_audit.log','compile.resource.json','official_replay.resource.json','imported_audit.resource.json']:put('references/checked_generic/'+name,(provider/name).read_bytes())
failed=pathlib.Path('/workspace/scratch/cap-normal-sixteen-successor-future-0001')
for q in sorted(failed.iterdir()):
 if q.is_file():put('prior/failed_attempt1/'+q.name,q.read_bytes())
before=(failed/(module+'.lean')).read_text();after=(r/(module+'.lean')).read_text();ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes():
 if tag!='equal':ops.append({'before_start':i,'before_end':j,'after_start':k,'after_end':l,'before':before[i:j],'after':after[k:l]})
put('EXACT_SOURCE_REPAIR.json',{'schema':1,'baseline':fp(before),'current':fp(after),'operations':ops,'operation_coordinates':'Unicode text offsets; complete UTF-8 bodies and fingerprints bound.','public_header_unchanged':True,'literal_audit_whole_unchanged':True,'new_public_premises':0,'failed_attempt_preserved':True})
carrier=(provider/'ComplementaryFutureNineStep.lean').read_text();m=re.search(r'^theorem future_nine_step_with_polarity\b[\s\S]*?(?=\n#print axioms)',carrier,re.M);assert m
body=m.group(0).rstrip()+'\n'
put('EXACT_REUSED_API_BINDINGS.json',{'schema':1,'provider':{'commit':'4cf1e3b87c67799296ea9a8a637039921e2d8a66','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-complementary-nine31-20261225','source':'future_step/ComplementaryFutureNineStep.lean','readback':'2d52be14e174677697c642719c1461b96b79b17c'},'name':'future_nine_step_with_polarity','file':'references/checked_generic/ComplementaryFutureNineStep.lean','whole_carrier':fp(carrier),'text':body,'fingerprint':fp(body),'generic_body_not_copied_or_reproved':True,'generic_imported_object_unchanged':True,'conditional_next_nine_only':True})
obj=(r/(module+'.olean')).read_bytes();z=gzip.compress(obj,compresslevel=9,mtime=0);parts=[]
for index,start in enumerate(range(0,len(z),300000)):
 b=z[start:start+300000];e=base64.b64encode(b)+b'\n';path=f'object_segments/part-{index:04d}.txt';put(path,e);parts.append({'index':index,'path':path,'offset':start,'encoded':fp(e),'decoded':fp(b)})
put('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-parts-of-single-gzip-member','parts':parts,'gzip':fp(z),'object':fp(obj)})
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());f=json.loads((failed/'LEAN_VERIFICATION.json').read_text())
put('COMPONENT_REPORT.json',{'schema':1,'status':'CHECKED_COMPONENT_FULL_ORIGINAL196_CONSUMER_UNCOMPILED','source':v['source'],'audit':v['audit'],'object':v['object'],'current_attempt':2,'actual_current_stage_seconds':[s['seconds'] for s in v['stages']],'prior_failed_compile_seconds':f['stages'][0]['seconds'],'actual_total_component_processes':4,'actual_arguments':51,'original49_plus_one_nine_preserved':True,'complete_parent_source_and_literal_conclusions_preserved':True,'extra_width_or_future_guards':0,'entry_guards_in_conclusion':['Q30=9','Q31=9'],'derived_low_carries_at31':{'Q':1,'B':0,'C':1},'Q32_exclusions':[3,8,12,17],'next_nine_propagation_conditional':True,'all28_dependency_objects_unchanged':True,'independent_review':None,'accepted_pool_change':0,'provider_calls':0,'full_original196_consumer_compiled':False,'new_finite_exploration':'One saved DATA-only exploration33 triple/114 future rows; not used as a Lean proof and not rerun.','P196':'UNDECIDED'})
put('README.md','# Actual normal Q16 entry to complementary future carries\n\nThe new actual51 theorem retains the entire lower-successor conclusion. Under Q30=9 and Q31=9, it derives the SAME future entry at31: lowQ=1, lowB=0, lowC=1, and B31=(9+backQ31)%10. It imports the already-checked future_nine_step_with_polarity unchanged, yielding Q32 not3,8,12,17 and its conditional next-nine preservation. It does not assume lowQ0, an unrelated RunFrame, or unconditional nine propagation. The existing V>=33,L>=35 consequence supplies all required room.\n\nCurrent compile, official same-object replay, and expanded literal imported audit all passed under strict60s CPU/wall,8GiB,oneCPU,64MiB stack. All28 dependency objects stayed exact. A first2.394s failed compile with two concrete numeric/zero normalization errors is retained with full inverses; source and literal public headers stayed exact. Five private row APIs are exact copies, while the existing complementary generic is imported.\n\nThe saved finite exploration is DATA-only and was performed once; none of its additional row restrictions is asserted by this component. Full original196 consumers remain uncompiled, and no provider original, native workflow, accepted pool or branch changed.\n')
inputs=sorted(x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file())
put('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'entrypoint':'CHECK_COMPONENT_DATA.py','command':['python3','CHECK_COMPONENT_DATA.py','PACKET_DIRECTORY','NEW_REPORT_PATH'],'input_paths':inputs,'input_count':len(inputs),'mode':'Pure saved DATA. No Lean, provider original, decoder, native workflow, finite enumeration or historical-suite execution.'})
print(json.dumps({'packet':str(p),'files':len(inputs)+1,'gzip_bytes':len(z),'carrier_parts':len(parts),'source_repair_groups':len(ops)}))
