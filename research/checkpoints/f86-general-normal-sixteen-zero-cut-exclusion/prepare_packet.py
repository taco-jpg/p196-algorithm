import pathlib,json,hashlib,gzip,base64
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
old=pathlib.Path('/workspace/scratch/cap-normal-sixteen-exit-0002')
for a,b in [('NormalSixteenExit.lean','NormalSixteenExit.lean'),('NormalSixteenExitAudit.lean','NormalSixteenExitAudit.lean'),('PUBLIC_INTERFACES.json','PARENT_PUBLIC_INTERFACES.json'),('LEAN_VERIFICATION.json','PARENT_LEAN_VERIFICATION.json'),('readback/SOURCE_READBACK.json','PARENT_SOURCE_READBACK.json')]:put('references/'+b,(old/a).read_bytes())
for directory,file,out in [('uniform-two-lower-mismatch-0001','TwoLowerMismatchTransition.lean','ExistingLowerMismatch.lean'),('uniform-lower-mismatch-base6-return-0001','LowerMismatchBaseSixReturn.lean','ExistingBaseSixReturn.lean')]:put('references/'+out,(pathlib.Path('/workspace/scratch')/directory/file).read_bytes())
obj=(r/'NormalSixteenZeroCutExclusion.olean').read_bytes();z=gzip.compress(obj,compresslevel=9,mtime=0);parts=[]
for index,start in enumerate(range(0,len(z),300000)):
 b=z[start:start+300000];e=base64.b64encode(b)+b'\n';path=f'object_segments/part-{index:04d}.txt';put(path,e);parts.append({'index':index,'path':path,'offset':start,'encoded':fp(e),'decoded':fp(b)})
put('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-parts-of-single-gzip-member','parts':parts,'gzip':fp(z),'object':fp(obj)})
v=json.loads((r/'LEAN_VERIFICATION.json').read_text())
put('COMPONENT_REPORT.json',{'schema':1,'status':'CHECKED_COMPONENT_FULL_ORIGINAL196_CONSUMER_UNCOMPILED','source':v['source'],'audit':v['audit'],'object':v['object'],'first_attempt_three_stage_success':True,'actual_stage_seconds':[s['seconds'] for s in v['stages']],'generic_arguments':21,'actual_arguments':51,'original49_plus_one_nine_preserved':True,'complete_parent_conclusion_preserved':True,'extra_width_or_future_guards':0,'excluded_row':[8,17,0,0],'surviving_rows':[[8,18,0,1],[9,9,1,0]],'all25_dependency_objects_unchanged':True,'new_independent_review':None,'accepted_pool_change':0,'provider_calls':0,'full_original196_consumer_compiled':False,'P196':'UNDECIDED'})
put('README.md','# SAME-history normal Q16 zero-cut exclusion\n\nThe new generic theorem excludes the simultaneous zero reflected U/T/R cuts when the SAME predecessor has P_i=2, U_i=12 and T_i=4. The growing P emission supplies U_next>=2; the exact U/T low carries and next-row equations give the contradiction.\n\nThe actual theorem preserves the entire checked NormalSixteenExit conclusion and all 51 original49-plus-two arguments, without an extra width or future-frame guard. It removes Q30=17 and retains the two exact Q30=18 and Q30=9 rows. Existing lower-mismatch endpoints require a different RunFrame and were inspected without duplicating their theorems.\n\nThe new source, official replay and complete expanded literal imported audit passed on the first attempt under strict 60-second,8-GiB,one-CPU,64-MiB-stack limits. The same checked object and all25 unchanged dependencies are bound. Full original196 consumers remain uncompiled; no accepted pool or provider route changed.\n')
inputs=sorted(x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file())
put('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'entrypoint':'CHECK_COMPONENT_DATA.py','command':['python3','CHECK_COMPONENT_DATA.py','PACKET_DIRECTORY','NEW_REPORT_PATH'],'input_paths':inputs,'input_count':len(inputs),'mode':'Pure saved DATA; no Lean, provider, original, decoder, native workflow or historical suite execution.'})
print(json.dumps({'packet':str(p),'files':len(inputs)+1,'gzip_bytes':len(z),'carrier_parts':len(parts)}))
