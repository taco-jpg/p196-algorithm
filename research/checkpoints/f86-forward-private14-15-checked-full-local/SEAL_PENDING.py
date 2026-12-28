import base64,gzip,hashlib,json,pathlib,shutil
def fp_bytes(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(p):return fp_bytes(pathlib.Path(p).read_bytes())
def put(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def encode(P,obj):
    original=obj.read_bytes();packed=gzip.compress(original,mtime=0);parts=[]
    for i in range(0,len(packed),300000):
        raw=packed[i:i+300000];s=base64.b64encode(raw).decode()+'\n';name=f'object_segments/part-{i//300000:04d}.txt';p=P/name;p.parent.mkdir(exist_ok=True);p.write_text(s);parts.append({'path':name,'decoded':fp_bytes(raw),'text':fp(p)})
    assert gzip.decompress(b''.join(base64.b64decode((P/r['path']).read_text()) for r in parts))==original
    put(P/'OBJECT_ENCODING.json',{'schema':1,'codec':'gzip-mtime0-base64-segments','object':fp_bytes(original),'compressed':fp_bytes(packed),'parts':parts})
    return fp_bytes(original)
B=pathlib.Path(__file__).resolve().parent;P=B/'packet';assert not P.exists();P.mkdir()
run=json.loads((B/'target_00/RUN.json').read_text());assert run['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(run['stages'])==3
assert all(s['returncode']==0 and not s['timed_out'] for s in run['stages'])
for p in sorted(B.rglob('*')):
    if not p.is_file() or P in p.parents or B/'objects' in p.parents or p.name=='PACKET_MANIFEST.json':continue
    dst=P/p.relative_to(B);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst)
obj=B/'objects'/(run['module'].replace('.','/')+'.olean');assert encode(P,obj)==run['object']
put(P/'FULL_RESULT.json',{'schema':1,'status':'PASS_DISTINCT_LOCAL_FULL_FORWARD','source_candidate':run['candidate'],'source':run['source'],'audit':run['audit'],'object':run['object'],'public_original_binders':17,'public_original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'actual_stages':run['stages'],'axioms':run['axioms'],'input_scope':run['input_scope'],'closed_prior_full_failure':'e2c6040ac0d3c082e208e3f45637de2ce5cb7174','private15_scalar_result':'b5f25d9e0a28d156dd9b32b2815ddd6f5b33a424','private14_genuine_review_sha256':'b81cf06ad2762860c25c840ed1e93c9008429a33257d69b1b65c09148a5f051f','checked_middle':'6f9d73bcc1088fef60e5da4271d6b6c948e028a1','original_provider_reruns':0,'accepted_dependency_rebuilds':0,'route_equivalence5145':False,'native_pool_admission':False,'P196':'UNDECIDED','git_publication_pending_shared_quota':True})
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()};put(B/'PACKET_MANIFEST.json',manifest)
print(json.dumps({'packet':str(P),'files':len(manifest),'text_bytes':sum(x['bytes'] for x in manifest.values()),'object':run['object'],'stages':[(s['stage'],s['seconds']) for s in run['stages']]}))
C=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001');D=C/'packet';assert not D.exists();D.mkdir()
r=json.loads((C/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
for p in sorted(C.rglob('*')):
    if not p.is_file() or D in p.parents or p.suffix=='.olean' or p.name=='PACKET_MANIFEST.json':continue
    dst=D/p.relative_to(C);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst)
assert encode(D,C/'NormalOneFourteenFiltered.olean')==r['object']
put(D/'COMPONENT_REPORT.json',{'schema':1,'status':'THREE_PASS_GENERIC15_AND_ORIGINAL51_ACTUAL_CONSUMER','source':r['source'],'audit':r['audit'],'object':r['object'],'parent':'c887abd432f3cd3122be05236364374c849d5e19','parent_full_conclusion_preserved':True,'original_actual_inputs':51,'new_actual_inputs':0,'generic_inputs':15,'necessary_correlated_rows':{'Q29fourteen':17,'Q29fifteen':15,'Q29sixteen':15},'surviving_rows_realizability_claimed':False,'upper_width':'P30=10 implies V>=33 and L>=35','actual_stages':r['stages'],'dependency_count':r['dependency_count'],'axioms':r['axioms'],'first_failed_compile_preserved':{'seconds':14.964450153001962,'reason':'Missing open namespace UpperMismatchOneSuccessor for existing OneNextRows.','history':'history/missing_namespace01','new_axioms_accepted':False},'selected_source_correction':'Only the existing namespace opening changed before the successful complete3-stage run.','independent_peer_pending':True,'full_original196_endpoint_compiled':False,'global_closure':False,'P196':'UNDECIDED','git_publication_pending_shared_quota':True})
manifest={str(p.relative_to(D)):fp(p) for p in sorted(D.rglob('*')) if p.is_file()};put(C/'PACKET_MANIFEST.json',manifest)
print(json.dumps({'packet':str(D),'files':len(manifest),'text_bytes':sum(x['bytes'] for x in manifest.values()),'object':r['object'],'stages':[(s['stage'],s['seconds']) for s in r['stages']]}))
