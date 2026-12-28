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
run=json.loads((B/'target_01/RUN.json').read_text());assert run['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(run['stages'])==3
assert all(s['returncode']==0 and not s['timed_out'] for s in run['stages'])
binary_rows=[]
for p in sorted(B.rglob('*')):
    if not p.is_file() or P in p.parents or B/'objects' in p.parents or p.name=='PACKET_MANIFEST.json':continue
    raw=p.read_bytes()
    try:raw.decode('utf-8')
    except UnicodeDecodeError:
        n='derived_binary_segments/part-%04d.txt'%len(binary_rows);dst=P/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(base64.b64encode(raw).decode()+'\n');binary_rows.append({'original_path':str(p.relative_to(B)),'original':fp_bytes(raw),'encoded_path':n,'encoded':fp(dst),'codec':'base64'});continue
    dst=P/p.relative_to(B);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst)
put(P/'DERIVED_BINARY_ENCODING.json',{'schema':1,'rows':binary_rows,'packaging_only':True})
obj=B/'objects'/(run['module'].replace('.','/')+'.olean');assert encode(P,obj)==run['object']
put(P/'FULL_RESULT.json',{'schema':1,'status':'PASS_DISTINCT_LOCAL_FULL_REFINED','source_candidate':run['candidate'],'source':run['source'],'audit':run['audit'],'object':run['object'],'public_original_binders':17,'public_original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'actual_stages':run['stages'],'axioms':run['axioms'],'input_scope':run['input_scope'],'genuine_source_review':run['genuine_source_review'],'focused_author':'0702f3887c74399ac34156717068ceb16c4beb88','focused_genuine_review':'8432e82d2a17c6b09c15a5c483a90b78cd5cc45b','focused_genuine_readback':'981d1f0f59b51b9ef2fdce37912ea15b970d32fa','diagnostic128_result':'2332b222a9cd5c5164aa60f51f08a69e08e0f86c','closed_full126':'b79048e1da986606070529485d3c93318caedc5d','checked_forward':'c9978b95c85fb42bd60b8055401e88db7209d766','checked_middle':'6f9d73bcc1088fef60e5da4271d6b6c948e028a1','original_provider_reruns':0,'accepted_dependency_rebuilds':0,'route_equivalence5145':False,'native_pool_admission':False,'P196':'UNDECIDED'})
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()};put(B/'PACKET_MANIFEST.json',manifest)
print(json.dumps({'packet':str(P),'files':len(manifest),'text_bytes':sum(x['bytes'] for x in manifest.values()),'object':run['object'],'stages':[(s['stage'],s['seconds']) for s in run['stages']]}))
