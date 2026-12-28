import base64,gzip,hashlib,json,pathlib
B=pathlib.Path(__file__).resolve().parent;W=B/'full_local';P=B/'packet';P.mkdir(exist_ok=False)
S=pathlib.Path('/workspace/scratch/root64-middle-predecessor-repair106/packet')
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,b):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def js(n,v):put(n,(json.dumps(v,indent=2)+'\n').encode())
r=json.loads((W/'RUN.json').read_text());assert r['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
obj=(W/'objects/P196/Actual196NongrowthAdjacency'/f'{NAME}.olean').read_bytes();assert fp(obj)==r['object']
for n in ['RUN.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','full_literal_audit.log','full_literal_audit.resource.json']:put(n,(W/n).read_bytes())
for n in ['RUN_FULL_LOCAL.py','LOCAL_FULL_AUTHORITY.json','ROOT_SOURCE_ADMISSION.json','ADMIT_REVIEW.py','SEAL_FULL_RESULT.py']:put(n,(B/n).read_bytes())
put('source/'+NAME+'.lean',(W/'P196/Actual196NongrowthAdjacency'/f'{NAME}.lean').read_bytes())
put('FullTypeAudit.lean',(W/'FullTypeAudit.lean').read_bytes());put('PUBLIC_TYPES.json',(S/'PUBLIC_TYPES.json').read_bytes())
pinfile=pathlib.Path('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json');pins=json.loads(pinfile.read_text())
js('inputs/ACCEPTED63.json',pins['accepted_objects']);js('inputs/RUNTIME5.json',pins['runtime_components'])
for k in range(0,len(pins['standard_objects']),250):js(f'inputs/STANDARD1471_part{k//250:02d}.json',pins['standard_objects'][k:k+250])
js('inputs/ORIGINAL_PIN_MANIFEST.json',{'path':str(pinfile),**fp(pinfile.read_bytes()),'accepted':63,'standard':1471,'runtime_components':5,'full5145_runtime_equivalence':False})
compressed=gzip.compress(obj,compresslevel=9,mtime=0);parts=[]
for i,start in enumerate(range(0,len(compressed),300000)):
 chunk=compressed[start:start+300000];encoded=base64.b64encode(chunk)+b'\n';n=f'object_segments/part-{i:04d}.txt';put(n,encoded);parts.append({'index':i,'offset':start,'path':n,'encoded':fp(encoded),'decoded':fp(chunk)})
js('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','parts':parts,'gzip':fp(compressed),'object':fp(obj),'module':'P196.Actual196NongrowthAdjacency.'+NAME})
js('FULL_LOCAL_RESULT.json',{'schema':1,**r,'source_readback':'6fb398916af035d9aa64577d7b46ff71b8069f4c','genuine_source_review':'87d8b8ca0c547bee1dfc6b7bb5a0d84463e5fae9','genuine_readback':'72ab13ed31eecf4f9d11c0935aae184221168990','root_authority':'bd9a6b1fa16bb1dfc77f0f5600b75bb84d3eb5b8','original_binders':17,'original_premises':14,'conclusion_implications':5,'new_public_premises':0,'historical_full_failure':'e9de026e69d84c63a911de9dedef4cb836151cbd','historical_R98_OOM_declaration_localized':False})
manifest={str(p.relative_to(P)):fp(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file()};(B/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'paths':len(manifest),'gzip':fp(compressed),'object':fp(obj),'segments':len(parts),'total_text_bytes':sum(x['bytes'] for x in manifest.values())}))
