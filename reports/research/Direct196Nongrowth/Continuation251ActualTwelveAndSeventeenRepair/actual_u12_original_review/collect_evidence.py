import base64,gzip,hashlib,json,pathlib
R=pathlib.Path('/workspace/scratch/ab208c869d0b')
O=R/'research_cache/actual_paired_twelve_selected_original_review'
O.mkdir(parents=True,exist_ok=True)
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
raws={};reads={};source_texts={};runtime_bodies={};cache={}
def raw(p):
 p=pathlib.Path(p);b=p.read_bytes();z=pin(b);raws[z['git_blob']]=b.decode();reads[str(p)]=z;return b.decode(),z
def read_pin(p):
 p=pathlib.Path(p);s=str(p)
 if s not in cache:cache[s]=pin(p.read_bytes())
 return cache[s]
out=R/'research_cache/actual_paired_twelve_selected_native/attempt1'
a=json.loads((out/'ACTIVATION.json').read_bytes());result=json.loads((out/'RESULT.json').read_bytes());records={}
for rel in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','evidence/dependency-reuse.json']:
 _,z=raw(out/rel);records[rel]=z
src=out/'work'/pathlib.Path(a['module'].replace('.','/')+'.lean');_,z=raw(src);records['source']=z
obj=src.with_suffix('.olean');bb=obj.read_bytes();op=pin(bb)
assert op['sha256']==result['stages'][0]['object_sha256']
dep={}
for d in a['dependencies']:
 dst=out/'work'/d['path'];actual=read_pin(dst);expected={k:d[k] for k in ['bytes','sha256','git_blob']}
 assert actual==expected,(str(dst),actual,expected)
 original=pathlib.Path(d['original_local_path']);original_pin=read_pin(original);assert original_pin==expected
 dep[d['path']]={'original_path':str(original),'destination_path':str(dst),'actual_original':original_pin,'actual_destination':actual}
 if d['path'].endswith('.lean'):
  s=dst.read_text();source_texts[d['path']]=s;assert pin(s.encode())==expected
for key in ['stage_helper','runtime_control','runtime_receipt']:
 s,z=raw(a[key]);runtime_bodies[key]={'pin':z,'text':s}
s,z=raw(pathlib.Path(a['runtime_receipt']).parent/'runtime_manifest.json');runtime_bodies['runtime_manifest']={'pin':z,'text':s}
s,z=raw(a['driver']['local_path']);runtime_bodies['driver']={'pin':z,'text':s}
assert z=={k:a['driver'][k] for k in ['bytes','sha256','git_blob']}
executables={k:read_pin(a[k]) for k in ['compiler','checker']}
assert executables['compiler']['sha256']==json.loads(runtime_bodies['runtime_receipt']['text'])['lean_sha256']
assert executables['checker']['sha256']==json.loads(runtime_bodies['runtime_receipt']['text'])['checker_sha256']
observed={'module':a['module'],'output':str(out),'records':records,'object':{'pin':op,'base64':base64.b64encode(bb).decode()},'dependency_file_observations':dep,'runtime_executable_observations':executables}
packet_raw,packet_pin=raw(a['source_packet']['local_path']);assert packet_pin=={k:a['source_packet'][k] for k in ['bytes','sha256','git_blob']}
original_packet_raw,original_packet_pin=raw(R/'research_cache/actual_paired_twelve_selected_review/SOURCE_PACKET.json')
peer_raw,peer_pin=raw(R/'research_cache/actual_paired_twelve_selected_review/SOURCE_REVIEW.json')
assert peer_pin=={'bytes':397578,'sha256':'ff1a60f9e48781a71d3152df43fbd12c2e71990741d6a45e8ccf52918af66dd2','git_blob':'01313ca483f57016692a8d751d002da56906be32'}
following_raw,following_pin=raw(R/'research_cache/following_r1_original_review/ORIGINAL_REVIEW.json')
assert following_pin=={'bytes':597124,'sha256':'4486dfaa2ca8a358deb5b4d099254cb81ccc48163ab81d60f889e75d70bdd816','git_blob':'fc2d17095a682c9d8c35d09c20b2f5b502c4d5aa'}
core_raw,core_pin=raw(O/'CORE_ROOT_ADMISSION.json')
assert core_pin=={'bytes':20948,'sha256':'f1d9e61d72bf38286547054d9862157d6541ea3535ad81f7979c076517aeb051','git_blob':'6da5657d671eb5ca326316be796d8fcad5c0fd6f'}
collection={'schema':'p196-actual-paired-twelve-original-collection-v1','operation':'DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE','raw_texts':raws,'text_path_pins':reads,'old_source_texts':source_texts,'runtime':runtime_bodies,'originals':{'twelve':observed},'current_source_packet':packet_pin,'original_source_packet':original_packet_pin,'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
data={'collection':collection,'source_reviews':{'twelve':peer_raw},'provider_authorities':{'following':following_raw,'core_admission':core_raw}}
b=(json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode();(O/'INPUTS.json').write_bytes(b)
z=gzip.compress(b,compresslevel=9,mtime=0);b64=base64.b64encode(z);(O/'INPUTS.json.gz.b64').write_bytes(b64)
receipt={'schema':'p196-data-only-actual-paired-twelve-original-collection-receipt-v1','collector':pin(pathlib.Path(__file__).read_bytes()),'input':pin(b),'gzip':pin(z),'base64':pin(b64),'source_review':peer_pin,'source_packet':packet_pin,'original_source_packet':original_packet_pin,'object':op,'copied_files':len(dep),'old_source_texts':len(source_texts),'text_records':len(raws),'read_paths':len(cache),'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
(O/'COLLECTION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
