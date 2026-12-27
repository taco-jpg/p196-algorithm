import base64,gzip,hashlib,json,pathlib
R=pathlib.Path('/workspace/scratch/ab208c869d0b')
O=R/'research_cache/following_r1_original_review'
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
out=R/'research_cache/actual_first_ancestor_following_native/attempt2'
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
old=R/'research_cache/actual_first_ancestor_following_native/attempt1';old_records={}
for rel in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/dependency-reuse.json']:
 _,z=raw(old/rel);old_records[rel]=z
oldsrc=old/'work'/pathlib.Path(a['module'].replace('.','/')+'.lean');_,z=raw(oldsrc);old_records['source']=z
absent={str(p.relative_to(old)):not p.exists() for p in [oldsrc.with_suffix('.olean'),old/'evidence/replay.json',old/'evidence/replay.log',old/'evidence/audit.json',old/'evidence/audit.log']}
assert all(absent.values())
packet_raw,packet_pin=raw(a['source_packet']['local_path']);assert packet_pin=={k:a['source_packet'][k] for k in ['bytes','sha256','git_blob']}
peer_raw,peer_pin=raw(R/'research_cache/actual_paired_twelve_selected_review/FOLLOWING_REVIEW.json')
assert peer_pin=={'bytes':60396,'sha256':'09d045acfb33fd7a500b79d753ca6075c9fcbf26152300199ba553a12f5469e2','git_blob':'f42f5464c49c63ab10d9942079166eea5f045c2a'}
collection={'schema':'p196-following-r1-original-collection-v1','operation':'DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE','raw_texts':raws,'text_path_pins':reads,'old_source_texts':source_texts,'runtime':runtime_bodies,'originals':{'following':observed},'prior_failure':{'output':str(old),'records':old_records,'absent':absent},'current_source_packet':packet_pin,'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
data={'collection':collection,'source_reviews':{'following':peer_raw}}
b=(json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode()
(O/'INPUTS.json').write_bytes(b)
z=gzip.compress(b,compresslevel=9,mtime=0);b64=base64.b64encode(z)
(O/'INPUTS.json.gz.b64').write_bytes(b64)
receipt={'schema':'p196-data-only-following-original-collection-receipt-v1','collector':pin(pathlib.Path(__file__).read_bytes()),'input':pin(b),'gzip':pin(z),'base64':pin(b64),'source_review':peer_pin,'source_packet':packet_pin,'object':op,'copied_files':len(dep),'old_source_texts':len(source_texts),'text_records':len(raws),'read_paths':len(cache),'prior_failure_absences':absent,'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
(O/'COLLECTION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
