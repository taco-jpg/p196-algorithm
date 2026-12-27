import base64,gzip,hashlib,json,pathlib
R=pathlib.Path('/workspace/scratch/ab208c869d0b')
O=R/'research_cache/paired_terminal_room_original_review'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
raws={}; reads={}; source_texts={}; observed={}; runtime_bodies={}
def raw(p):
 p=pathlib.Path(p); b=p.read_bytes(); z=pin(b); raws[z['git_blob']]=b.decode(); reads[str(p)]=z; return b.decode(),z
cache={}
def read_pin(p):
 p=pathlib.Path(p); s=str(p)
 if s not in cache:
  cache[s]=pin(p.read_bytes())
 return cache[s]
for label,folder in [('terminal','actual_paired_terminal_native'),('room','actual_paired_stop_three_room_native')]:
 out=R/'research_cache'/folder/'attempt1'; a=json.loads((out/'ACTIVATION.json').read_bytes()); result=json.loads((out/'RESULT.json').read_bytes()); records={}
 for rel in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','evidence/dependency-reuse.json']:
  _,z=raw(out/rel); records[rel]=z
 src=out/'work'/pathlib.Path(a['module'].replace('.','/')+'.lean'); _,z=raw(src); records['source']=z
 obj=src.with_suffix('.olean'); bb=obj.read_bytes(); op=pin(bb); assert op['sha256']==result['stages'][0]['object_sha256']; objects={'pin':op,'base64':base64.b64encode(bb).decode()}
 dep={}
 for d in a['dependencies']:
  dst=out/'work'/d['path']; actual=read_pin(dst); expected={k:d[k] for k in ['bytes','sha256','git_blob']}; assert actual==expected,(str(dst),actual,expected)
  original=pathlib.Path(d['original_local_path']); original_pin=read_pin(original); assert original_pin==expected
  dep[d['path']]={'original_path':str(original),'destination_path':str(dst),'actual_original':original_pin,'actual_destination':actual}
  if d['path'].endswith('.lean'):
   s=dst.read_text(); source_texts[d['path']]=s; assert pin(s.encode())==expected
 for key in ['stage_helper','runtime_control','runtime_receipt']:
  s,z=raw(a[key]); runtime_bodies[key]={'pin':z,'text':s}
 manifest=pathlib.Path(a['runtime_receipt']).parent/'runtime_manifest.json'; s,z=raw(manifest); runtime_bodies['runtime_manifest']={'pin':z,'text':s}
 s,z=raw(a['driver']['local_path']); runtime_bodies['driver']={'pin':z,'text':s}; assert z=={k:a['driver'][k] for k in ['bytes','sha256','git_blob']}
 executable={k:read_pin(a[k]) for k in ['compiler','checker']}
 assert executable['compiler']['sha256']==json.loads(runtime_bodies['runtime_receipt']['text'])['lean_sha256']
 assert executable['checker']['sha256']==json.loads(runtime_bodies['runtime_receipt']['text'])['checker_sha256']
 observed[label]={'module':a['module'],'output':str(out),'records':records,'object':objects,'dependency_file_observations':dep,'runtime_executable_observations':executable}
result={'schema':'p196-paired-terminal-room-original-collection-v1','operation':'DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE','raw_texts':raws,'text_path_pins':reads,'old_source_texts':source_texts,'runtime':runtime_bodies,'originals':observed,'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
b=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode(); (O/'COLLECTED_INPUTS.json').write_bytes(b)
z=gzip.compress(b,compresslevel=9,mtime=0); b64=base64.b64encode(z); (O/'COLLECTED_INPUTS.json.gz.b64').write_bytes(b64)
manifest={'schema':'p196-data-only-original-collection-receipt-v1','collector':pin(pathlib.Path(__file__).read_bytes()),'collected_input':pin(b),'gzip':pin(z),'base64':pin(b64),'originals':{k:{'object':v['object']['pin'],'records':v['records'],'copied_files':len(v['dependency_file_observations'])} for k,v in observed.items()},'text_records':len(raws),'old_source_texts':len(source_texts),'read_paths':len(cache),'native_processes':0,'provider_original_acquisitions':0,'ref_mutations':0}
(O/'COLLECTION_RECEIPT.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest,indent=2))
