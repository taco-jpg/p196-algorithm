from pathlib import Path
import json,hashlib,base64
R=Path('/workspace/scratch/ab208c869d0b')
D=R/'research_cache/growing_seventeen_zero_prefix_room_native/actual/attempt1'
OUT=R/'research_cache/growing_seventeen_zero_prefix_room_actual_failure_review'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def text_record(p):
 b=p.read_bytes();return dict(pin(b),content=b.decode('utf8'))
a=json.loads((D/'ACTIVATION.json').read_bytes());module=a['module'];rel=module.replace('.','/')
files={};binary_reads={}
for p in sorted(D.rglob('*')):
 if not p.is_file():continue
 key=str(p.relative_to(D));b=p.read_bytes();v=pin(b)
 if p.suffix=='.olean':
  v.update(binary=True,whole_local_body_read=True)
  if key=='work/'+rel+'.olean':v['base64']=base64.b64encode(b).decode()
  binary_reads[key]=dict(v)
 else:v['content']=b.decode('utf8')
 files[key]=v
contexts={}
for key,p in [('driver',a['driver']['local_path']),('stage_helper',a['stage_helper']),('runtime_control',a['runtime_control']),('runtime_receipt',a['runtime_receipt']),('source_packet',a['source_packet']['local_path'])]:
 contexts[key]=dict(text_record(Path(p)),local_path=p)
contexts['source_review']=text_record(R/'research_cache/growing_seventeen_zero_prefix_room_review/INDEPENDENT_SOURCE_REVIEW.json')
contexts['source_review_reproduction']=text_record(R/'research_cache/growing_seventeen_zero_prefix_room_review/REPRODUCTION.json')
contexts['growing17_root_admission']=text_record(R/'research_cache/growing_seventeen_zero_prefix_room_original_review/GROWING17_ROOT_ADMISSION.json')
contexts['core_root_admission']=text_record(R/'recovery/continuation253/ROOT_ADMISSION_254.json')
contexts['clock_reuse_receipt']=text_record(R/'research_cache/clock0111_provider_reuse/REUSE_RECEIPT.json')
contexts['clock_original_context']=text_record(R/'research_cache/clock0111_provider_reuse/ORIGINAL_CONTEXT_PINS.json')
runtime_reads={}
for key,p in [('compiler',a['compiler']),('checker',a['checker']),('runtime_manifest',str(Path(a['runtime_receipt']).parent/'runtime_manifest.json'))]:
 b=Path(p).read_bytes();runtime_reads[key]=dict(pin(b),local_path=p,whole_local_body_read=True)
copies=[]
for d in a['dependencies']:
 b=Path(d['original_local_path']).read_bytes();origin=pin(b);target=files['work/'+d['path']]
 assert all(origin[k]==d[k]==target[k] for k in ['bytes','sha256','git_blob']),d['path']
 copies.append({'path':d['path'],'origin_path':d['original_local_path'],'destination_path':str(D/'work'/d['path']),'origin_pin':origin,'destination_pin':{k:target[k] for k in ['bytes','sha256','git_blob']},'both_whole_local_bodies_read':True})
i={'schema':'p196-prefix-room-actual-failed-original-inputs-v1','original_directory':str(D),'files':files,'contexts':contexts,'runtime_observations':runtime_reads,'copy_observations':copies,'collection_scope':{'read_only_local_original':True,'target_object_present':('work/'+rel+'.olean' in files),'target_object_complete_base64':False,'accepted_object_copies_hashed_only':True,'provider_original_acquisitions':0,'native_executions':0,'ref_mutations':0}}
OUT.mkdir(parents=True,exist_ok=True);raw=json.dumps(i,indent=2,ensure_ascii=False)+'\n';(OUT/'INPUTS.json').write_text(raw)
receipt={'schema':'p196-original-read-only-collection-v1','input':pin(raw.encode()),'original_files':len(files),'binary_local_reads':len(binary_reads),'copy_observations':len(copies),'runtime_observations':runtime_reads,'native':0,'provider_originals':0,'refs':0}
(OUT/'COLLECTION.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
