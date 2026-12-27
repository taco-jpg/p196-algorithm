#!/usr/bin/env python3
"""Read only the completed local originals and already-reviewed authorities."""
import argparse,base64,gzip,hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
def collect():
 texts={};cache={}
 def read(path,body=True):
  p=Path(path);key=(str(p),body)
  if key in cache:return cache[key]
  raw=p.read_bytes();v={'local_path':str(p),**pin(raw),'whole_body_actually_read':True}
  if body:texts[v['git_blob']]=raw.decode();v['text_blob']=v['git_blob']
  cache[key]=v;return v
 def tree(p):return {f.relative_to(p).as_posix():read(f,f.suffix!='.olean') for f in sorted(p.rglob('*')) if f.is_file()}
 configs={
  'odd_one_ten':('odd_one_ten_corridor_native/attempt2','odd_one_ten_corridor_r1_review','odd_one_ten_corridor_native/attempt1'),
  'odd_departures':('odd_terminal_departures_native/attempt1','odd_terminal_departures_review',None),
  'small_room':('paired_stop_three_room_native/attempt1','paired_stop_three_room_review',None),
  'actual_paired':('actual_mirrored_paired_exit_native/attempt2','actual_mirrored_paired_exit_review','actual_mirrored_paired_exit_native/attempt1')}
 lanes={};first=None
 for key,(folder,review,failed) in configs.items():
  d=ROOT/'research_cache'/folder;a=json.loads((d/'ACTIVATION.json').read_text());reuse=json.loads((d/'evidence/dependency-reuse.json').read_text());first=first or a
  packet_path=Path(a['source_packet']['local_path']);raw=packet_path.read_bytes();packet=json.loads(raw);members={}
  source_paths=[n for n,v in packet['files'].items() if all(v[k]==packet['source'][k] for k in ['bytes','sha256','git_blob'])];audit_paths=[n for n,v in packet['files'].items() if all(v[k]==packet['audit'][k] for k in ['bytes','sha256','git_blob'])];assert len(source_paths)==len(audit_paths)==1
  source_path=source_paths[0];audit_path=audit_paths[0]
  if 'source_path' in packet:assert source_path==packet['source_path']
  if 'audit_path' in packet:assert audit_path==packet['audit_path']
  for name in [source_path,audit_path,'ENDPOINTS.json']:
   v=packet['files'][name];t=v['content'];pp=pin(t.encode());assert all(pp[k]==v[k] for k in pp);texts[pp['git_blob']]=t;members[name]={'local_path':str(packet_path)+'#'+name,**pp,'text_blob':pp['git_blob'],'whole_body_actually_read':True}
  projection={'schema':packet['schema'],'module':packet['module'],'source_path':source_path,'audit_path':audit_path,'source':packet['source'],'audit':packet['audit'],'full_endpoint_count':packet['full_endpoint_count'],'members':members}
  auth={'source_packet':{'local_path':str(packet_path),**pin(raw),'whole_body_actually_read':True},'source_review':read(ROOT/'research_cache'/review/'REVIEW.json')}
  rep=ROOT/'research_cache'/review/'REPRODUCTION_RESULT.json'
  if rep.exists():auth['source_review_reproduction']=read(rep)
  lanes[key]={'original_directory':str(d),'original_files':tree(d),'dependency_origin_files':{n:read(v['source'],not n.endswith('.olean')) for n,v in reuse['files'].items()},'authorities':auth,'packet_projection':projection,'failure_files':tree(ROOT/'research_cache'/failed) if failed else {}}
 cont=ROOT/'research_cache/actual_mirrored_paired_exit_native/audit_continuation2';lanes['actual_paired']['continuation_files']=tree(cont)
 lanes['actual_paired']['authorities'].update({'continuation_source_review':read(ROOT/'research_cache/audit_continuation_review/REVIEW.json'),'continuation_review_reproduction':read(ROOT/'research_cache/audit_continuation_review/REPRODUCTION.json')})
 common={k:read(path,body) for k,path,body in [('helper',first['stage_helper'],True),('driver',first['driver']['local_path'],True),('continuation_driver',ROOT/'recovery/run_bound_audit_continuation.py',True),('runtime_control',first['runtime_control'],True),('runtime_receipt',first['runtime_receipt'],True),('runtime_manifest',ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json',True),('runtime_restoration',ROOT/'runtime_recovery/replacement36/RESTORATION.json',True),('compiler',first['compiler'],False),('checker',first['checker'],False)]}
 return {'schema':'p196-four-original-completion-batch-input-v1','lanes':lanes,'common':common,'text_blobs':texts,'collector':{'python':sys.version.split()[0],'whole_target_and_old_objects_read':True,'whole_runtime_binaries_read':True,'source_packets_wholly_read_bounded_projection_only':True,'source_authority_reproof':False,'native':0,'provider_original':0,'refs':0,'binary_publications':0}}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--directory',type=Path,required=True);a=p.parse_args();a.directory.mkdir(parents=True,exist_ok=True);x=collect();raw=(json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode();enc=base64.b64encode(gzip.compress(raw,mtime=0))+b'\n';assert gzip.decompress(base64.b64decode(enc))==raw
 (a.directory/'INPUTS.json.gzip.base64.txt').write_bytes(enc);record={'schema':'p196-four-original-batch-collection-v1','raw_inputs':pin(raw),'raw_git_publication':'COMPUTED_ONLY; recover exactly from compressed input','encoded_inputs':pin(enc),'lanes':{k:{'original_files':len(v['original_files']),'dependency_origins':len(v['dependency_origin_files']),'failed_files':len(v['failure_files']),'continuation_files':len(v.get('continuation_files',{}))} for k,v in x['lanes'].items()},'collector':x['collector']};(a.directory/'COLLECTION.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
