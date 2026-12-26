#!/usr/bin/env python3
"""Read existing completed originals and original copy paths only; no processes/network."""
import argparse,hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('DATA-only collector blocks '+event)
sys.addaudithook(guard)
ap=argparse.ArgumentParser();ap.add_argument('--lane',choices=['odd78','seven4'],required=True);ap.add_argument('--output',required=True);a=ap.parse_args();texts={}
def read(path,body=True):
 p=Path(path);raw=p.read_bytes();d=dict(local_path=str(p),**pin(raw),whole_body_actually_read=True)
 if body:texts[d['git_blob']]=raw.decode();d['text_blob']=d['git_blob']
 return d
directory,review=('odd_seven_eight_native','odd_seven_eight_independent_review') if a.lane=='odd78' else ('seven_four_return_native','u7_p13_independent_review')
p=ROOT/'research_cache'/directory/'attempt1';act=json.loads((p/'ACTIVATION.json').read_text());reuse=json.loads((p/'evidence/dependency-reuse.json').read_text())
files={q.relative_to(p).as_posix():read(q,q.suffix!='.olean') for q in sorted(p.rglob('*')) if q.is_file()}
origins={name:read(d['source'],not name.endswith('.olean')) for name,d in reuse['files'].items()}
common={key:read(path,body) for key,path,body in [
 ('helper',act['stage_helper'],True),('driver',act['driver']['local_path'],True),('runtime_control',act['runtime_control'],True),('runtime_receipt',act['runtime_receipt'],True),
 ('runtime_manifest',ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json',True),('runtime_restoration',ROOT/'runtime_recovery/replacement36/RESTORATION.json',True),('compiler',act['compiler'],False),('checker',act['checker'],False)]}
authorities={'source_review':read(ROOT/'research_cache'/review/'REVIEW.json'),'source_packet':read(act['source_packet']['local_path']),'admission218':read(ROOT/'recovery/six_admission_218/ROOT_ADMISSION.json')}
if a.lane=='seven4':
 for k,pth in [('admission224','recovery/continuation224/ROOT_ADMISSION_224.json'),('p13_restoration','research_cache/p13_restored_original/RESTORATION.json'),('p13_reuse','research_cache/p13_restored_original/ORIGINAL_DEPENDENCY_REUSE.json'),('p13_acceptance','research_cache/odd_seven_and_seven_four_original_review/P13_ROOT_ACCEPTANCE.json')]:authorities[k]=read(ROOT/pth)
x=dict(schema='p196-odd78-seven4-original-inputs-v1',lane=a.lane,original_directory=str(p),original_files=files,dependency_origin_files=origins,common=common,authorities=authorities,text_blobs=texts,collector=dict(python_version=sys.version.split()[0],whole_target_and_old_objects_read=True,whole_runtime_binaries_read=True,native=0,provider_original=0,refs=0,binary_publications=0))
dst=Path(a.output);dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print(json.dumps(dict(lane=a.lane,inputs=pin(dst.read_bytes()),original_files=len(files),old_files=len(origins),native=0)))
