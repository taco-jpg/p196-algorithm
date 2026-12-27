#!/usr/bin/env python3
"""Collect existing completed original bytes only. No proof/native/network process."""
import argparse,hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);a=p.parse_args();texts={}
def read(path,body=True):
 p=Path(path);raw=p.read_bytes();v={'local_path':str(p),**pin(raw),'whole_body_actually_read':True}
 if body:texts[v['git_blob']]=raw.decode();v['text_blob']=v['git_blob']
 return v
d=ROOT/'research_cache/paired_prefix_exit_native/attempt1';act=json.loads((d/'ACTIVATION.json').read_text());reuse=json.loads((d/'evidence/dependency-reuse.json').read_text())
files={p.relative_to(d).as_posix():read(p,p.suffix!='.olean') for p in sorted(d.rglob('*')) if p.is_file()}
origins={n:read(v['source'],not n.endswith('.olean')) for n,v in reuse['files'].items()}
common={k:read(path,body) for k,path,body in [('helper',act['stage_helper'],True),('driver',act['driver']['local_path'],True),('runtime_control',act['runtime_control'],True),('runtime_receipt',act['runtime_receipt'],True),('runtime_manifest',ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json',True),('runtime_restoration',ROOT/'runtime_recovery/replacement36/RESTORATION.json',True),('compiler',act['compiler'],False),('checker',act['checker'],False)]}
authorities={'source_packet':read(act['source_packet']['local_path']),'source_review':read(ROOT/'research_cache/paired_prefix_exit_review/REVIEW.json'),'source_review_reproduction':read(ROOT/'research_cache/paired_prefix_exit_review/REPRODUCTION_RESULT.json')}
x={'schema':'p196-paired-prefix-exit-original-input-v1','lane':'paired_prefix_exit','original_directory':str(d),'original_files':files,'dependency_origin_files':origins,'common':common,'authorities':authorities,'text_blobs':texts,'collector':{'python':sys.version.split()[0],'whole_target_and_old_objects_read':True,'whole_runtime_binaries_read':True,'native':0,'provider_original':0,'refs':0,'binary_publications':0}}
b=(json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode();a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_bytes(b);print(json.dumps({'inputs':pin(b),'original_files':len(files),'old_files':len(origins),'native':0}))
