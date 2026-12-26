#!/usr/bin/env python3
"""Read the completed original and its actual copied dependencies; data only."""
import argparse,hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('DATA-only collector blocks '+event)
sys.addaudithook(guard)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args();blobs={}
def read(path,body=True):
 p=Path(path);raw=p.read_bytes();d={'local_path':str(p),**pin(raw),'whole_body_actually_read':True}
 if body:blobs[d['git_blob']]=raw.decode();d['text_blob']=d['git_blob']
 return d
p=ROOT/'research_cache/seven_advance_native/attempt2'
files={v.relative_to(p).as_posix():read(v,v.suffix!='.olean') for v in sorted(p.rglob('*')) if v.is_file()}
reuse=json.loads((p/'evidence/dependency-reuse.json').read_bytes())
origins={n:read(v['source'],not n.endswith('.olean')) for n,v in reuse['files'].items()}
act=json.loads((p/'ACTIVATION.json').read_bytes())
common={'helper':read(act['stage_helper']),'runtime_control':read(act['runtime_control']),'runtime_receipt':read(act['runtime_receipt']),
 'runtime_manifest':read(ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json'),
 'runtime_restoration':read(ROOT/'runtime_recovery/replacement36/RESTORATION.json'),
 'compiler':read(act['compiler'],False),'checker':read(act['checker'],False),'driver':read(act['driver']['local_path'])}
authorities={'source_review':read(ROOT/'research_cache/u3_seven_r1_independent_review/REVIEW.json'),
 'source_packet':read(ROOT/'research_cache/u3_seven_advance_r1/SOURCE_PACKET.json'),
 'root_six_admission':read(ROOT/'recovery/six_admission_218/ROOT_ADMISSION.json'),
 'root_six_publication':read(ROOT/'recovery/six_admission_218/PUBLISHED.json')}
old=ROOT/'research_cache/seven_advance_native/attempt1'
prior={n:read(old/n) for n in ['RESULT.json','ACTIVATION.json','evidence/compile.json','evidence/compile.log','ImportedAudit.lean','work/P196/Direct196Nongrowth/OneLowTwoBackSevenAdvance.lean']}
result={'schema':'p196-seven-r1-original-review-inputs-v1','original_directory':str(p),'original_files':files,'dependency_origin_files':origins,'prior_failure':prior,'common':common,'authorities':authorities,'text_blobs':blobs,
 'collector':{'python_version':sys.version.split()[0],'whole_target_and_old_origin_object_reads':True,'whole_runtime_binary_reads':True,'new_native':0,'old_native':0,'provider_original_acquisitions':0,'ref_actions':0,'binary_publications':0}}
dest=Path(args.output);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'inputs':pin(dest.read_bytes()),'original_files':len(files),'old_files':len(origins),'native_processes':0}))
