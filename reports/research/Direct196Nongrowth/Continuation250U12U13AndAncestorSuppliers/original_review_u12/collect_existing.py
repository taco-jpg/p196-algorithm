#!/usr/bin/env python3
"""Collect existing U12 originals and current immutable bindings; never execute native tools."""
from pathlib import Path
import os,stat,hashlib,json,sys
ROOT=Path('/workspace/scratch/ab208c869d0b')
BASE=ROOT/'research_cache/twelve_immediate_selected_native'
OUT=ROOT/'research_cache/twelve_immediate_selected_r4_original_review'
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected'
def rawpin(raw):
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def read(path,text=True):
 path=Path(path); a=path.stat()
 with path.open('rb') as f:
  before=os.fstat(f.fileno()); data=f.read(); after=os.fstat(f.fileno())
 now=path.stat()
 signature=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
 assert signature(a)==signature(before)==signature(after)==signature(now),str(path)
 assert stat.S_ISREG(before.st_mode) and len(data)==before.st_size
 rec=dict(path=str(path),**rawpin(data),full_bytes_read=True,stable_before_after=True,device=before.st_dev,inode=before.st_ino,mtime_ns=before.st_mtime_ns,mode=oct(stat.S_IMODE(before.st_mode)),symlink=path.is_symlink())
 if text:rec['content']=data.decode()
 return rec
def capture_attempt(n):
 directory=BASE/('attempt'+str(n)); files={}; absent=[]
 names=['ACTIVATION.json','RESULT.json','ImportedAudit.lean','ENDPOINTS.json','evidence/dependency-reuse.json','work/'+MODULE.replace('.','/')+'.lean']
 for stage in ('compile','replay','audit'):names.extend(['evidence/'+stage+'.json','evidence/'+stage+'.log'])
 for name in names:
  p=directory/name
  if p.is_file():files[name]=read(p)
  else:absent.append(name)
 binaries={}
 for suffix in ('.olean','.trace'):
  p=directory/'work'/(MODULE.replace('.','/')+suffix)
  if p.is_file():binaries[p.relative_to(directory).as_posix()]=read(p,False)
  else:absent.append(p.relative_to(directory).as_posix())
 return dict(directory=str(directory),files=files,binaries=binaries,absent=absent,relative_inventory=sorted(p.relative_to(directory).as_posix() for p in directory.rglob('*') if p.is_file()))
attempts={str(n):capture_attempt(n) for n in (1,2,4)}
act=json.loads(attempts['4']['files']['ACTIVATION.json']['content']);current=BASE/'attempt4'
shared={}
for key,path in [('driver',act['driver']['local_path']),('helper',act['stage_helper']),('control',act['runtime_control']),('runtime_receipt',act['runtime_receipt']),('runtime_manifest',str(Path(act['runtime_receipt']).parent/'runtime_manifest.json')),('source_packet',act['source_packet']['local_path']),('provider_source',act['source']['local_path']),('provider_audit',act['audit']['local_path']),('provider_metadata',act['endpoints']['local_path']),('attempt3_activation',ROOT/'recovery/TWELVE_IMMEDIATE_SELECTED_ACTIVATION_3.json')]:
 shared[key]=read(path)
executables={key:read(act[key],False) for key in ('compiler','checker')}
dependencies=[]
for d in act['dependencies']:
 dependencies.append(dict(descriptor=d,provider=read(d['original_local_path'],not d['path'].endswith('.olean')),copy=read(current/'work'/d['path'],not d['path'].endswith('.olean'))))
partial=BASE/'attempt3'
partial_inventory=[]
for p in sorted(partial.rglob('*')):
 if p.is_file():partial_inventory.append(read(p,not p.name.endswith('.olean')))
partial_absent={name:not(partial/name).exists() for name in ['ACTIVATION.json','RESULT.json','ImportedAudit.lean','ENDPOINTS.json','evidence/dependency-reuse.json','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','work/'+MODULE.replace('.','/')+'.lean','work/'+MODULE.replace('.','/')+'.olean']}
result=dict(schema='p196-u12-r4-original-independent-local-collection-v1',attempts=attempts,shared=shared,executables=executables,dependencies=dependencies,attempt3_partial=dict(directory=str(partial),inventory=partial_inventory,absent=partial_absent),collector=rawpin(Path(__file__).read_bytes()),actions=dict(native_executions=0,provider_original_acquisitions=0,ref_actions=0),binary_qualification='The collector read every byte of the new object, current compiler/checker, accepted Foundation provider/copy objects, and preserved partial attempt3 object. It records descriptors rather than duplicating binary payloads. Other runtime members are authenticated by the complete accepted manifest, not freshly rehashed here.')
OUT.mkdir(parents=True,exist_ok=True)
raw=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode()
with (OUT/'COLLECTED.json').open('xb') as f:f.write(raw)
print(json.dumps(dict(status='COLLECTED_EXISTING_ORIGINALS_NO_NATIVE',collection=rawpin(raw),original4_text_files=len(attempts['4']['files']),new_objects=attempts['4']['binaries'],executables={k:{x:v[x] for x in ('bytes','sha256','git_blob')} for k,v in executables.items()},native_executions=0)))
