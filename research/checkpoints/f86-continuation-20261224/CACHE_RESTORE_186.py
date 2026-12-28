from pathlib import Path
from decimal import Decimal
import hashlib,json,os,shutil,time
base=Path('/workspace/scratch/root516-runtime186-recovery')
base.mkdir(parents=True,exist_ok=True)
mp=Path('/workspace/scratch/uniform-five-native-runtime-cache184/packet/CACHE_MANIFEST.json')
raw=mp.read_bytes()
assert len(raw)==16195 and hashlib.sha256(raw).hexdigest()=='09aed1c58b927dc6a01fe87b0710fd352261cd8cd174c5b41efcfc2f45dec3ca'
m=json.loads(raw)
target=Path(m['cache_root']);stage=Path('/dev/shm/p196-root516-runtime186-restoring')
assert not target.exists() and not stage.exists()
assert len(m['files'])==5
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
r={'schema':186,'status':'STARTED','native_processes':0,'native_probe':0,'source_edits':0,'standard_objects_changed':0,'project_objects_changed':0,'prior_cache_manifest_sha256':hashlib.sha256(raw).hexdigest(),'same_five_files':True,'files':[],'cost_separate_from_native_column':True,'started_unix_ns':time.time_ns(),'started_monotonic_ns':time.monotonic_ns()}
def save():
 p=base/'CACHE_RESTORATION.json';q=p.with_suffix('.json.tmp');q.write_text(json.dumps(r,indent=2)+'\n');q.replace(p)
save();stage.mkdir()
try:
 for x in m['files']:
  src=Path(x['source_path']);dst=stage/x['relative_path']
  assert src.is_file() and not src.is_symlink()
  assert pin(src)==x['binding'] and src.stat().st_mode&0o777==x['permissions']
  dst.parent.mkdir(parents=True,exist_ok=True);a=time.monotonic_ns()
  shutil.copyfile(src,dst);os.chmod(dst,x['permissions']);b=time.monotonic_ns()
  assert pin(dst)==x['binding'] and dst.stat().st_mode&0o777==x['permissions']
  r['files'].append({'relative_path':x['relative_path'],'binding':x['binding'],'permissions':x['permissions'],'source_exact':True,'destination_exact':True,'copy_ns':b-a});save()
 assert len([p for p in stage.rglob('*') if p.is_file()])==5
 assert not any(p.is_symlink() for p in stage.rglob('*'))
 stage.rename(target)
 r['finished_unix_ns']=time.time_ns();r['finished_monotonic_ns']=time.monotonic_ns()
 r['elapsed_seconds']=str(Decimal(r['finished_monotonic_ns']-r['started_monotonic_ns'])/Decimal(10**9))
 r['status']='PASS_EXACT_FIVE_FILE_CACHE_RESTORED';r['native_bytes']=sum(x['binding']['bytes'] for x in r['files']);save()
 print(json.dumps({'status':r['status'],'files':len(r['files']),'bytes':r['native_bytes'],'elapsed_seconds':r['elapsed_seconds'],'native_runs':0}))
except BaseException as e:
 r['status']='FAILED';r['error']=repr(e);save();raise
