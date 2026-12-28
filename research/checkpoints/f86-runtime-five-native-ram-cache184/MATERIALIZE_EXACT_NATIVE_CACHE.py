from pathlib import Path
from decimal import Decimal
import os,stat,json,hashlib,time,traceback
root=Path('/workspace/scratch/uniform-five-native-runtime-cache184');root.mkdir(exist_ok=True)
original=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
cache=Path('/dev/shm/p196-root468-runtime184');stage=Path(str(cache)+'.building-uniform')
baseline=Path('/workspace/scratch/uniform-three-twelve-carry-balance24-first-native182/INPUT_BINDINGS.json')
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def seconds(a,b):return str(Decimal(b['monotonic_ns']-a['monotonic_ns'])/Decimal(10**9))
def fp(p):
 n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def observe():
 mem={k:int(v.split()[0])*1024 for k,v in (x.split(':',1) for x in Path('/proc/meminfo').read_text().splitlines()) if k in ['MemTotal','MemFree','MemAvailable','Cached','Shmem','SwapTotal','SwapFree']}
 spaces={}
 for p in ['/workspace','/dev/shm','/tmp']:
  s=os.statvfs(p);spaces[p]={'available_bytes':s.f_bavail*s.f_frsize,'free_bytes':s.f_bfree*s.f_frsize,'total_bytes':s.f_blocks*s.f_frsize}
 return {'time':stamp(),'memory_bytes':mem,'space':spaces,'mounts':[x for x in Path('/proc/mounts').read_text().splitlines() if x.split()[1] in spaces],'allowed_cpu':sorted(os.sched_getaffinity(0))}
def identity(p):
 s=p.stat();return {'dev':s.st_dev,'inode':s.st_ino,'bytes':s.st_size,'permissions':stat.S_IMODE(s.st_mode),'uid':s.st_uid,'gid':s.st_gid,'mtime_ns':s.st_mtime_ns,'regular':stat.S_ISREG(s.st_mode),'symlink':p.is_symlink()}
def save():
 p=root/'CACHE_MANIFEST.json.tmp';p.write_text(json.dumps(report,indent=2)+'\n');os.replace(p,root/'CACHE_MANIFEST.json')
started=stamp();before=observe();j=json.loads(baseline.read_bytes())
native=[x for x in j['runtime_and_standard'] if x['kind']=='runtime'];std=[x for x in j['runtime_and_standard'] if x['kind']!='runtime']
assert len(native)==5 and len(std)==1471 and sum(x['bytes'] for x in native)==308780128
assert all(x['path'].endswith('.olean') for x in std)
assert not cache.exists() and not cache.is_symlink() and not stage.exists() and not stage.is_symlink()
report={'schema':1,'status':'MATERIALIZING','original_runtime_root':str(original),'cache_root':str(cache),'staging_root':str(stage),'baseline_input_path':str(baseline),'baseline_input_binding':fp(baseline),'native_file_count':5,'native_file_bytes':308780128,'standard_object_count':1471,'standard_paths_changed':0,'source_or_project_object_changes':0,'native_processes_started':0,'native_probes':0,'before':before,'started':started,'files':[],'owner':'/root/uniform_gluing under Root468 cache184 instruction','target_and_staging_absent_before':True,'unowned_shared_memory_data_changed':False,'copy_cost_separate_from_column_native_ledger':True,'qualification':'Byte-exact hosting relocation only. No mathematical acceptance, performance improvement, or timeout cause is inferred.'}
save()
try:
 stage.mkdir(mode=0o755)
 for row in native:
  src=Path(row['path']);rel=src.relative_to(original);dst=stage/rel
  assert '..' not in rel.parts and not src.is_symlink() and stat.S_ISREG(src.lstat().st_mode)
  old=identity(src);assert old['permissions']==row['permissions'] and old['bytes']==row['bytes']
  dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists()
  start=stamp();n=0;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(row['bytes']).encode()+b'\0')
  with src.open('rb') as r,dst.open('xb') as w:
   for b in iter(lambda:r.read(1048576),b''):w.write(b);n+=len(b);s.update(b);g.update(b)
   w.flush();os.fsync(w.fileno())
  os.chmod(dst,row['permissions']);copied=stamp()
  got={'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'};expected={k:row[k] for k in got}
  assert got==expected and fp(dst)==expected
  verified=stamp();after=identity(src);assert old==after
  assert identity(dst)['permissions']==row['permissions'] and not dst.is_symlink()
  report['files'].append({'relative_path':rel.as_posix(),'original_record':row,'source_path':str(src),'cache_path':str(cache/rel),'binding':expected,'permissions':row['permissions'],'source_binding_at_copy':got,'destination_binding_after_copy':expected,'source_stat_before':old,'source_stat_after':after,'source_stat_unchanged':True,'copy_start':start,'copy_end':copied,'verification_end':verified,'copy_seconds':seconds(start,copied),'verification_seconds':seconds(copied,verified)})
  save()
 leaves=[p for p in stage.rglob('*') if p.is_file()]
 assert len(leaves)==5 and not any(p.is_symlink() for p in stage.rglob('*'))
 assert sorted(p.relative_to(stage).as_posix() for p in leaves)==sorted(x['relative_path'] for x in report['files'])
 assert not cache.exists();os.rename(stage,cache)
 report.update(status='PASS_FIVE_NATIVE_FILES_EXACT_CACHE',after=observe(),finished=stamp(),cache_contains_only_declared_five_regular_files=True,symlinks=0)
 report['materialization_seconds']=seconds(started,report['finished'])
 report['copy_seconds_sum']=str(sum((Decimal(x['copy_seconds']) for x in report['files']),Decimal(0)))
 report['verification_seconds_sum']=str(sum((Decimal(x['verification_seconds']) for x in report['files']),Decimal(0)))
 save()
 print(json.dumps({'status':report['status'],'cache':str(cache),'bytes':308780128,'elapsed':report['materialization_seconds'],'copy':report['copy_seconds_sum'],'verify':report['verification_seconds_sum'],'manifest':fp(root/'CACHE_MANIFEST.json'),'before_memory':before['memory_bytes']['MemAvailable'],'after_memory':report['after']['memory_bytes']['MemAvailable'],'native_processes_started':0}),flush=True)
except BaseException as e:
 report.update(status='FAILED_PRESERVED',error={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()},after=observe(),finished=stamp());save();raise
