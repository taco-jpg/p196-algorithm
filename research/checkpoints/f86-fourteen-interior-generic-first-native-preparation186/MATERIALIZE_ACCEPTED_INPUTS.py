from pathlib import Path
import errno,hashlib,json,os,shutil,time
root=Path(__file__).resolve().parent
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
selection=json.loads((root/'ACCEPTED_OBJECT_SELECTION.json').read_text())
report_path=root/'PHYSICAL_MATERIALIZATION.json'
assert not report_path.exists(), 'Preserve any completed materialization; no automatic repeat'
assert not (root/'LEAN_VERIFICATION.json').exists()
assert not (root/'ACTIVATION_CONSUMED.json').exists()
started_ns=time.time_ns();started_mono=time.monotonic_ns()
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as stream:
  for block in iter(lambda:stream.read(1048576),b''):s.update(block);g.update(block)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stat(p):
 st=Path(p).stat()
 return {'device':st.st_dev,'inode':st.st_ino,'bytes':st.st_size,'permissions':st.st_mode&0o777,'mtime_ns':st.st_mtime_ns}
def environment():
 return {'workspace_free_bytes':shutil.disk_usage(root).free,'ram_cache_free_bytes':shutil.disk_usage('/dev/shm').free,'memory_info':Path('/proc/meminfo').read_text(),'allowed_cpus':sorted(os.sched_getaffinity(0))}
report={'schema':1,'status':'DATA_MATERIALIZATION_IN_PROGRESS','start_unix_ns':started_ns,'before':environment(),'objects':[],'sources':[],'native_cache':[],'transfer_exceptions':[],'native_runs':0,'accepted_stage_repeats':0,'cache_copies':0,'standard_object_bytes_copied':0,'standard_object_hash_suite_rerun':False,'column_cost_increase':'0'}
def save():
 temp=report_path.with_suffix('.json.tmp')
 temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,report_path)
try:
 assert len(inputs['objects'])==len(selection['operations'])==41
 assert sum(x['binding']['bytes'] for x in inputs['objects'])==84101048
 assert not (root/'objects/EightSeventeenFourteenInterior.olean').exists()
 for row,op in zip(inputs['objects'],selection['operations']):
  src=Path(op['before']);dst=Path(row['path'])
  assert op['module']==row['module'] and op['after']==str(dst)
  assert dst.is_relative_to(root/'objects') and src!=dst
  assert src.is_file() and not src.is_symlink()
  before=stat(src);assert before['permissions']==row['permissions']
  assert pin(src)==row['binding']
  dst.parent.mkdir(parents=True,exist_ok=True)
  method='hardlink'
  if dst.exists():
   method='preexisting_owned_exact_file'
   assert not dst.is_symlink() and pin(dst)==row['binding']
  else:
   try:os.link(src,dst)
   except OSError as exc:
    observation={'module':row['module'],'errno':exc.errno,'error':str(exc)}
    report['transfer_exceptions'].append(observation)
    if exc.errno!=errno.EXDEV:raise
    assert shutil.disk_usage(dst.parent).free>=row['binding']['bytes']+16777216
    shutil.copyfile(src,dst);os.chmod(dst,row['permissions']);method='exact_copy_after_preserved_EXDEV'
  after=stat(dst)
  assert pin(dst)==row['binding'] and after['permissions']==row['permissions']
  assert stat(src)==before
  if method=='hardlink':assert after['device']==before['device'] and after['inode']==before['inode']
  report['objects'].append({'module':row['module'],'source_path':str(src),'owned_path':str(dst),'binding':row['binding'],'method':method,'source_stat':before,'owned_stat':after,'source_unchanged':True})
 for key,row in inputs['sources'].items():
  p=Path(row['path'])
  assert p.is_relative_to(root/'source') and p.is_file() and not p.is_symlink()
  assert pin(p)==row['binding'] and stat(p)['permissions']==row['permissions']
  report['sources'].append({'kind':key,'path':str(p),'binding':row['binding'],'permissions':row['permissions']})
 cache=Path(inputs['runtime_root'])
 native=[x for x in inputs['runtime_and_standard'] if x['kind']=='runtime']
 assert len(native)==5
 expected=sorted(x['path'] for x in native)
 assert sorted(str(p) for p in cache.rglob('*') if p.is_file())==expected
 assert not any(p.is_symlink() for p in cache.rglob('*'))
 for row in native:
  p=Path(row['path']);binding={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
  assert p.is_file() and not p.is_symlink() and p.resolve()==p
  assert pin(p)==binding and stat(p)['permissions']==row['permissions']
  report['native_cache'].append({'path':str(p),'binding':binding,'stat':stat(p),'current_after_root_restoration':True})
 for row in inputs['objects']:
  rel=row['module'].replace('.','/')+'.olean'
  resolved=[str(Path(p)/rel) for p in inputs['search_path']['LEAN_PATH'].split(':') if (Path(p)/rel).is_file()]
  assert resolved and resolved[0]==row['path']
 end=time.monotonic_ns()
 report.update({'status':'PASS_COMPLETE_GENERIC41_PHYSICAL_MATERIALIZATION','object_count':41,'object_bytes':84101048,'source_count':2,'native_cache_count':5,'input_binding':pin(root/'INPUT_BINDINGS.json'),'runtime_map_binding':pin(root/'reference/RuntimeBaseline/INPUT_BINDINGS.json'),'cache_survival_verified_after_offline':True,'current_standard_object_count':1471,'standard_map_qualification':'The exact accepted 1471-row map is retained; its historical hash suite was not repeated by this materializer. The native controller retains the full 1476-file pre/post checks.','end_unix_ns':time.time_ns(),'data_materialization_seconds':str((end-started_mono)/1000000000),'after':environment()})
 save();print(json.dumps({k:report[k] for k in ['status','object_count','object_bytes','source_count','native_cache_count','data_materialization_seconds','native_runs']}))
except BaseException as exc:
 report.update({'status':'DATA_MATERIALIZATION_FAILED','error':{'type':type(exc).__name__,'message':str(exc)},'end_unix_ns':time.time_ns(),'data_materialization_seconds':str((time.monotonic_ns()-started_mono)/1000000000)})
 save();raise
