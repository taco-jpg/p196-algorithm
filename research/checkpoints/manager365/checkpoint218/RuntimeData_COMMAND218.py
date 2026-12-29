python - <<'PY'
from pathlib import Path
import hashlib,json,os,shutil,time,datetime
D=Path('/dev/shm/p196-manager769-runtime-data218');P=D/'RELOCATION_PLAN.json';raw=P.read_bytes();V=json.loads(raw)
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='a84cdb30b270406b2e3c6e884ec52f013121cbdb'
assert not (D/'RELOCATION_RESULT.json').exists()
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36');S=R/'lean4/lib/lean'
def ident(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  while z:=f.read(1048576):h.update(z);g.update(z)
 return {'bytes':n,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}
records=json.loads((R.parent/'mle6-native/RUNTIME_RECEIPT.json').read_text())['records'];pins_before=[ident(Path(x['path'])) for x in records]
assert all(all(a[k]==b[k] for k in ['bytes','sha256','git_blob']) for a,b in zip(pins_before,records))
assert shutil.disk_usage(D).free-V['total_bytes']>=134217728
before={'workspace':shutil.disk_usage(R).free,'shm':shutil.disk_usage(D).free};done=[];started=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();error=None
try:
 for r in V['records']:
  p=Path(r['original']);q=Path(r['relocated']);assert p.is_relative_to(S) and p.suffix=='.olean' and q.is_relative_to(D)
  assert not p.is_symlink() and p.stat().st_nlink==1 and not q.exists();assert ident(p)==r['identity']
  q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
  with q.open('rb') as f:os.fsync(f.fileno())
  assert ident(q)==r['identity'] and ident(p)==r['identity']
  link=p.with_name(p.name+'.p196218-relocate-link');assert not link.exists() and not link.is_symlink();link.symlink_to(q);os.replace(link,p)
  fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY)
  try:os.fsync(fd)
  finally:os.close(fd)
  assert p.is_symlink() and p.resolve()==q.resolve() and ident(p)==r['identity'];done.append(r)
except Exception as e:error=repr(e)
after={'workspace':shutil.disk_usage(R).free,'shm':shutil.disk_usage(D).free};pins_after=[ident(Path(x['path'])) for x in records];assert pins_after==pins_before
v={'schema':'p196-owned-runtime-data-relocation-actual218','started_utc':started,'elapsed_metadata_seconds':time.monotonic()-t,'plan_git_blob':'a84cdb30b270406b2e3c6e884ec52f013121cbdb','status':'COMPLETE' if error is None and len(done)==len(V['records']) else 'PARTIAL_PRESERVED','completed_records':done,'completed_files':len(done),'payload_bytes_preserved':sum(x['identity']['bytes'] for x in done),'free_before':before,'free_after':after,'native_pins_before':pins_before,'native_pins_after':pins_after,'native_pins_unchanged':True,'original_paths_preserved':True,'source_proof_or_project_provider_edits':0,'native_calls':0,'error':error}
s=json.dumps(v,indent=2)+'\n';(D/'RELOCATION_RESULT.json').write_text(s);print(json.dumps({'result':ident(D/'RELOCATION_RESULT.json'),'status':v['status'],'files':len(done),'bytes':v['payload_bytes_preserved'],'free_before':before,'free_after':after,'pins_unchanged':v['native_pins_unchanged'],'error':error}))
PY