from pathlib import Path
import hashlib,json,os,shutil
root=Path('/workspace/scratch/0650993c5835')
target=Path('/dev/shm/p196-root781-recovery-cache')
target.mkdir(mode=0o700,exist_ok=True)
os.chmod(target,0o700)
items=[
('.p196-runtime/p196_legacy158_local_compact.zip','fada1f916a968fc8e7c4e2c7bceb91edd074acc6029ce915d832c33fc9b5878b'),
('.p196-runtime/p196_main14_local_compact.zip','1975e58fc3e1e27d04c79ac5a3ef23029004b72813ab0973de28f383915ac2e6'),
('.incoming-review-library195-idy67_o9/P196_Root516_Continuation195_Recovery.zip','3615e7713525f8e9b2e99f6a73c8f41952b07cd510289198a2e185bbbac53a08')]
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
out={'schema':'p196.lossless-owned-archive-relocation.v1','protected_provider_changes':0,'native_calls':0,'public_archive_uploads':0,'files':[]}
out['workspace_free_before']=os.statvfs(root).f_bavail*os.statvfs(root).f_frsize
for rel,want in items:
 p=root/rel; q=target/p.name
 assert p.is_file() and not p.is_symlink() and p.stat().st_nlink==1
 size=p.stat().st_size
 assert digest(p)==want
 with p.open('rb') as f,q.open('xb') as g:
  shutil.copyfileobj(f,g,1024*1024);g.flush();os.fsync(g.fileno())
 assert q.stat().st_size==size and digest(q)==want
 os.chmod(q,0o400)
 link=p.with_name(p.name+'.relocation-link')
 link.symlink_to(q)
 os.replace(link,p)
 assert p.is_symlink() and p.resolve()==q and digest(p)==want
 out['files'].append({'original_path':str(p),'new_owned_path':str(q),'bytes':size,'sha256':want,'byte_identical':True,'original_path_preserved_by_symlink':True})
out['workspace_free_after']=os.statvfs(root).f_bavail*os.statvfs(root).f_frsize
result=root/'.root-epsilon-native/ArchiveRelocation519.json'
result.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
