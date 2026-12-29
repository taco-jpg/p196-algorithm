from pathlib import Path
import os, json, hashlib, time
src=Path('/workspace/scratch/p196-shared-runtime419-599/lean-4.19.0-linux')
dst=Path('/dev/shm/p196-root781-runtime520/lean-4.19.0-linux')
manifest=Path('/workspace/scratch/0650993c5835/.root-epsilon-native/RuntimeRAM520.json')
if dst.exists(): raise RuntimeError('Fresh runtime destination required')
files=sorted(p for p in src.rglob('*') if p.is_file())
total=sum(p.stat().st_size for p in files)
v=os.statvfs('/dev/shm')
if v.f_bavail*v.f_frsize < total+200000000: raise RuntimeError('Insufficient RAM filesystem space')
dst.mkdir(parents=True)
rows=[];start=time.time()
for p in files:
 b=p.read_bytes();rel=p.relative_to(src);q=dst/rel;q.parent.mkdir(parents=True,exist_ok=True)
 h=hashlib.sha256(b).hexdigest();g=hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
 with q.open('xb') as f: f.write(b);f.flush();os.fsync(f.fileno())
 if hashlib.sha256(q.read_bytes()).hexdigest()!=h or hashlib.sha256(p.read_bytes()).hexdigest()!=h: raise RuntimeError('Runtime identity mismatch '+str(rel))
 q.chmod(0o555 if rel.parts[0]=='bin' else 0o444)
 rows.append({'relative_path':str(rel),'source_path':str(p),'ram_path':str(q),'bytes':len(b),'sha256':h,'git_blob':g})
o={'schema':'p196.byte-identical-runtime-ram-mirror.v1','source_root':str(src),'ram_root':str(dst),'bytes':total,'files':rows,'started_unix':start,'finished_unix':time.time(),'accepted_p196_provider_copies':0,'original_runtime_mutations':0,'source_and_destination_sha256_verified':True}
manifest.write_text(json.dumps(o,indent=2,sort_keys=True)+'\n')
print(json.dumps({'manifest':str(manifest),'files':len(rows),'bytes':total,'elapsed':time.time()-start}))
