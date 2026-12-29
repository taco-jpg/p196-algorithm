from pathlib import Path
import os, hashlib, json, re
base=Path('/workspace/scratch'); roots=sorted(p for p in base.iterdir() if p.is_dir() and re.match(r'p196-(root370|387)-.*-v10[3-9]$',p.name))
groups={}; changes=[]
for root in roots:
 for p in root.rglob('*.olean'):
  st=p.stat()
  if st.st_size<100000: continue
  h=hashlib.sha256(p.read_bytes()).hexdigest(); groups.setdefault((st.st_size,st.st_mode&0o777,h),[]).append(p)
for (size,mode,h),ps in groups.items():
 ps.sort(key=lambda p:(-p.stat().st_nlink,str(p))); src=ps[0]
 for dst in ps[1:]:
  a=src.stat(); b=dst.stat()
  if a.st_ino==b.st_ino or b.st_nlink!=1: continue
  if a.st_size!=size or b.st_size!=size or (a.st_mode&0o777)!=mode or (b.st_mode&0o777)!=mode: raise RuntimeError('changed metadata')
  if src.read_bytes()!=dst.read_bytes(): raise RuntimeError('changed bytes')
  tmp=dst.with_name(dst.name+'.root370-dedup-link'); os.link(src,tmp); os.replace(tmp,dst)
  assert dst.stat().st_ino==src.stat().st_ino and hashlib.sha256(dst.read_bytes()).hexdigest()==h
  changes.append({'source':str(src),'destination':str(dst),'bytes':size,'sha256':h,'old_inode':b.st_ino,'new_inode':dst.stat().st_ino,'released_blocks_bytes':b.st_blocks*512})
report={'scope':'only completed owned v103-v109 native roots; single-link byte-identical cached objects','source_executions':0,'provider_replays':0,'unique_bytes_removed':0,'changes':changes,'released_bytes':sum(x['released_blocks_bytes'] for x in changes)}
p=base/'p196-root370-storage118'; p.mkdir(exist_ok=True); (p/'DEDUP_RECEIPT.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
