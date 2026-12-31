from pathlib import Path
import hashlib,json
L=Path('/workspace/library-files')
B=L/'p196-research-scratch-5c8c105226cc'
W=B/'root108-five-nine-five-fourteen-native-v1'
S=L/'p196-root108-five-nine-five-fourteen-source-5c8c105226cc'
T=B/'root107-one-ten-eleven-one-native-v1'
R=Path('/dev/shm/p196-5c8c-root107-110111-v1')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return dict(bytes=x['bytes'],sha256=x['sha256'],git_blob=x.get('git_blob',x.get('blob')))
pool={}
for root in [S,W,R/'sources']:
 if root.exists():
  for p in root.rglob('*'):
   if p.is_file() and not p.is_symlink():
    b=p.read_bytes();pool[pin(b)['git_blob']]=p
oldplan=T/'input/source_plan.selected.json';pool[pin(oldplan.read_bytes())['git_blob']]=oldplan
missing=[];done=[]
for maprel,key,destroot in [('input/source_packet/path_map.json','payloads','input/source_packet'),('peers/independent/path_map.json','files','peers/independent')]:
 d=json.loads((W/maprel).read_text())
 for row in d[key]:
  rel=row.get('relative_path') or row.get('name') or Path(row['path']).name
  assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
  dst=W/destroot/rel;x=norm(row);p=pool.get(x['git_blob'])
  if p:
   b=p.read_bytes();assert pin(b)==x
   dst.parent.mkdir(parents=True,exist_ok=True)
   if dst.exists():assert dst.read_bytes()==b
   else:dst.write_bytes(b)
   done.append(dict(path=str(dst),**x));pool[x['git_blob']]=dst
  else:missing.append(dict(path=str(dst),**x))
r=dict(copied=done,missing=missing,native_actions=0)
(W/'materialization_inventory.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(dict(copied=len(done),missing=missing),indent=2))
