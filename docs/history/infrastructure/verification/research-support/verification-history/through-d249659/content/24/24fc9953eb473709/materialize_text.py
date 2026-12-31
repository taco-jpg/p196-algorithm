from pathlib import Path
import hashlib,json,sys
D=Path(__file__).resolve().parent
payload=json.loads(Path(sys.argv[1]).read_bytes())
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
rows=[]
for r in payload['files']:
 rel=Path(r['path'])
 assert not rel.is_absolute() and '..' not in rel.parts
 dst=D/rel
 assert not dst.is_symlink() and all(not p.is_symlink() for p in dst.parents)
 b=r['text'].encode('utf-8')
 assert pin(b)==r['pin'],r['path']
 if dst.exists():assert dst.read_bytes()==b,r['path']
 else:
  dst.parent.mkdir(parents=True,exist_ok=True)
  with dst.open('xb') as f:f.write(b)
 assert pin(dst.read_bytes())==r['pin']
 rows.append(dict(path=str(dst),**r['pin']))
out=D/'wire_receipts'/Path(sys.argv[1]).name
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps({'status':'EXACT_TEXT_MATERIALIZATION','files':rows,'native_actions':0},indent=2)+'\n')
print(json.dumps({'status':'EXACT_TEXT_MATERIALIZATION','files':len(rows),'receipt':str(out)}))

