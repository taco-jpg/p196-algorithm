from pathlib import Path
import hashlib,json,zipfile
p=Path(__file__).resolve().parent
m=json.loads((p/'original-manifest.json').read_text())
parts=[]
for row in m['parts']:
 b=(p/row['name']).read_bytes()
 assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
 parts.append(b)
b=b''.join(parts)
assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256']
q=p/'original-reassembled.zip';q.write_bytes(b)
with zipfile.ZipFile(q) as z:
 assert z.testzip() is None and len(z.namelist())==len(m['members'])
 for row in m['members']:
  b=z.read(row['path'])
  assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
print('Exact original archive reassembled and verified.')
