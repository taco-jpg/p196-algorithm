#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,zipfile
root=Path(__file__).resolve().parent
m=json.loads((root/'original-parts.json').read_text())
pieces=[]
for p in m['parts']:
 b=(root/p['name']).read_bytes()
 assert len(b)==p['bytes'] and hashlib.sha256(b).hexdigest()==p['sha256']
 assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==p['git_blob']
 pieces.append(b)
b=b''.join(pieces)
assert len(b)==m['archive_bytes'] and hashlib.sha256(b).hexdigest()==m['archive_sha256']
out=root/'original-ci-artifact.zip'
out.write_bytes(b)
with zipfile.ZipFile(out) as z:
 assert len(z.namelist())==len(set(z.namelist()))==m['archive_members']
 assert z.testzip() is None
print(out.name, len(b), hashlib.sha256(b).hexdigest())
