#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,zipfile
root=Path(__file__).resolve().parent
m=json.loads((root/'original-parts.json').read_text())
chunks=[]
for p in m['parts']:
    b=(root/p['name']).read_bytes()
    assert len(b)==p['bytes'] and hashlib.sha256(b).hexdigest()==p['sha256']
    chunks.append(b)
b=b''.join(chunks)
assert len(b)==m['archive_bytes'] and hashlib.sha256(b).hexdigest()==m['archive_sha256']
out=root/'original.zip'
out.write_bytes(b)
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None and len(z.namelist())==m['archive_members']
print(json.dumps({'status':'ORIGINAL_FAILED_ARTIFACT_REASSEMBLED','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'new_acceptance':False}))
