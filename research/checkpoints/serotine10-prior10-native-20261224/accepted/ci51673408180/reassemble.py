#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,zipfile
p=Path(__file__).resolve().parent;m=json.loads((p/'MANIFEST.json').read_text());a=[]
for r in m['parts']:
 b=(p/r['file']).read_bytes();assert len(b)==r['bytes'] and hashlib.sha256(b).hexdigest()==r['sha256'];a.append(b)
b=b''.join(a);assert len(b)==m['original_zip_bytes'] and hashlib.sha256(b).hexdigest()==m['original_zip_sha256'];f=p/'original.zip';f.write_bytes(b);z=zipfile.ZipFile(f);assert len(z.namelist())==m['original_zip_members'] and z.testzip() is None;print(f)
