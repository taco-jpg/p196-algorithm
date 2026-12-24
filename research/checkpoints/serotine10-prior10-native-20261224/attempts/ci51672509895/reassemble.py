#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,zipfile
p=Path(__file__).resolve().parent
m=json.loads((p/'FAILURE.json').read_text());chunks=[]
for row in m['parts']:
 b=(p/row['file']).read_bytes();assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256'];chunks.append(b)
b=b''.join(chunks);assert len(b)==m['original_zip_bytes'] and hashlib.sha256(b).hexdigest()==m['original_zip_sha256'];f=p/'original-artifact.zip';f.write_bytes(b);assert zipfile.ZipFile(f).testzip() is None;print(f)
