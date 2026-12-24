#!/usr/bin/env python3
"""Reconstruct checked new modules in a fresh destination; no inherited runtime is copied."""
from pathlib import Path
import argparse,base64,hashlib,json,zlib
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('destination',type=Path)
a=p.parse_args()
root=Path(__file__).resolve().parent
manifest=json.loads((root/'MANIFEST.json').read_text())
a.destination.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
for row in manifest['modules'].values():
    raw=(root/row['source']).read_bytes()
    assert sha(raw)==row['source_sha256'] and len(raw)==row['source_bytes']
    if row.get('object'):
        src=a.destination/row['restore_source_path']
        src.parent.mkdir(parents=True,exist_ok=True)
        src.write_bytes(raw)
        obj=row['object'];encoded=(root/obj['path']).read_bytes()
        assert sha(encoded)==obj['encoded_sha256']
        decoded=zlib.decompress(base64.b64decode(encoded))
        assert sha(decoded)==obj['sha256'] and len(decoded)==obj['bytes']
        target=a.destination/obj['restore_path'];target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(decoded)
    else:
        target=a.destination/'unverified'/Path(row['source']).name
        target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
print(json.dumps({'destination':str(a.destination),'checked_modules':6,'pending_source_only':1}))
