#!/usr/bin/env python3
"""Reassemble the exact archived CI ZIP; no proof, validation or query is run."""
from pathlib import Path
import hashlib, json, sys
root=Path(__file__).resolve().parent
record=json.loads((root/'archive_manifest.json').read_text())
chunks=[]
for row in record['parts']:
    part=(root/row['path']).read_bytes()
    if len(part)!=row['bytes'] or hashlib.sha256(part).hexdigest()!=row['sha256']:
        raise SystemExit('Artifact part identity mismatch')
    chunks.append(part)
payload=b''.join(chunks)
expected=record['original']
if len(payload)!=expected['bytes'] or hashlib.sha256(payload).hexdigest()!=expected['sha256']:
    raise SystemExit('Reassembled artifact identity mismatch')
target=Path(sys.argv[1]) if len(sys.argv)>1 else root/expected['filename']
with target.open('xb') as output:
    output.write(payload)
print(str(target))
