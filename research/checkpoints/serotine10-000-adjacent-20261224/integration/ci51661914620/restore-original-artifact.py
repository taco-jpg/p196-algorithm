#!/usr/bin/env python3
"""Restore the byte-identical original CI artifact from its ordered Git parts."""
from pathlib import Path
import hashlib, io, json, zipfile

root = Path(__file__).resolve().parent
manifest = json.loads((root / 'archive-parts.json').read_text())
chunks = []
for row in manifest['parts']:
    data = (root / row['path']).read_bytes()
    assert len(data) == row['bytes'], row['path']
    assert hashlib.sha256(data).hexdigest() == row['sha256'], row['path']
    chunks.append(data)
data = b''.join(chunks)
assert len(data) == manifest['reassembled_bytes']
assert hashlib.sha256(data).hexdigest() == manifest['reassembled_sha256']
with zipfile.ZipFile(io.BytesIO(data)) as archive:
    assert archive.testzip() is None
target = root / manifest['reassembled_filename']
if target.exists():
    assert target.read_bytes() == data, 'Existing artifact differs; no overwrite performed'
else:
    target.write_bytes(data)
receipt = {'status': 'EXACT_ORIGINAL_ARTIFACT_REASSEMBLED_AND_CRC_VERIFIED',
           'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
           'parts': len(chunks), 'native_proof_commands': 0}
(root / 'archive-reassembly.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
