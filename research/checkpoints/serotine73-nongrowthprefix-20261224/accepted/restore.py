#!/usr/bin/env python3
"""Restore original hosted evidence bytes; launch no proof process."""
import base64
import hashlib
import json
from pathlib import Path
root = Path(__file__).resolve().parent
mp = root / 'manifest.json'
assert hashlib.sha256(mp.read_bytes()).hexdigest() == 'e6b63167c1cf7fea16f9916676ced5d14a0f27ee614aafa4241f863dbf189ea0'
m = json.loads(mp.read_text())
chunks = []
for item in m['parts']:
    raw = (root / item['path']).read_bytes()
    assert len(raw) == item['bytes']
    assert hashlib.sha256(raw).hexdigest() == item['sha256']
    chunks.append(raw)
raw = base64.b64decode(b''.join(chunks), validate=True)
assert len(raw) == m['archive_bytes']
assert hashlib.sha256(raw).hexdigest() == m['archive_sha256']
out = root / m['archive']
if out.exists():
    assert out.read_bytes() == raw
else:
    out.write_bytes(raw)
print(json.dumps({'file': out.name, 'sha256': m['archive_sha256'], 'native_processes': 0}))
