#!/usr/bin/env python3
"""Restore only this exact source/import packet; no native execution."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import tarfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--input', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
p.add_argument('--expected-manifest', required=True)
a = p.parse_args()
raw = (a.input/'manifest.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == a.expected_manifest
m = json.loads(raw)
parts = []
for row in m['parts']:
    rel = PurePosixPath(row['path'])
    assert not rel.is_absolute() and '..' not in rel.parts
    data = (a.input/row['path']).read_bytes()
    assert len(data) == row['bytes'] and hashlib.sha256(data).hexdigest() == row['sha256']
    parts.append(base64.b64decode(data, validate=True))
data = b''.join(parts)
assert len(data) == m['archive_bytes'] and hashlib.sha256(data).hexdigest() == m['archive_sha256']
assert not a.output.exists()
a.output.mkdir(parents=True)
seen = set()
total = 0
with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as archive:
    for member in archive:
        rel = PurePosixPath(member.name)
        assert member.isfile() and not rel.is_absolute() and '..' not in rel.parts
        assert member.name not in seen
        seen.add(member.name)
        total += member.size
        assert total < 64*1024**2
        f = a.output/rel
        f.parent.mkdir(parents=True, exist_ok=True)
        body = archive.extractfile(member).read()
        assert len(body) == member.size
        with f.open('xb') as out:
            out.write(body)
assert hashlib.sha256((a.output/'control.json').read_bytes()).hexdigest() == m['control_sha256']
print(json.dumps({'status':'EXACT_PACKET_RESTORED','archive_sha256':m['archive_sha256'],
                  'control_sha256':m['control_sha256'],'members':len(seen),'native_invocations':0}))
