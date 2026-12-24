from pathlib import Path
import hashlib, io, json, zipfile
root = Path(__file__).resolve().parent
m = json.loads((root / 'original_archive_manifest.json').read_text())
parts = []
for row in m['chunks']:
    data = (root / row['path']).read_bytes()
    assert len(data) == row['bytes']
    assert hashlib.sha256(data).hexdigest() == row['sha256']
    parts.append(data)
data = b''.join(parts)
assert len(data) == m['bytes']
assert hashlib.sha256(data).hexdigest() == m['sha256']
with zipfile.ZipFile(io.BytesIO(data)) as archive:
    assert archive.testzip() is None
(root / 'original.zip').write_bytes(data)
print('Original artifact reconstructed with exact byte and SHA256 identity.')
