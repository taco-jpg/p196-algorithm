"""Restore exact encoded Lean objects; does not compile or execute them."""
from pathlib import Path
import base64, hashlib, json, lzma
root = Path(__file__).resolve().parent
records = json.loads((root / 'object_transport.json').read_text())
for relative, record in records.items():
    encoded = (root / record['transport_path']).read_bytes()
    if hashlib.sha256(encoded).hexdigest() != record['transport']['sha256']:
        raise ValueError('Transport mismatch: ' + relative)
    data = lzma.decompress(base64.b64decode(encoded))
    if len(data) != record['original']['bytes'] or hashlib.sha256(data).hexdigest() != record['original']['sha256']:
        raise ValueError('Object mismatch: ' + relative)
    destination = root / relative
    if destination.exists() and destination.read_bytes() != data:
        raise ValueError('Refusing to overwrite different object: ' + relative)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)
    print(relative)
