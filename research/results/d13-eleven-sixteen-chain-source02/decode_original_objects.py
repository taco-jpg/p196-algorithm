import base64, gzip, hashlib, io, json, re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()
def exact_file(path, pin):
    assert not path.is_symlink()
    data = path.read_bytes()
    assert len(data) == pin['bytes'] and digest(data) == pin['sha256'], str(path)
    return data

with (ROOT / 'BYTE_INTENT.json').open('x') as stream:
    json.dump({'status': 'RUNNING', 'invocations': 1, 'compiler': 0, 'checker': 0, 'network': 0}, stream)
inputs = json.loads((ROOT / 'DECODE_INPUT.json').read_text())
manifest_raw = exact_file(ROOT / 'publication-manifest.json', inputs['publication'])
manifest = json.loads(manifest_raw)
assert manifest['source_commit'] == inputs['source_commit']
assert manifest['original_master_sha256'] == inputs['master']['sha256']
assert manifest['original_gate_status'] == 'passed'
assert manifest['compiler_or_replay_invoked'] is False
assert set(inputs['targets']) == set(manifest['selected']) == set(manifest['published'])
assert len(inputs['targets']) == 2
outputs = {}
for module, row in inputs['targets'].items():
    assert re.fullmatch(r'P196\.[A-Za-z0-9_.]+', module)
    published = manifest['published'][module]
    assert all(row[key] == value for key, value in published.items())
    for filepin in row['portable_files']:
        assert filepin['path'].startswith('objects/' + module + '.')
        exact_file(ROOT / filepin['path'], filepin)
    source = (ROOT / row['source_file']).read_bytes()
    assert len(source) == row['source_bytes'] and digest(source) == row['source_sha256']
    encoded = (ROOT / row['encoded_object_file']).read_bytes()
    assert len(encoded) == row['base64_bytes'] and digest(encoded) == row['base64_sha256']
    packed = base64.b64decode(b''.join(encoded.splitlines()), validate=True)
    assert len(packed) == row['gzip_bytes'] and digest(packed) == row['gzip_sha256']
    assert packed[:2] == b'\x1f\x8b' and packed[4:8] == b'\x00\x00\x00\x00'
    limit = row['object_bytes']
    assert 0 < limit <= 33554432
    with gzip.GzipFile(fileobj=io.BytesIO(packed), mode='rb') as stream:
        obj = stream.read(limit + 1)
        assert len(obj) == limit and stream.read(1) == b''
    assert digest(obj) == row['object_sha256'] == row['roundtrip_sha256']
    assert len(obj) == row['roundtrip_bytes']
    object_path = ROOT / 'payload/lib' / (module.replace('.', '/') + '.olean')
    source_path = ROOT / 'payload/sources' / (module.replace('.', '/') + '.lean')
    object_path.parent.mkdir(parents=True, exist_ok=True)
    source_path.parent.mkdir(parents=True, exist_ok=True)
    with object_path.open('xb') as stream:
        stream.write(obj)
    with source_path.open('xb') as stream:
        stream.write(source)
    assert digest(object_path.read_bytes()) == row['object_sha256']
    assert digest(source_path.read_bytes()) == row['source_sha256']
    outputs[module] = {
        'source_path': str(source_path), 'source_bytes': len(source), 'source_sha256': digest(source),
        'object_path': str(object_path), 'object_bytes': len(obj), 'object_sha256': digest(obj),
        'encoded_bytes': len(encoded), 'encoded_sha256': digest(encoded),
        'gzip_bytes': len(packed), 'gzip_sha256': digest(packed),
        'target_receipt': row['target_receipt'], 'status': 'EXACT_BYTES_VERIFIED'
    }
record = {
    'schema': 'p196.d13.eleven_sixteen.source02.byte_intake.v1',
    'status': 'PASS', 'run_id': inputs['run_id'],
    'source_commit': inputs['source_commit'], 'receipt_commit': inputs['receipt_commit'],
    'master': inputs['master'], 'publication': inputs['publication'],
    'input_sha256': digest((ROOT / 'DECODE_INPUT.json').read_bytes()),
    'decoder_sha256': digest(Path(__file__).read_bytes()), 'outputs': outputs,
    'compiler_calls': 0, 'checker_calls': 0, 'query_calls': 0, 'network_calls': 0,
    'original_archive_downloaded': False, 'independent_decode_passes': 1
}
raw = json.dumps(record, indent=2, sort_keys=True) + '\n'
with (ROOT / 'BYTE_INTAKE.json').open('x') as stream:
    stream.write(raw)
(ROOT / 'BYTE_INTENT.json').write_text(json.dumps({'status':'RETURNED_PASS','invocations':1,'receipt_sha256':digest(raw.encode())}, sort_keys=True)+'\n')
print(raw, end='')
