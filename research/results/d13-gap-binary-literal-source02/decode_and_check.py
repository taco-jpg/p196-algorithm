#!/usr/bin/env python3
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, io, json, re
intake_root = Path(__file__).resolve().parent
plan = json.loads((intake_root / 'PLAN.json').read_text())
assert str(intake_root) == plan['root']
assert re.fullmatch(r'[A-Za-z0-9_.]+', plan['module'])
def digest(data): return hashlib.sha256(data).hexdigest()
def safe(relative):
    p = PurePosixPath(relative)
    assert not p.is_absolute() and '..' not in p.parts and '\\' not in relative
    return intake_root.joinpath(*p.parts)
for relative in plan['zero_files']:
    p = safe(relative); assert not p.exists()
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as stream: stream.write(b'')
for relative, pin in plan['files'].items():
    p = safe(relative)
    assert p.is_file() and not p.is_symlink()
    data = p.read_bytes()
    assert len(data) == pin['bytes'] and digest(data) == pin['sha256'], relative
manifest = json.loads((intake_root / 'published/manifest.json').read_text())
side = plan['object']; name = plan['module']
assert manifest['published'] == {name: side}
assert manifest['original_gate_status'] == 'passed' and manifest['source_commit'] == plan['source_commit']
assert not manifest['compiler_or_replay_invoked'] and manifest['raw_receipts_preserved']
for relative, pin in manifest['files'].items():
    data = safe('published/' + relative).read_bytes()
    assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
master = json.loads((intake_root / 'original/strict-object-verification.json').read_text())
target = json.loads((intake_root / 'original/target-0.json').read_text())
assert master['status'] == 'passed' and master['completed_targets'] == [name]
assert target == master['targets'][name] and target['status'] == 'passed'
assert target['source_sha256'] == side['source_sha256']
assert target['object_sha256'] == side['object_sha256']
assert all(target[k]['exit_code'] == 0 and not target[k]['wall_timeout'] for k in ['build', 'replay', 'endpoint_audit'])
assert target['strict_object_and_replayed_object_identical'] and target['object_unchanged_after_replay']
encoded = safe('published/' + side['encoded_object_file']).read_bytes()
assert len(encoded) == side['base64_bytes'] and digest(encoded) == side['base64_sha256']
compact = b''.join(encoded.split())
compressed = base64.b64decode(compact, validate=True)
assert base64.b64encode(compressed) == compact
assert len(compressed) == side['gzip_bytes'] and digest(compressed) == side['gzip_sha256']
assert compressed[:2] == b'\x1f\x8b' and compressed[4:8] == b'\0' * 4
limit = 32 * 1024 * 1024
assert 0 < side['object_bytes'] <= limit
with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
    obj = stream.read(limit + 1)
    assert len(obj) <= limit and stream.read(1) == b''
assert len(obj) == side['object_bytes'] and digest(obj) == side['object_sha256']
assert len(obj) == side['roundtrip_bytes'] and digest(obj) == side['roundtrip_sha256']
source = safe('published/' + side['source_file']).read_bytes()
assert len(source) == side['source_bytes'] and digest(source) == side['source_sha256']
verified = intake_root / 'verified_new'
assert not verified.exists(), 'Never overwrite a byte-intake output'
relative = Path(*name.split('.'))
source_path = verified / 'sources' / relative.with_suffix('.lean')
object_path = verified / 'lib' / relative.with_suffix('.olean')
for p, data in [(source_path, source), (object_path, obj)]:
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as stream: stream.write(data)
    p.chmod(0o444)
    assert p.read_bytes() == data
record = {
 'schema': 'p196-published-literal02-byte-intake-v1',
 'status': 'LOCAL_PUBLISHED_BYTE_ROUNDTRIP_PASS',
 'run_id': plan['run_id'], 'source_commit': plan['source_commit'], 'receipt_commit': plan['receipt_commit'],
 'module': name, 'source_path': str(source_path), 'source_sha256': digest(source), 'source_bytes': len(source),
 'object_path': str(object_path), 'object_sha256': digest(obj), 'object_bytes': len(obj),
 'gzip_bytes': len(compressed), 'gzip_sha256': digest(compressed), 'gzip_mtime': 0,
 'base64_bytes': len(encoded), 'base64_sha256': digest(encoded), 'base64_roundtrip': True,
 'published_manifest_sha256': digest((intake_root / 'published/manifest.json').read_bytes()),
 'original_master_sha256': digest((intake_root / 'original/strict-object-verification.json').read_bytes()),
 'original_target_sha256': digest((intake_root / 'original/target-0.json').read_bytes()),
 'verified_stage_files': len(plan['files']), 'verified_published_files': len(manifest['files']),
 'raw_acceptance': plan['raw_acceptance'], 'compiler_invocations': 0, 'checker_invocations': 0,
 'graph_or_support_queries': 0, 'artifact_zip_downloaded': False
}
body = (json.dumps(record, indent=2) + '\n').encode()
receipt = intake_root / 'BYTE_INTAKE.json'
with receipt.open('xb') as stream: stream.write(body)
assert digest(receipt.read_bytes()) == digest(body)
print(json.dumps({'status':record['status'], 'receipt':str(receipt), 'receipt_sha256':digest(body),
                  'source_sha256':record['source_sha256'], 'object_sha256':record['object_sha256'],
                  'object_bytes':len(obj), 'files':record['verified_stage_files']}))
