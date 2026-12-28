from pathlib import Path
import hashlib, json, os

ROOT = Path('/workspace/scratch/494839441414')
BASE = ROOT / 'runtime_pending/actual_continuation/phase5_six_one_six_fifth_context_successor'
DEST = ROOT / 'root_pending/checkpoint235/native/objects'
RECEIPT = ROOT / 'runtime_pending/checkpoint266/ROOT_PHASE5_SIX_ONE_SIX_FIFTH_CONTEXT_SUCCESSOR_CURRENT.json'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

assert not RECEIPT.exists(), 'copy outcome already recorded; reconcile instead of repeating'
auth_raw = (BASE / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(auth_raw)
accepted_raw = (BASE / 'ACCEPTED_ORIGINALS.json').read_bytes(); accepted = json.loads(accepted_raw)
imports_raw = (BASE / 'IMPORTS.json').read_bytes(); imports = json.loads(imports_raw)
assert auth['status'] == 'ORIGINAL_OUTCOMES_AUTHENTICATED' and auth['fail_checks'] == 0
assert auth['accepted_count'] == len(accepted) and len(imports['installed']) == 82
expected = ['55b45ac00c5e6e39e1d5cd4da8c77f29dbaeab8b', 'e8f458176192b4fbb0de80141509a9277bbecd77']
assert [x['source']['git_blob'] for x in auth['source_outcomes']] == expected
for row in accepted:
    observed = next(x for x in auth['source_outcomes'] if x['module'] == row['module'])
    assert observed['status'] == 'PASS' and observed['result'] == row['process']
    assert row['authentication'] == pin(auth_raw) and row['object'] == observed['object']
rows = imports['installed'] + accepted
assert len(rows) == len({x['module'] for x in rows}) == 82 + len(accepted)
records, copied, copied_bytes = [], 0, 0
for original in rows:
    source = Path(original['path']); data = source.read_bytes()
    assert pin(data) == original['object'] and source.stat().st_mode & 0o222 == 0
    target = DEST / Path(*original['module'].split('.')).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    before_mode = target.stat().st_mode & 0o777 if target.exists() else None
    action = 'EXACT_EXISTING_ORIGINAL_REUSED_WITH_MODE_PRESERVED'
    if not target.exists():
        with target.open('xb') as f:
            f.write(data); f.flush(); os.fsync(f.fileno())
        os.chmod(target, 0o444)
        copied += 1; copied_bytes += len(data)
        action = 'EXACT_ACCEPTED_ORIGINAL_COPIED_READ_ONLY'
    assert pin(target.read_bytes()) == original['object']
    after_mode = target.stat().st_mode & 0o777
    assert after_mode == (before_mode if before_mode is not None else 0o444)
    records.append({'original': original, 'destination': str(target), 'action': action,
                    'before_mode': before_mode, 'after_mode': after_mode})
value = {'schema': 'p196-root-phase5-six-one-six-fifth-context-successor-copy-v1', 'status': 'ALL_SELECTED_ACCEPTED_ORIGINALS_EXACT',
         'source_inventory': pin(imports_raw), 'accepted_originals': pin(accepted_raw),
         'authentication': pin(auth_raw), 'records': records, 'count': len(records),
         'copied': copied, 'bytes_copied': copied_bytes,
         'current_accepted_sources': [x['source'] for x in accepted],
         'current_failed_or_blocked_sources': [x for x in auth['source_outcomes'] if x['status'] != 'PASS'],
         'compiler_invocations': 0, 'accepted_replays': 0, 'original_endpoint_requests': 0}
data = (json.dumps(value, indent=2) + '\n').encode()
with RECEIPT.open('xb') as f:
    f.write(data); f.flush(); os.fsync(f.fileno())
assert RECEIPT.read_bytes() == data
print(json.dumps({'receipt': pin(data), 'count': len(records), 'copied': copied,
                  'bytes_copied': copied_bytes, 'accepted_subjects': len(accepted)}))
