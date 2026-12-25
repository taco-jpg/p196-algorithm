#!/usr/bin/env python3
"""Materialize original source inputs only; no compiler or checker is invoked."""
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath

here = Path(__file__).resolve().parent
payload_path = here / 'cloud_materialization_input.json'
payload_raw = payload_path.read_bytes()
payload = json.loads(payload_raw)
base = Path(payload['base_directory'])
gate = here.parent / 'gate'
sha = lambda data: hashlib.sha256(data).hexdigest()
def relative(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and '\\' not in name
    return Path(*p.parts)
started = datetime.now(timezone.utc).isoformat()
assert sha((base / 'pins.json').read_bytes()) == payload['base_pins_sha256']
assert not gate.exists(), 'preserve any earlier materialization'
gate.mkdir()
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/sharp_continuation_v2/gate/'
verified = []
for row in payload['rows']:
    if 'content' in row:
        raw = row['content'].encode('utf-8')
        origin = 'recovered_or_prepared_exact_text'
    else:
        assert row['reuse_ref'] == '2267910a194db82ebccecc92584b642caa8b14d4'
        assert row['reuse_path'].startswith(prefix)
        old = base / relative(row['reuse_path'][len(prefix):])
        assert old.is_file() and not old.is_symlink()
        raw = old.read_bytes()
        origin = 'unchanged_previous_packet_input'
    assert len(raw) == row['bytes'] and sha(raw) == row['sha256'], row['path']
    target = gate / relative(row['path'])
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    assert target.is_file() and not target.is_symlink() and sha(target.read_bytes()) == row['sha256']
    verified.append({'path': row['path'], 'sha256': row['sha256'], 'bytes': len(raw), 'origin': origin})
pins = payload['pins']
assert set(pins['prepared_files']) == {row['path'] for row in verified}
assert all(pins['prepared_files'][row['path']] == row['sha256'] for row in verified)
(gate / 'pins.json').write_text(json.dumps(pins, indent=2, sort_keys=True) + '\n')
receipt = {'status': 'ORIGINAL_SOURCE_SNAPSHOT_MATERIALIZED_NO_PROOF_PROCESS',
    'started_at_utc': started, 'finished_at_utc': datetime.now(timezone.utc).isoformat(),
    'input_sha256': sha(payload_raw), 'pins_sha256': sha((gate / 'pins.json').read_bytes()),
    'base_pins_sha256': payload['base_pins_sha256'], 'files': verified,
    'candidate_modules': 15, 'candidate_endpoints': 35, 'proof_native_processes': 0,
    'preflight_executed': False, 'reviewed_three_source_deltas_applied': False}
(here / 'materialization_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': receipt['status'], 'files': len(verified), 'pins_sha256': receipt['pins_sha256']}))
