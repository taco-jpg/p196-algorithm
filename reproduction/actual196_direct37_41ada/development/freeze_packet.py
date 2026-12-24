#!/usr/bin/env python3
"""Freeze the complete original-semantics37 packet; never execute a query."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PACKET = HERE / 'packet'
OPERATIONS = HERE / 'operations'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def install(path, raw):
    need(not path.is_symlink(), 'Symlink output')
    need(not path.exists() or path.read_bytes() == raw, 'Different frozen bytes: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def encode(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def main():
    assembly = read(HERE / 'source_overlay_readback.json')
    need(assembly['status'] == 'PASS_EXACT_DISTINCT37_SOURCE_OVERLAY'
         and assembly['source_files'] == 107, 'Exact source assembly absent')
    files = []
    for row in assembly['files']:
        p = PACKET / 'source' / row['path']
        need(p.is_file() and not p.is_symlink(), 'Missing regular source')
        raw = p.read_bytes()
        need(sha(raw) == row['sha256'] and len(raw) == row['bytes'], 'Assembled source changed')
        files.append({k: row[k] for k in ('path', 'bytes', 'sha256')})
    need({p.relative_to(PACKET / 'source').as_posix()
          for p in (PACKET / 'source').rglob('*') if p.is_file()}
         == {row['path'] for row in files}, 'Unexpected source payload')
    operation_checks = read(OPERATIONS / 'static_source_checks.json')
    need(operation_checks['status'] == 'PASS_SOURCE_ONLY_SYNTAX_AND_EXACT_INVERSES',
         'Operational source checks absent')
    operation_rows = {row['path']: row for row in operation_checks['files']}
    need(set(operation_rows) == {'prepare.py', 'launch.py', 'intake_preparation.py',
         'research-41ada-direct37-prepare.yml', 'research-41ada-direct37-construct.yml'},
         'Unexpected operational source inventory')
    for name, row in operation_rows.items():
        raw = (OPERATIONS / name).read_bytes()
        need(sha(raw) == row['sha256'] and len(raw) == row['bytes'], 'Operational source changed')
        target = PACKET / ('workflow_drafts/' + name if name.endswith('.yml') else name)
        install(target, raw)
    incoming_dir = ROOT / 'root_profile_quotient_constructor'
    anchor_dir = ROOT / 'anchored_successor_normalization/native_binding'
    copies = {
        'incoming_profile_pin.json': incoming_dir / 'incoming_profile_pin.json',
        'incoming_profile_proof_readback.json': incoming_dir / 'incoming_profile_proof_readback.json',
        'anchored_successor_pin.json': anchor_dir / 'anchored_successor_pin.json',
        'anchored_successor_proof_readback.json': anchor_dir / 'bound_evidence_readback.json',
        'source_derivative_review.json': ROOT / 'post_v13_environment_delta/first37_source_review/independent_review.json',
        'operations_derivation.json': OPERATIONS / 'source_derivation.json',
        'operations_static_checks.json': OPERATIONS / 'static_source_checks.json',
        'source_overlay_readback.json': HERE / 'source_overlay_readback.json',
    }
    for name, p in copies.items():
        install(PACKET / name, p.read_bytes())
    source_review = read(PACKET / 'source_derivative_review.json')
    need(source_review['status'] == 'PASS_FIRST37_ANCHORED_SOURCE_DERIVATION'
         and source_review['blocking_findings'] == [], 'Independent source review absent')
    previous = read(incoming_dir / 'packet/manifest.json')
    manifest = {k: v for k, v in previous.items() if k != 'files'}
    manifest.update(
        schema='p196-anchored-successor-direct37-v1', states=37, parent_states=38,
        parent_source_commit='ea01db9befe4a29563e740044cfa6a0e9fb59403',
        closure_clauses=16530676, global_safety_clauses=103120,
        anchored_successor_order=True,
        anchored_order_lean_status='FULL_PASS_4_SOURCE_16_ENDPOINTS',
        anchored_clauses=25477, anchored_new_variables=6477,
        prepare_source_sha256=sha((PACKET / 'prepare.py').read_bytes()),
        source_derivation_sha256=sha((PACKET / 'source_derivation.json').read_bytes()),
        proof_pin_sha256=sha((PACKET / 'incoming_profile_pin.json').read_bytes()),
        anchored_proof_pin_sha256=sha((PACKET / 'anchored_successor_pin.json').read_bytes()),
        predecessor_readback_sha256=sha((PACKET / 'predecessor_readback.json').read_bytes()),
        files=files,
    )
    need(manifest['prepare_source_sha256'] == '5ffd253275ed51723bfbf8c65690ca243d8991175791093f5df465780b32a55e',
         'Unexpected preparation wrapper')
    raw = encode(manifest)
    install(PACKET / 'manifest.json', raw)
    receipt = {
        'schema': 'p196-first37-complete-packet-freeze-v1',
        'status': 'FROZEN_FOR_COMPLETE_INDEPENDENT_REVIEW',
        'manifest_sha256': sha(raw), 'source_files': len(files),
        'source_bytes': sum(row['bytes'] for row in files),
        'prepare_source_sha256': manifest['prepare_source_sha256'],
        'launch_source_sha256': sha((PACKET / 'launch.py').read_bytes()),
        'intake_source_sha256': sha((PACKET / 'intake_preparation.py').read_bytes()),
        'workflow_sha256': {name: row['sha256'] for name, row in operation_rows.items()
                            if name.endswith('.yml')},
        'proof_pin_sha256': manifest['proof_pin_sha256'],
        'anchored_proof_pin_sha256': manifest['anchored_proof_pin_sha256'],
        'separate_proof_scopes': [[9, 62], [4, 16]],
        'source_imports': 0, 'preparation_executions': 0,
        'constructor_queries': 0, 'solver_calls': 0, 'compiler_calls': 0,
        'kernel_replays': 0, 'controls_repeated': False, 'p196_status': 'UNRESOLVED',
    }
    install(HERE / 'packet_freeze_readback.json', encode(receipt))
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()
