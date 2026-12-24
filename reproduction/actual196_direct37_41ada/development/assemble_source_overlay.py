#!/usr/bin/env python3
"""Assemble the distinct37 source overlay from exact accepted source payloads.

This copies source/evidence bytes only. It neither imports the constructor nor
executes proof, solver, controls, or any completed native query.
"""
from pathlib import Path
import ast
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PACKET = HERE / 'packet'
OLD = ROOT / 'root_profile_quotient_constructor' / 'packet'
ANCHOR = ROOT / 'anchored_successor_normalization' / 'native_binding'
OLD_UNIQUE = {'dfa196_search/' + n for n in (
    'direct38_binding.json', 'direct38_records.py',
    'prefix_exclusion_direct38.py', 'run_actual196_direct38.py')}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def install(path, raw):
    need(not path.is_symlink(), 'Symlink destination: ' + str(path))
    need(not path.exists() or path.read_bytes() == raw,
         'Different preexisting payload: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def payload(base, entry):
    rel = Path(entry['path'])
    need(not rel.is_absolute() and '..' not in rel.parts,
         'Unsafe payload path')
    p = base / rel
    need(p.is_file() and not p.is_symlink(), 'Missing regular payload: ' + str(p))
    raw = p.read_bytes()
    need(len(raw) == entry['bytes'] and sha(raw) == entry['sha256'],
         'Payload identity mismatch: ' + str(p))
    if p.suffix == '.py':
        ast.parse(raw, filename=str(rel))
    return raw


def main():
    old_raw = (OLD / 'manifest.json').read_bytes()
    need(sha(old_raw) == '099ce08ed6525865d015ab9ee9e1198c46dbc010663beb114d32dbce9c8e19ba',
         'Original38 manifest changed')
    old_manifest = json.loads(old_raw)
    derivation_raw = (PACKET / 'source_derivation.json').read_bytes()
    need(sha(derivation_raw) == '08e0c587de5a4578bb578eec0494fed876e20ba0cab3e9cbdc66bb2a4947bf7c',
         'Reviewed37 exact derivation changed')
    derivation = json.loads(derivation_raw)
    native_readback_raw = (ANCHOR / 'bound_evidence_readback.json').read_bytes()
    need(sha(native_readback_raw) == 'b4d026894137d12f043fe739f7e2b0e9d02e6fb8ccde3a8ac49ad56091d3c1cc',
         'Accepted anchored evidence readback changed')
    native_readback = json.loads(native_readback_raw)
    groups = [
        ('unchanged38', OLD / 'source',
         [e for e in old_manifest['files'] if e['path'] not in OLD_UNIQUE]),
        ('distinct37', PACKET / 'source', derivation['files']),
        ('accepted_anchor4_16', ANCHOR / 'source',
         native_readback['copied_evidence_files']),
    ]
    union = {}
    origins = {}
    duplicate_paths = []
    for label, base, entries in groups:
        need(len({e['path'] for e in entries}) == len(entries),
             'Duplicate input path in ' + label)
        for entry in entries:
            raw = payload(base, entry)
            rel = entry['path']
            if rel in union:
                need(union[rel] == raw, 'Different overlapping payload: ' + rel)
                duplicate_paths.append(rel)
            union[rel] = raw
            origins.setdefault(rel, []).append(label)
    need(len(groups[0][2]) == 42 and len(groups[1][2]) == 6
         and len(groups[2][2]) == 60, 'Input source counts differ')
    need(duplicate_paths == ['dfa196_search/anchored_successor_gate.py'],
         'Unexpected source overlap')
    need(len(union) == 107 and not (OLD_UNIQUE & union.keys()),
         'Assembled source inventory differs')
    for rel, raw in union.items():
        install(PACKET / 'source' / rel, raw)
    actual = {p.relative_to(PACKET / 'source').as_posix()
              for p in (PACKET / 'source').rglob('*') if p.is_file()}
    need(actual == set(union), 'Undeclared assembled source payload')
    files = [{'path': rel, 'bytes': len(union[rel]), 'sha256': sha(union[rel]),
              'origins': origins[rel]} for rel in sorted(union)]
    predecessor = (ROOT / 'root_profile_quotient_constructor' /
                   'construction_intake/run_51677262012/original_terminal_readback.json').read_bytes()
    need(sha(predecessor) == '96451bb564cddc9ab17260e3f2262d4609f3ec73eb89b2219c8016d6545b4ba6',
         'Completed38 original intake identity changed')
    install(PACKET / 'predecessor_readback.json', predecessor)
    receipt = {
        'schema': 'p196-first37-source-overlay-assembly-v1',
        'status': 'PASS_EXACT_DISTINCT37_SOURCE_OVERLAY',
        'original38_manifest_sha256': sha(old_raw),
        'source_derivation_sha256': sha(derivation_raw),
        'anchored_evidence_readback_sha256': sha(native_readback_raw),
        'predecessor_readback_sha256': sha(predecessor),
        'unchanged_original38_payloads': 42,
        'distinct37_source_payloads': 6,
        'accepted_anchored_proof_payloads': 60,
        'identical_overlap_paths': duplicate_paths,
        'source_files': len(files), 'source_bytes': sum(e['bytes'] for e in files),
        'driver_source_manifest_entries': 30,
        'files': files,
        'source_imports': 0, 'constructor_queries': 0, 'solver_calls': 0,
        'compiler_calls': 0, 'kernel_replays': 0, 'controls_repeated': False,
        'p196_status': 'UNRESOLVED',
    }
    raw = encoded(receipt)
    install(HERE / 'source_overlay_readback.json', raw)
    print(json.dumps({k: v for k, v in receipt.items() if k != 'files'}))


if __name__ == '__main__':
    main()
