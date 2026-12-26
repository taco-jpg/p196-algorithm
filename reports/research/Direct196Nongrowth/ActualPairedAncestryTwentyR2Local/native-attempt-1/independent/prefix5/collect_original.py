#!/usr/bin/env python3
"""Read existing original evidence and hash files. No subprocess, network or proof calls."""
import argparse
import hashlib
import json
from pathlib import Path

BASE = Path('/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1')
REVIEW = Path('/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_prefix5_review')
OLD_REVIEW = Path('/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_independent_review/REVIEW.json')
RUNTIME = Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36')
RUNTIME_PROVENANCE = Path('/workspace/scratch/ab208c869d0b/original_artifacts/actual20_r1_original_full/runtime-provenance')

def pin_file(path):
    size = path.stat().st_size
    h = hashlib.sha256()
    g = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
            g.update(block)
    return {'bytes': size, 'sha256': h.hexdigest(), 'git_blob': g.hexdigest()}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--output', required=True)
    args = ap.parse_args()
    original = BASE / 'native-attempt-1'
    packet = BASE / 'packet'
    control = json.loads((BASE / 'PREPARED_CONTROL.json').read_text())
    texts = {}
    text_paths = {}
    def add(name, path):
        texts[name] = path.read_bytes().decode('utf-8')
        text_paths[name] = str(path)
    add('authority/ROOT_ACTIVATION.json', REVIEW / 'ROOT_ACTIVATION.json')
    add('authority/CONTROLLER_REVIEW.json', OLD_REVIEW)
    add('authority/ROOT_NATIVE_HANDOFF.json', BASE / 'ROOT_NATIVE_HANDOFF.json')
    for name in ['result.json', 'progress.json', 'control.json']:
        add('original/' + name, original / name)
    for name in ['actual_paired_gate.py', 'successor_gate.py', 'payload_manifest.json',
                 'evidence/OLD57_COPY_RECEIPT.json', 'evidence/FROZEN_INPUT_VALIDATION.json',
                 'provenance/ACCEPTED_OLD57_INPUTS.json', 'provenance/RUNTIME_AUTHORITY.json']:
        add('packet/' + name, packet / name)
    for module in control['modules'][:6]:
        add('original/' + module['source_path'], original / module['source_path'])
        add('packet/' + module['metadata_path'], packet / module['metadata_path'])
        add('packet/' + module['audit_path'], packet / module['audit_path'])
        directory = original / 'modules' / ('%02d-%s' % (module['index'], module['module'].split('.')[-1]))
        for path in sorted(directory.rglob('*')):
            if path.is_file():
                add('original/' + str(path.relative_to(original)), path)
    add('runtime/export_receipt.json', RUNTIME_PROVENANCE / 'export_receipt.json')
    original_pins = {str(p.relative_to(original)): pin_file(p)
                     for p in sorted(original.rglob('*')) if p.is_file()}
    prepared_pins = {name: pin_file(packet / name) for name in control['files']}
    runtime_pins = {
        'compiler': pin_file(RUNTIME / 'lean4/bin/lean'),
        'checker': pin_file(RUNTIME / 'checker/.lake/build/bin/lean4checker'),
        'original_manifest': pin_file(RUNTIME_PROVENANCE / 'runtime_manifest.json'),
    }
    new_presence = []
    for m in control['modules']:
        stem = original / m['source_path']
        directory = original / 'modules' / ('%02d-%s' % (m['index'], m['module'].split('.')[-1]))
        new_presence.append({
            'index': m['index'], 'module': m['module'],
            'module_directory_exists': directory.is_dir(),
            'source_exists': stem.is_file(),
            'object_exists': stem.with_suffix('.olean').is_file(),
            'trace_exists': stem.with_suffix('.trace').is_file(),
            'evidence_members': sorted(p.name for p in (directory / 'evidence').iterdir())
                if (directory / 'evidence').is_dir() else [],
        })
    data = {
        'schema': 'p196-actual20-r2-original-prefix5-review-input-v1',
        'original_directory': str(original), 'packet_directory': str(packet),
        'runtime_directory': str(RUNTIME),
        'texts': texts, 'text_paths': text_paths,
        'actual_original_file_pins': original_pins,
        'actual_prepared_file_pins': prepared_pins,
        'actual_prepared_control_pin': pin_file(BASE / 'PREPARED_CONTROL.json'),
        'actual_runtime_file_pins': runtime_pins,
        'new_module_presence': new_presence,
        'acquisition': {
            'method': 'Read already existing Root-owned local original evidence; hash all listed bytes.',
            'new_native_processes': 0, 'provider_original_requests': 0,
            'old_object_replays': 0, 'runtime_binary_executions': 0,
            'binary_bodies_in_this_input': False,
            'binary_reproduction_qualification': 'Initial collector read every listed original/prepared binary in full. A text-only checker replay validates these recorded descriptors; it does not claim a new binary read. Re-run this collector against the unchanged original directory to repeat actual byte hashing.',
            'git_identity_qualification': 'Git identities are computed from actual bytes; remote blob existence is not asserted here.',
        },
    }
    out = Path(args.output)
    out.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'output': str(out), 'pin': pin_file(out), 'original_files': len(original_pins),
                      'prepared_files': len(prepared_pins), 'raw_texts': len(texts),
                      'native_processes': 0}, ensure_ascii=False))

if __name__ == '__main__':
    main()
