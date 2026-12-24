#!/usr/bin/env python3
"""Require genuine live imports and separate historical acceptance before five new proofs."""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

TRANSFER_SHA = '70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060'
CONSUMER_SHA = 'af6607f8811d4372211ec5e66b8074fb9595866ce074a74088c09fc4cf620d14'

def main():
    if not __debug__:
        raise ValueError('Python optimization is forbidden')
    root = Path.cwd()
    here = Path(__file__).resolve().parent
    helper_path = here / 'accepted_object_transfer.py'
    if hashlib.sha256(helper_path.read_bytes()).hexdigest() != TRANSFER_SHA:
        raise ValueError('Accepted evidence helper differs')
    spec = importlib.util.spec_from_file_location('accepted_objects', helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    need = helper.require
    destination = Path(sys.argv[1])
    consumer_receipt = destination.with_name(destination.stem + '.consumer.json')
    need(not destination.exists() and not consumer_receipt.exists(), 'Use fresh preflight receipts')
    record = {'schema': 'p196-factoring-warm-cache-preflight-v2', 'status': 'STARTED',
              'lean_invocations': 0, 'official_kernel_replays': 0, 'solver_calls': 0,
              'cache_writes': 0, 'ledger_writes': 0, 'new_proof_acceptance': False,
              'live_trace_acceptance_not_inferred': True}
    helper.write_receipt(destination, record)
    try:
        manifest = json.loads((here / 'source_manifest.json').read_text())
        pin = manifest['genuine_import_cache']
        need(pin['status'] == 'BOUND_COMPLETED_FACTORING_PREFIX', 'Completed prefix is not bound')
        for name, identity in manifest['files'].items():
            relative = '.github/workflows/research-41ada-native-closure-factoring.yml' if name == '../../../.github/workflows/research-41ada-native-closure-factoring.yml' else name
            path = helper.confined(root, relative)
            need(path.is_file() and path.stat().st_size == identity['bytes'] and
                 helper.sha_file(path) == identity['sha256'], 'Pinned packet input changed: ' + name)
        toolchain, groups = helper.load_groups(root, manifest)
        expected = {row['module']: row['accepted_key'] for group, _, _ in groups
                    for row in group['required_modules']}
        need(len(expected) == 4, 'Historical acceptance scope differs')
        consumer = here / 'restore_import_cache.py'
        need(helper.sha_file(consumer) == CONSUMER_SHA == pin['consumer_sha256'], 'Genuine consumer changed')
        bundle_root = Path(os.environ['RUNNER_TEMP']) / pin['download_subdirectory'] / pin['bundle_directory']
        command = [sys.executable, str(consumer), 'check', '--root', str(root),
                   '--bundle-root', str(bundle_root), '--bundle-json', pin['bundle_filename'],
                   '--bundle-sha256', pin['bundle_sha256'], '--receipt', str(consumer_receipt)]
        for module in expected:
            command.extend(['--required-root', module])
        subprocess.run(command, check=True)
        checked = json.loads(consumer_receipt.read_text())
        need(checked['schema'] == 'p196-genuine-import-cache-transfer-v2' and
             checked['status'] == 'PASS_GENUINE_CACHE_PRESENT' and
             checked['historical_official_keys'] == expected and
             checked['validated_modules'] == pin['modules'] and len(pin['modules']) == 20 and
             checked['cache_only_module_count'] == 16 and
             checked['live_trace_acceptance_not_inferred'] is True and
             checked['ledger_writes'] == checked['official_kernel_replays'] == checked['lean_invocations'] == 0 and
             all(row['action'] == 'reused-identical' for row in checked['actions']),
             'Complete genuine cache or historical evidence differs')
        bundle = json.loads((bundle_root / pin['bundle_filename']).read_text())
        main_base = os.environ['P196_ACCEPTED_BASE']
        need(main_base == '2a50e3e31712c89ac8cd6cfa04626f0e423d6063' == manifest['accepted_source_baseline'],
             'Immutable accepted source baseline differs')
        # Imported modules are excluded by their unchanged source at the actual verifier baseline.
        # Historical fingerprints are never installed against current Lake traces.
        unchanged = {}
        for row in bundle['modules']:
            source_path = 'lean/' + row['module'].replace('.', '/') + '.lean'
            base_source = subprocess.check_output(['git', 'show', main_base + ':' + source_path])
            need(hashlib.sha256(base_source).hexdigest() == row['source_sha256'],
                 'Imported source differs at verifier baseline: ' + row['module'])
            unchanged[row['module']] = row['source_sha256']
        publication = json.loads((here / 'publication_manifest.json').read_text())
        owned = {'lean/' + row['module'].replace('.', '/') + '.lean' for row in publication['modules']}
        changed = subprocess.check_output(['git', 'diff', '--name-only', main_base, 'HEAD', '--', 'lean'], text=True)
        changed_lean = {p for p in changed.splitlines() if p.endswith('.lean')}
        need(len(owned) == 5 and changed_lean == owned, 'Changed Lean source scope must be exactly the five new targets')
        record.update({'status': 'PASS_COMPLETE_GENUINE_WARM_CACHE_READ_ONLY',
                       'consumer_receipt_sha256': helper.sha_file(consumer_receipt),
                       'bundle_sha256': pin['bundle_sha256'], 'historical_official_keys': expected,
                       'verifier_baseline': main_base, 'unchanged_import_sources': unchanged,
                       'changed_owned_sources': sorted(owned),
                       'ledger_sha256_before_and_after': checked['ledger_sha256_before_and_after']})
    except Exception as error:
        record['status'] = 'BLOCKED_BEFORE_LEAN'
        record['error'] = str(error)
        raise
    finally:
        helper.write_receipt(destination, record)
        print(json.dumps({'status': record['status'], 'historical_roots': len(record.get('historical_official_keys', {})),
                          'imports': len(record.get('unchanged_import_sources', {})), 'lean_invocations': 0}))

if __name__ == '__main__':
    main()
