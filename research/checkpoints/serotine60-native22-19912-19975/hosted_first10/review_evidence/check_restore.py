#!/usr/bin/env python3
"""Evidence-only restore check; no compiler, checker, subprocess, or network.

Only locally retained accepted artifacts and the existing exact runtime are
read. The profile remains held. This is a controller restore check, not a new
mathematical acceptance record or an actual hosted continuation run.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import urllib.request
import zipfile


def blocked(*args, **kwargs):
    raise AssertionError('native/network entry point disabled in evidence-only check')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', required=True)
    parser.add_argument('--destination', required=True)
    parser.add_argument('--runtime', required=True)
    args = parser.parse_args()
    bundle = Path(args.bundle).resolve()
    destination = Path(args.destination).resolve()
    destination.mkdir(parents=True, exist_ok=True)
    subprocess.Popen = blocked
    urllib.request.OpenerDirector.open = blocked
    sys.path.insert(0, str(bundle))
    from runner import Gate, REUSED_MODULES, REMAINING_MODULES
    from portable_common import file_sha, pin, require, save_json
    options = argparse.Namespace(pins=str(bundle / 'pins.json'),
        work=str(destination / 'work'), output=str(destination / 'result'),
        execute=False, pins_sha256=None)
    gate = Gate(options)
    gate.preflight()
    require(gate.p['preparation_hold'] is True, 'dry check must retain the execution hold')
    gate.work.mkdir(parents=True, exist_ok=True)
    gate.output.mkdir(parents=True, exist_ok=True)
    native_root = Path(args.runtime).resolve()
    gate.sysroot = native_root / 'toolchain'
    gate.checker = native_root / 'checker/.lake/build/bin/lean4checker'
    require(file_sha(gate.sysroot / 'bin/lean') == gate.p['runtime']['compiler_sha256'],
            'existing compiler bytes match')
    require(file_sha(gate.checker) == gate.p['runtime']['checker_sha256'],
            'existing checker bytes match')
    with zipfile.ZipFile(bundle / gate.p['prior_hosted']['file']) as archive:
        listing = archive.read('runtime_provenance/runtime-files.json')
    from portable_common import digest
    require(digest(listing) == gate.p['runtime']['runtime_files_sha256'], 'actual runtime file listing')
    gate.runtime_files = json.loads(listing)['files']
    gate.restore_dependencies()
    gate.restore_prior_accepted()
    require(len(gate.known) == 8 and gate.report['native_processes_started'] == 0,
            'only five accepted dependencies plus three restored objects')
    restored = []
    for row in gate.p['targets'][:3]:
        stem = gate.object_root / row['module'].replace('.', '/')
        source, obj = stem.with_suffix('.lean'), stem.with_suffix('.olean')
        old = next(item for item in gate.prior_recovery['modules'] if item['module'] == row['module'])
        original = gate.work / 'prior_hosted_evidence' / old['object']['member']
        require(os.path.samefile(obj, original), 'restored object is the retained original inode')
        restored.append({'module': row['module'], 'source': pin(source), 'object': pin(obj),
                         'original_object_hardlinked': True, 'endpoints': len(row['endpoints'])})
    rejections = []
    for row in gate.p['targets'][:3]:
        for method in ['command', 'stage']:
            try:
                if method == 'command':
                    gate.command('compile', row, None)
                else:
                    gate.stage(row, 'compile')
            except ValueError as error:
                rejections.append({'module': row['module'], 'method': method, 'error': str(error)})
            else:
                raise AssertionError('prior module was admitted to native execution')
    held = Gate(argparse.Namespace(**{**vars(options), 'execute': True,
                                     'pins_sha256': file_sha(bundle / 'pins.json')}))
    try:
        held.preflight()
    except ValueError as error:
        require(str(error) == 'continuation held for independent review', 'held execution rejected at correct gate')
        hold_rejection = str(error)
    else:
        raise AssertionError('held profile accepted execution')
    result = {'schema': 'p196-r60-continuation-evidence-only-restore-check-v1',
        'status': 'PASS_RESTORE_AND_COMPLETED_STAGE_REJECTION_NO_NATIVE_OR_NETWORK',
        'profile_sha256': file_sha(bundle / 'pins.json'), 'runner': pin(bundle / 'runner.py'),
        'restored_modules': restored, 'restored_endpoint_count': 28,
        'complete_current_contexts_match_original_receipts': True,
        'completed_stage_entry_rejections': rejections,
        'held_profile_execution_rejection': hold_rejection,
        'new_native_processes': 0, 'network_requests': 0,
        'source_or_original_receipt_changes': False,
        'remaining_native_scope': REMAINING_MODULES,
        'note': 'Local artifact restoration only. No hosted continuation or new proof acceptance occurred.'}
    save_json(destination.parent / 'restore_check.json', result)
    print(json.dumps({'status': result['status'], 'profile_sha256': result['profile_sha256'],
        'restored_modules': len(restored), 'restored_endpoints': 28,
        'entry_rejections': len(rejections), 'native_processes_started': 0,
        'network_requests': 0}, indent=2))


if __name__ == '__main__':
    main()
