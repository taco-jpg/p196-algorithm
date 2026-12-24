#!/usr/bin/env python3
"""Restore exact accepted imports and an interrupted target; execute no proof."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
import tarfile
import zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime')
PLAN_SHA = '9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4'
REPLAY_HELPER_SHA = '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def bound(path, pin):
    need(path.is_file() and path.stat().st_size == pin['bytes'] and
         digest(path) == pin['sha256'], 'Bound file differs: ' + str(path))


def relative(name):
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.parts and '..' not in path.parts and
         '\\' not in name and path.as_posix().rstrip('/') == name.rstrip('/'),
         'Unsafe archive path: ' + name)
    return Path(*path.parts)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    with temporary.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, path)


def copy_exact(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        need(destination.is_file() and digest(destination) == digest(source),
             'Refuse to overwrite different bytes: ' + str(destination))
        return
    with source.open('rb') as incoming, destination.open('xb') as outgoing:
        shutil.copyfileobj(incoming, outgoing, 1 << 20)
    need(digest(source) == digest(destination), 'Copy changed bytes')


def unpack_zip(archive, destination):
    need(not destination.exists(), 'Fresh artifact directory required')
    destination.mkdir(parents=True)
    seen = set()
    with zipfile.ZipFile(archive) as zip_file:
        for row in zip_file.infolist():
            rel = relative(row.filename)
            key = rel.as_posix()
            need(key not in seen and not stat.S_ISLNK(row.external_attr >> 16),
                 'Duplicate or symbolic-link ZIP entry')
            seen.add(key)
            target = destination / rel
            if row.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                with zip_file.open(row) as incoming, target.open('xb') as outgoing:
                    shutil.copyfileobj(incoming, outgoing, 1 << 20)


def unpack_small(archive, destination, manifest_raw):
    manifest = json.loads(manifest_raw)
    rows = {row['path']: row for row in manifest['files']}
    need(len(rows) == len(manifest['files']), 'Duplicate small manifest path')
    need(not destination.exists(), 'Fresh small import directory required')
    destination.mkdir(parents=True)
    seen = set()
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar:
            rel = relative(member.name)
            need(member.isfile() and member.name not in seen,
                 'Unexpected or duplicate small archive entry')
            seen.add(member.name)
            target = destination / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as incoming, target.open('xb') as outgoing:
                shutil.copyfileobj(incoming, outgoing, 1 << 20)
            if member.name == 'bundle_manifest.json':
                need(target.read_bytes() == manifest_raw, 'Embedded manifest differs')
            else:
                need(member.name in rows, 'Unlisted small import entry')
                bound(target, rows[member.name])
    need(seen == set(rows) | {'bundle_manifest.json'}, 'Incomplete small archive')
    return manifest


def check_small_receipts(manifest, folder, plan):
    need(manifest['closure'] == plan['exact_closure'] and
         manifest['target'] == plan['target'] and
         manifest['proof_execution'] is False and manifest['new_acceptance'] is False,
         'Small import scope differs')
    seen, accepted, pending = set(), 0, 0
    for row in manifest['modules']:
        module = row['module']
        need(module not in seen, 'Duplicate small module')
        seen.add(module)
        pins = plan['exact_closure'][module]
        need(row['source']['sha256'] == pins['source'] and
             row['object']['sha256'] == pins['object'], 'Small module identity differs')
        if row['status'] == 'COMPILED_OFFICIAL_REPLAY_PENDING':
            need(module == plan['target'], 'Unexpected pending target')
            failed = json.loads((folder / row['failed_receipt']['path']).read_text())
            compiled = json.loads((folder / row['compile_receipt']['path']).read_text())
            need(row['failed_receipt']['sha256'] == plan['failed_receipt_sha256'] and
                 row['compile_receipt']['sha256'] == plan['compiled_receipt_sha256'],
                 'Target history differs')
            need(failed['status'] == 'INCOMPLETE_OR_FAILED' and
                 failed['before'] == plan['exact_closure'] and
                 failed['steps'][0]['returncode'] == -9 and
                 compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
                 compiled['module'] == module and compiled['source_sha256'] == pins['source'] and
                 compiled['object_sha256'] == pins['object'] and
                 compiled['object_bytes'] == row['object']['bytes'],
                 'Target acceptance scope differs')
            need(failed['steps'][0]['log_sha256'] == row['failed_log']['sha256'] and
                 compiled['compiler_log_sha256'] == row['compile_log']['sha256'],
                 'Target stage logs differ')
            pending += 1
            continue
        receipt = json.loads((folder / row['receipt']['path']).read_text())
        if row['status'] == 'REUSED_ACCEPTED_EXTERNAL_BASELINE':
            need(module.endswith('.RupComposition') and receipt['status'] == 'PASSED' and
                 receipt['returncode'] == 0 and receipt['command'][-1] == module and
                 receipt['lean_sha256'] == pins['source'] and
                 receipt['olean_sha256'] == pins['object'] and
                 receipt['checker_sha256'] == plan['checker_sha256'] and
                 receipt['log_sha256'] == row['logs'][0]['sha256'],
                 'Original baseline acceptance differs')
        else:
            need(row['status'] == 'REUSED_ACCEPTED_SAME_OBJECT' and
                 receipt['status'] == 'PASS' and receipt['before'] == receipt['after'] and
                 receipt['before'][module] == pins and
                 all(plan['exact_closure'].get(m) == pin for m, pin in receipt['before'].items()),
                 'Accepted small source/object closure differs')
            need(receipt['checker_sha256'] == plan['checker_sha256'] and
                 receipt['compiler_sha256'] == plan['compiler_sha256'], 'Accepted runtime differs')
            need([x['stage'] for x in receipt['steps']] ==
                 ['official_kernel_replay', 'imported_axiom_audit'] and
                 all(x['returncode'] == 0 for x in receipt['steps']), 'Incomplete accepted stages')
            logs = {Path(x['path']).name: x for x in row['logs']}
            need(all(logs[x['stage'] + '.log']['sha256'] == x['log_sha256']
                     for x in receipt['steps']), 'Accepted stage log differs')
        accepted += 1
    need(accepted == 15 and pending == 1 and len(seen) == 16, 'Small acceptance partition')


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--artifact-directory', type=Path, required=True)
    parser.add_argument('--small-bundle', type=Path, required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    need(digest(package / 'plan.json') == PLAN_SHA, 'Frozen bootstrap plan differs')
    plan = json.loads((package / 'plan.json').read_text())
    need(plan['status'] == 'PREPARED_NO_EXECUTION' and plan['proof_execution'] is False and
         plan['runtime_build'] is False and plan['target_acceptance'] == 'PENDING' and
         plan['workspace_root'] == str(ROOT) and plan['runtime_root'] == str(RUNTIME),
         'Bootstrap scope differs')
    need(not ROOT.exists() and not ROOT.is_symlink() and
         not RUNTIME.exists() and not RUNTIME.is_symlink(), 'Fresh original roots required')
    for name, pin in plan['helpers'].items():
        need(digest(package / name) == pin, 'Unchanged helper differs: ' + name)
    need(digest(package / 'legacy_exports.json') == plan['legacy_exports_sha256'],
         'Original accepted-export schema differs')
    need(digest(package / 'small_imports_manifest.json') ==
         plan['small_import_bundle']['manifest_sha256'], 'Small manifest differs')
    bound(args.small_bundle, plan['small_import_bundle'])
    bound(args.artifact_directory / 'runtime.zip', plan['runtime_artifact'])
    legacy = json.loads((package / 'legacy_exports.json').read_text())
    for item in legacy['accepted_dependency_exports']:
        bound(args.artifact_directory / (item['id'] + '.zip'),
              {'bytes': item['artifact_bytes'], 'sha256': item['artifact_sha256']})
    delta = ROOT / 'post_v13_defect_delta'
    evidence = delta / 'pattern24507_hosted_bootstrap'
    evidence.mkdir(parents=True)
    for name in ['plan.json', 'small_imports_manifest.json', 'legacy_exports.json',
                 'restore_bootstrap.py', *plan['helpers']]:
        copy_exact(package / name, evidence / name)
    record = {'status': 'RESTORING_NO_PROOF_EXECUTION', 'proof_invocations': 0,
              'compiler_source_builds': 0, 'old_official_replays': 0,
              'bootstrap_sha256': digest(package / 'restore_bootstrap.py'),
              'plan_sha256': PLAN_SHA, 'target': plan['target'], 'target_acceptance': 'PENDING'}
    receipt_path = evidence / 'bootstrap_receipt.json'
    write_json(receipt_path, record)
    try:
        subprocess.run([sys.executable, '-E', str(package / 'restore_runtime_portable.py'),
                        '--artifact', str(args.artifact_directory / 'runtime.zip'),
                        '--artifact-sha256', plan['runtime_artifact']['sha256'],
                        '--destination', str(RUNTIME)], check=True, timeout=1200)
        ready = json.loads((RUNTIME / 'NATIVE_RUNTIME_READY.json').read_text())
        need(ready['status'] == 'READY_PINNED_TOOLS_ONLY' and
             ready['bundle_sha256'] == plan['runtime_bundle_sha256'] and
             ready['manifest_sha256'] == plan['runtime_manifest_sha256'] and
             ready['lean_sha256'] == plan['compiler_sha256'] and
             ready['checker_sha256'] == plan['checker_sha256'], 'Runtime identity differs')
        toolchain = RUNTIME / 'runtime/toolchain'
        alias = ROOT / 'toolchains/lean-4.19.0-linux'
        alias.parent.mkdir(parents=True)
        alias.symlink_to(toolchain, target_is_directory=True)
        download = evidence / 'accepted_exports'
        for item in legacy['accepted_dependency_exports']:
            folder = download / item['download_subdirectory']
            unpack_zip(args.artifact_directory / (item['id'] + '.zip'), folder)
            group = legacy['accepted_dependency_receipts'][item['report_index']]
            copy_exact(folder / item['report_filename'], ROOT / group['report_path'])
            base = folder / item['export_directory']
            copy_exact(base / 'lean-toolchain', ROOT / 'lean/lean-toolchain')
            for row in group['required_modules']:
                stem = row['module'].replace('.', '/')
                copy_exact(base / stem / 'source.lean', ROOT / 'lean' / (stem + '.lean'))
        legacy_receipt = evidence / 'legacy_import_restoration.json'
        subprocess.run([sys.executable, '-E', str(package / 'restore_accepted_dependencies.py'),
                        'restore', '--root', str(ROOT), '--manifest',
                        str((evidence / 'legacy_exports.json').relative_to(ROOT)),
                        '--download-root', str(download), '--receipt', str(legacy_receipt)],
                       check=True, timeout=1200)
        restored = json.loads(legacy_receipt.read_text())
        need(restored['status'] == 'PASS_RESTORED_EXACT_ACCEPTED_OBJECTS' and
             len(restored['bindings']) == 24 and restored['ledger_entries_restored'] == 0 and
             restored['ledger_entries_overwritten'] == 0 and restored['lean_invocations'] == 0,
             'Original accepted-import transfer differs')
        small = evidence / 'small_imports'
        manifest = unpack_small(args.small_bundle, small,
                                (package / 'small_imports_manifest.json').read_bytes())
        check_small_receipts(manifest, small, plan)
        local = delta / 'local_lean'
        small_by_module = {row['module']: row for row in manifest['modules']}
        for module, pins in plan['exact_closure'].items():
            stem = module.replace('.', '/')
            if module in small_by_module:
                row = small_by_module[module]
                source, obj = small / row['source']['path'], small / row['object']['path']
            else:
                source = ROOT / 'lean' / (stem + '.lean')
                obj = ROOT / 'lean/.lake/build/lib/lean' / (stem + '.olean')
            need(digest(source) == pins['source'] and digest(obj) == pins['object'],
                 'Final import differs: ' + module)
            for origin, suffix in [(source, '.lean'), (obj, '.olean')]:
                target = local / (stem + suffix)
                target.parent.mkdir(parents=True, exist_ok=True)
                os.link(origin, target)
        helper = delta / 'run_first_transport_replay.py'
        copy_exact(small / 'helpers/run_first_transport_replay.py', helper)
        need(digest(helper) == REPLAY_HELPER_SHA, 'Official replay helper differs')
        target_history = small_by_module[plan['target']]
        for key, destination in [
            ('source', 'pattern24507_instances_part022_verification/attempt_0001/source.lean.snapshot'),
            ('object', 'pattern24507_instances_part022_verification/attempt_0001/module.olean'),
            ('compile_receipt', 'pattern24507_instances_part022_verification/attempt_0001/receipt.json'),
            ('compile_log', 'pattern24507_instances_part022_verification/attempt_0001/compiler.log'),
            ('failed_receipt', 'transport_kernel_verification/Pattern24507Instances.Part022/attempt_0001/receipt.json'),
            ('failed_log', 'transport_kernel_verification/Pattern24507Instances.Part022/attempt_0001/official_kernel_replay.log')]:
            copy_exact(small / target_history[key]['path'], delta / destination)
        spec = importlib.util.spec_from_file_location('restored_transport_helper_read_only', helper)
        harness = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(harness)
        need(harness.closure(plan['target']) == plan['exact_closure'], 'Actual closure differs')
        need(digest(harness.C) == plan['checker_sha256'] and
             digest(harness.T / 'bin/lean') == plan['compiler_sha256'], 'Final tool pins differ')
        record.update(status='READY_EXACT_TOOLS_AND_40_IMPORTS_NOT_A_PROOF',
                      exact_closure=plan['exact_closure'], accepted_imports=39,
                      compiled_pending_targets=1, LEAN_SYSROOT=str(toolchain),
                      runtime_receipt_sha256=digest(RUNTIME / 'NATIVE_RUNTIME_READY.json'),
                      legacy_restoration_sha256=digest(legacy_receipt),
                      original_catalog_failure_preserved=ready['whole_workflow_catalog_failure_preserved'],
                      explicit_next_step='The owning coordinator may perform only the interrupted target replay/audit before new batches.')
        write_json(receipt_path, record)
        print(json.dumps(record, indent=2, sort_keys=True))
    except BaseException as error:
        record.update(status='FAILED_OR_INCOMPLETE_NO_PROOF_EXECUTION', error=repr(error))
        write_json(receipt_path, record)
        raise


if __name__ == '__main__':
    main()
