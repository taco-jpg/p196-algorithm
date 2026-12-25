#!/usr/bin/env python3
"""Restore the byte-pinned accepted Local37 donor; execute no proof or source."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import tarfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
DELTA = ROOT / 'post_v13_defect_delta'
DONOR = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103Local37'
ENDPOINT = 'Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20087Direct.saved_local_unsat'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    with temporary.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)


def safe_name(name):
    p = PurePosixPath(name)
    need(name and not p.is_absolute() and '..' not in p.parts and
         all(x not in ('', '.', '..') for x in name.split('/')) and
         '\\' not in name and '\0' not in name and str(p) == name,
         'Unsafe donor archive path')
    return Path(*p.parts)


def copy_exact(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        need(target.is_file() and not target.is_symlink() and digest(source) == digest(target),
             'Existing accepted import differs')
        return
    with source.open('rb') as incoming, target.open('xb') as outgoing:
        shutil.copyfileobj(incoming, outgoing, 1 << 20)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    need(digest(source) == digest(target), 'Accepted-import copy differs')


def restore(package, plan, base):
    pin = plan['donor_archive']
    archive = package / pin['path']
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == pin['bytes'] and digest(archive) == pin['sha256'],
         'Original accepted donor archive differs')
    out = DELTA / 'saved20168_donor_restoration'
    need(not out.exists(), 'Preserve an existing donor restoration attempt')
    out.mkdir(parents=True)
    record = {'status': 'RESTORING_ACCEPTED_IMPORTS_NO_PROOF_EXECUTION',
              'archive_sha256': pin['sha256'], 'archive_bytes': pin['bytes'],
              'original_run_id': 51655661840, 'original_artifact_id': 17796199487,
              'old_import_builds': 0, 'old_official_replays': 0, 'proof_calls': 0}
    save(out / 'receipt.json', record)
    try:
        with tarfile.open(archive, 'r:gz') as tar:
            members = tar.getmembers()
            names = [m.name for m in members]
            need(len(names) == 137 and len(set(names)) == 137 and
                 all(m.isfile() and 0 <= m.size <= 16 * 1024**2 for m in members) and
                 sum(m.size for m in members) <= 32 * 1024**2,
                 'Original donor archive inventory differs')
            for member in members:
                safe_name(member.name)
            raw = tar.extractfile('MANIFEST.json').read()
            need(hashlib.sha256(raw).hexdigest() == pin['manifest_sha256'],
                 'Original donor manifest differs')
            manifest = json.loads(raw)
            rows = {row['path']: row for row in manifest['files']}
            need(len(rows) == len(manifest['files']) and set(names) == set(rows) | {'MANIFEST.json'},
                 'Original donor manifest coverage differs')
            for member in members:
                target = out / 'original' / safe_name(member.name)
                target.parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as incoming, target.open('xb') as outgoing:
                    shutil.copyfileobj(incoming, outgoing, 1 << 20)
                if member.name == 'MANIFEST.json':
                    need(target.read_bytes() == raw, 'Manifest extraction differs')
                else:
                    row = rows[member.name]
                    need(target.stat().st_size == row['bytes'] and digest(target) == row['sha256'],
                         'Original donor payload differs: ' + member.name)
        gate = out / 'original/artifact/gate'
        receipt_path = gate / 'receipt.json'
        need(digest(receipt_path) == plan['donor_receipt_sha256'], 'Original donor gate receipt differs')
        receipt = json.loads(receipt_path.read_text())
        pins = plan['accepted_imports'][DONOR]
        need(receipt['status'] == 'PASS' and receipt['phase'] == 'complete' and
             receipt['module'] == DONOR and receipt['source_sha256'] == pins['source'] and
             receipt['object_sha256'] == receipt['compiled_object_sha256'] == pins['object'] and
             receipt['endpoint_count'] == 132 and receipt['executed_stages'] == 3 and
             receipt['reused_stages'] == 0, 'Existing donor acceptance differs')
        need(receipt['tools']['lean_sha256'] == plan['compiler_sha256'] and
             receipt['tools']['checker_sha256'] == plan['checker_sha256'],
             'Existing donor runtime identity differs')
        need([s['stage'] for s in receipt['stages']] == ['compile', 'replay', 'audit'],
             'Existing donor stage sequence differs')
        for stage in receipt['stages']:
            need(stage['status'] == 'PASS' and stage['exit_code'] == 0 and
                 stage['mode'] == 'EXECUTED' and stage['compiled_object_match'] is True and
                 stage['source_unchanged'] is True and stage['dependencies_unchanged'] is True and
                 digest(gate / (stage['stage'] + '.log')) == stage['log_sha256'],
                 'Existing donor stage/log identity differs')
        need(ENDPOINT in receipt['endpoints'] and ENDPOINT in receipt['axioms'] and
             set(receipt['axioms'][ENDPOINT]) <= {'propext', 'Quot.sound', 'Classical.choice'},
             'Named accepted donor theorem is absent or has unexpected axioms')
        root = gate / 'lean_env'
        restored = []
        for module in plan['donor_modules']:
            stem = module.replace('.', '/')
            pair = plan['accepted_imports'][module]
            for key, suffix in [('source', '.lean'), ('object', '.olean')]:
                source = root / (stem + suffix)
                need(digest(source) == pair[key], 'Accepted donor source/object differs: ' + module)
                if module != DONOR:
                    need(receipt['dependencies'][stem + suffix] == pair[key],
                         'Donor dependency receipt differs')
                copy_exact(source, base / (stem + suffix))
            restored.append({'module': module, **pair})
        need(len(restored) == 8, 'Exactly eight retained donor pairs required')
        record.update(status='READY_EIGHT_ACCEPTED_DONOR_PAIRS_NO_NEW_PROOF',
                      restored=restored, original_receipt_sha256=digest(receipt_path),
                      donor_endpoint=ENDPOINT, verified_archive_members=137,
                      seven_additional_import_modules=True,
                      shared_RupComposition_reused=True)
        save(out / 'receipt.json', record)
        return record
    except BaseException as error:
        record.update(status='INCOMPLETE_RESTORATION_NO_PROOF_EXECUTION',
                      error_class=type(error).__name__, error=str(error))
        save(out / 'receipt.json', record)
        raise
