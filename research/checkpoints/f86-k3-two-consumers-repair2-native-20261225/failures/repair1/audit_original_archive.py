#!/usr/bin/env python3
"""Read-only byte audit of the one acquired K3 artifact; never imports retained code."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import re
import stat
import sys
import zipfile

EXPECTED_RUN = 51717616201
EXPECTED_HEAD = 'd2d1813ac0df4463f64330bf56e6bee464824c39'
EXPECTED_NAME = 'f86-k3-two-consumers-repair1-51717616201-1'
INNER_NAME = 'r64-k3-two-consumers-repair1-evidence.zip'
MANIFEST_NAME = 'r64-k3-two-consumers-repair1-export-manifest.json'
MAX_EXPANDED_BYTES = 2 * 1024**3

def sha_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def members(archive):
    rows = {}
    total = 0
    for info in archive.infolist():
        name = info.filename
        p = PurePosixPath(name)
        need(name and not p.is_absolute() and '..' not in p.parts
             and '\\' not in name and '\x00' not in name,
             'Unsafe ZIP member: ' + repr(name))
        need(name not in rows, 'Duplicate ZIP member: ' + name)
        mode = info.external_attr >> 16
        kind = stat.S_IFMT(mode)
        need(not info.flag_bits & 1, 'Encrypted member: ' + name)
        if info.is_dir():
            need(kind in (0, stat.S_IFDIR), 'Invalid directory mode: ' + name)
        else:
            need(kind in (0, stat.S_IFREG), 'Non-regular member: ' + name)
        total += info.file_size
        need(total <= MAX_EXPANDED_BYTES, 'Expanded evidence exceeds review bound')
        rows[name] = info
    regular = {name: info for name, info in rows.items() if not info.is_dir()}
    for name in regular:
        need(not any(str(parent) in regular for parent in PurePosixPath(name).parents),
             'File/directory collision: ' + name)
    return regular

def copy_member(archive, info, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    count = 0
    with archive.open(info) as source, destination.open('xb') as target:
        while True:
            block = source.read(1024 * 1024)
            if not block:
                break
            count += len(block)
            digest.update(block)
            target.write(block)
    need(count == info.file_size, 'Member byte-count mismatch: ' + info.filename)
    permission = stat.S_IMODE(info.external_attr >> 16)
    os.chmod(destination, permission or 0o644)
    return {'bytes': count, 'sha256': digest.hexdigest(),
            'zip_mode': oct(info.external_attr >> 16),
            'materialized_mode': oct(permission or 0o644)}

def main():
    need(len(sys.argv) == 4, 'Usage: audit_original_archive.py ORIGINAL_ZIP ARTIFACT_JSON NEW_OUTPUT')
    original = Path(sys.argv[1])
    metadata_path = Path(sys.argv[2])
    out = Path(sys.argv[3])
    need(original.is_file() and not original.is_symlink(), 'Original archive is not a regular file')
    metadata = json.loads(metadata_path.read_text())
    need(metadata['name'] == EXPECTED_NAME and metadata['expired'] is False,
         'Unexpected artifact identity or expiry')
    if metadata.get('workflow_run'):
        need(metadata['workflow_run']['id'] == EXPECTED_RUN and
             metadata['workflow_run']['head_sha'] == EXPECTED_HEAD,
             'Artifact workflow binding mismatch')
    digest = sha_file(original)
    need(metadata.get('digest') == 'sha256:' + digest, 'Original artifact digest mismatch')
    need(metadata['size_in_bytes'] == original.stat().st_size, 'Original artifact size mismatch')
    out.mkdir(parents=True, exist_ok=False)
    report = {'schema': 'p196-k3-original-artifact-byte-review-v1',
              'status': 'BYTE_REVIEW_IN_PROGRESS', 'run_id': EXPECTED_RUN,
              'head_sha': EXPECTED_HEAD, 'artifact_id': metadata['id'],
              'original': {'path': str(original), 'bytes': original.stat().st_size,
                           'sha256': digest}, 'outer_members': {}, 'inner_members': {},
              'retained_code_executed': False, 'proof_acceptance_inferred': False}
    try:
        with zipfile.ZipFile(original) as outer:
            outer_rows = members(outer)
            need(set(outer_rows) == {INNER_NAME}, 'Unexpected outer artifact member inventory')
            inner = out / INNER_NAME
            report['outer_members'][INNER_NAME] = copy_member(outer, outer_rows[INNER_NAME], inner)
        with zipfile.ZipFile(inner) as archive:
            rows = members(archive)
            need(MANIFEST_NAME in rows, 'Missing original export manifest')
            manifest_bytes = archive.read(rows[MANIFEST_NAME])
            manifest = json.loads(manifest_bytes)
            need(manifest['schema'] == 'p196-r64-k3-two-consumers-repair1-evidence-export-v1',
                 'Unexpected export manifest schema')
            declared = manifest['members']
            need(set(rows) == set(declared) | {MANIFEST_NAME}, 'Exact member set mismatch')
            for name, info in rows.items():
                row = copy_member(archive, info, out / 'exact_members' / name)
                if name != MANIFEST_NAME:
                    pin = declared[name]
                    need(re.fullmatch('[0-9a-f]{64}', pin['sha256']) is not None,
                         'Invalid declared digest: ' + name)
                    need(row['bytes'] == pin['bytes'] and row['sha256'] == pin['sha256'],
                         'Original member binding mismatch: ' + name)
                report['inner_members'][name] = row
            report['export_scope'] = {key: manifest.get(key) for key in
                ('job_status', 'old_import_roots_exported', 'provider_cache_exported',
                 'runtime_binary_archive_exported', 'allowed_new_objects', 'omitted_regular_files')}
            for key in ('old_import_roots_exported', 'provider_cache_exported',
                        'runtime_binary_archive_exported'):
                need(manifest[key] is False, 'Unexpected retained export scope: ' + key)
            actual_objects = {name for name in rows if name.endswith('.olean')}
            need(actual_objects <= set(manifest['allowed_new_objects']),
                 'Unexpected exported object')
            report['actual_exported_objects'] = sorted(actual_objects)
        report['status'] = 'PASS_EXACT_ORIGINAL_BYTE_REVIEW_ONLY'
    except Exception as error:
        report['status'] = 'FAILED_BYTE_REVIEW'
        report['failure'] = str(error)
        raise
    finally:
        (out / 'ORIGINAL_BYTE_REVIEW.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'artifact_id': metadata['id'],
                      'outer_files': len(report['outer_members']),
                      'inner_files': len(report['inner_members']),
                      'exported_new_objects': len(report['actual_exported_objects'])}))

if __name__ == '__main__':
    main()
