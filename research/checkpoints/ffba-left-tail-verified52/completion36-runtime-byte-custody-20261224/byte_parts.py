#!/usr/bin/env python3
"""Split one exact optional-runtime ZIP into bounded, hash-bound opaque parts."""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

BLOCK = 1024 * 1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def pin(path):
    h = hashlib.sha256()
    size = 0
    with path.open('rb') as source:
        for block in iter(lambda: source.read(BLOCK), b''):
            size += len(block)
            h.update(block)
    return {'bytes': size, 'sha256': h.hexdigest()}

def save_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--inputs', required=True)
    ap.add_argument('--downloader', required=True)
    ap.add_argument('--work', required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--parts', required=True)
    args = ap.parse_args()
    inputs_path = Path(args.inputs)
    helper = Path(args.downloader)
    work, output, parts = Path(args.work), Path(args.output), Path(args.parts)
    data = json.loads(inputs_path.read_bytes())
    require(data['schema'] == 'p196-runtime36-byte-parts-inputs/v1', 'Input schema differs')
    require(len({str(p.resolve()) for p in (work, output, parts)}) == 3, 'Custody directories must differ')
    require(all(not p.exists() for p in (work, output, parts)), 'Fresh custody directories required')
    work.mkdir(parents=True)
    output.mkdir(parents=True)
    parts.mkdir(parents=True)
    started = time.monotonic()
    report = {
        'schema': 'p196-runtime36-byte-parts-report/v1', 'status': 'INCOMPLETE',
        'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'original': data['original'], 'inputs': pin(inputs_path), 'script': pin(Path(__file__)),
        'custody_run': {
            'id': os.environ.get('GITHUB_RUN_ID'), 'attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'head': os.environ.get('GITHUB_SHA'), 'ref': os.environ.get('GITHUB_REF'),
            'event': os.environ.get('GITHUB_EVENT_NAME'), 'repository': os.environ.get('GITHUB_REPOSITORY')},
        'artifact_metadata_requests': 0, 'download_calls': 0,
        'runtime_zip_member_reads': 0, 'runtime_unpack_calls': 0,
        'lean_calls': 0, 'checker_calls': 0, 'intake_calls': 0, 'proof_replays': 0,
        'accepted_count': data['accepted_count'], 'accepted_count_changed': False,
        'original_proof_run_reexecuted': False, 'original_payload_modified': False,
        'library_create_calls': 0, 'part_artifact_ids': None,
        'part_bytes_limit': data['part_bytes'], 'verified_parts': []}
    phase = 'validate_context'
    try:
        require(os.environ.get('GITHUB_REPOSITORY') == data['repository'], 'Repository differs')
        require(os.environ.get('GITHUB_REF') == 'refs/heads/' + data['activation_branch'], 'Branch differs')
        require(os.environ.get('GITHUB_EVENT_NAME') == 'push', 'Only declared push activation is allowed')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'Repeated custody attempts are not allowed')
        require(re.fullmatch('[0-9a-f]{40}', os.environ.get('GITHUB_SHA', '')) is not None, 'Invalid custody head')
        require(not helper.is_symlink() and pin(helper) == data['pinned_downloader'], 'Pinned downloader differs')
        require(data['part_bytes'] == 96 * 1024 * 1024, 'Part bound differs')
        require(data['expected_parts'] == 6, 'Part count differs')
        original = data['original']
        artifact = original['artifact']
        require(artifact['id'] == 17860608186 and artifact['bytes'] == 560416578, 'Original runtime identity differs')
        require(artifact['sha256'] == '52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38', 'Original runtime digest differs')
        require((artifact['bytes'] + data['part_bytes'] - 1) // data['part_bytes'] == data['expected_parts'], 'Invalid exact chunk schedule')
        require(re.fullmatch('[A-Za-z0-9_.-]+', data['original_filename']) is not None, 'Unsafe original filename')
        token = os.environ['P196_GITHUB_TOKEN']
        require(bool(token), 'Missing workflow token')
        spec = importlib.util.spec_from_file_location('p196_runtime36_pinned_downloader', helper)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        phase = 'verify_original_runtime_artifact_metadata'
        request = urllib.request.Request(
            'https://api.github.com/repos/' + data['repository'] + '/actions/artifacts/' + str(artifact['id']),
            headers={'Accept': 'application/vnd.github+json', 'Authorization': 'Bearer ' + token,
                     'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'p196-runtime36-byte-parts'})
        report['artifact_metadata_requests'] = 1
        with urllib.request.build_opener(module.SafeRedirect()).open(request, timeout=60) as response:
            raw = response.read(1024 * 1024 + 1)
        require(len(raw) <= 1024 * 1024, 'Artifact metadata response exceeds bound')
        actual = json.loads(raw)
        require(actual['id'] == artifact['id'] and actual['name'] == artifact['name'], 'Original artifact identity differs')
        require(actual['expired'] is False, 'Original artifact expired')
        require(actual['size_in_bytes'] == artifact['bytes'], 'Original artifact size differs')
        require(actual['digest'] == 'sha256:' + artifact['sha256'], 'Original artifact digest differs')
        require(actual['workflow_run']['id'] == original['run_id'], 'Original run differs')
        require(actual['workflow_run']['head_sha'] == original['head'], 'Original head differs')
        require(actual['workflow_run']['head_branch'] == original['branch'], 'Original branch differs')
        save_json(output / 'original_artifact_metadata.json', actual)
        phase = 'download_original_runtime_once'
        report['download_calls'] = 1
        save_json(output / 'report.json', report)
        zip_path = work / data['original_filename']
        item = {'id': artifact['id'], 'size_in_bytes': artifact['bytes'], 'sha256': artifact['sha256']}
        status = module.download_artifact(data['repository'], item, zip_path, token)
        require(status == 'DOWNLOADED_EXACT_ZIP', 'Fresh exact original transfer was not completed')
        report['download_status'] = status
        report['original_download_verified'] = {'bytes': artifact['bytes'], 'sha256': artifact['sha256']}
        phase = 'split_entire_opaque_zip_stream'
        offset = 0
        whole = hashlib.sha256()
        rows = []
        with zip_path.open('rb') as source:
            for index in range(data['expected_parts']):
                size = min(data['part_bytes'], artifact['bytes'] - offset)
                require(0 < size <= data['part_bytes'], 'Invalid part size')
                directory = parts / ('part%03d' % index)
                directory.mkdir()
                filename = data['original_filename'] + '.part%03d' % index
                target_path = directory / filename
                digest = hashlib.sha256()
                remaining = size
                with target_path.open('xb') as target:
                    while remaining:
                        block = source.read(min(BLOCK, remaining))
                        require(bool(block), 'Original truncated during splitting')
                        remaining -= len(block)
                        target.write(block)
                        digest.update(block)
                        whole.update(block)
                    target.flush()
                    os.fsync(target.fileno())
                row = {'index': index, 'offset': offset, 'bytes': size, 'sha256': digest.hexdigest(),
                       'directory': directory.name, 'filename': filename,
                       'artifact_name': 'p196-runtime36-byte-part-%03d-%s-%s' %
                           (index, os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT']),
                       'artifact_id': None, 'artifact_sha256': None}
                rows.append(row)
                offset += size
                report['verified_parts'] = rows
                save_json(output / 'report.json', report)
            require(source.read(1) == b'', 'Original exceeds exact pinned size')
        require(offset == artifact['bytes'] and whole.hexdigest() == artifact['sha256'], 'Split source differs from original')
        phase = 'verify_complete_concatenation'
        restored = hashlib.sha256()
        restored_size = 0
        for row in rows:
            path = parts / row['directory'] / row['filename']
            require(not path.is_symlink() and pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']}, 'Part bytes changed')
            with path.open('rb') as source:
                for block in iter(lambda: source.read(BLOCK), b''):
                    restored_size += len(block)
                    require(restored_size <= artifact['bytes'], 'Concatenation exceeds original size')
                    restored.update(block)
        require(restored_size == artifact['bytes'] and restored.hexdigest() == artifact['sha256'], 'Concatenation differs from original ZIP')
        manifest = {'schema': 'p196-runtime36-byte-parts-manifest/v1',
                    'status': 'PASS_EXACT_ORIGINAL_ZIP_SPLIT_AND_REASSEMBLED_BY_HASH',
                    'original': original, 'original_filename': data['original_filename'],
                    'part_bytes_limit': data['part_bytes'], 'part_count': len(rows), 'parts': rows,
                    'reassembled': {'bytes': restored_size, 'sha256': restored.hexdigest()},
                    'runtime_zip_structure_opened': False, 'runtime_zip_member_reads': 0,
                    'proof_or_intake_calls': 0, 'accepted_count_changed': False,
                    'custody_run': report['custody_run'], 'inputs': report['inputs'], 'script': report['script']}
        save_json(output / 'parts_manifest.json', manifest)
        report.update(status='PASS_EXACT_RUNTIME_ZIP_IN_SIX_BOUNDED_BYTE_PARTS', phase='complete',
                      parts_manifest=pin(output / 'parts_manifest.json'),
                      roundtrip={'bytes': restored_size, 'sha256': restored.hexdigest()},
                      runtime_zip_structure_opened=False)
    except Exception as exc:
        report.update(status='FAILED_BYTE_CUSTODY', phase=phase, error_class=type(exc).__name__)
        if isinstance(exc, urllib.error.HTTPError):
            report['http_status'] = exc.code
        elif isinstance(exc, ValueError):
            report['error'] = str(exc)
        raise SystemExit(1)
    finally:
        report['elapsed_seconds'] = time.monotonic() - started
        report['finished_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        save_json(output / 'report.json', report)
        print(json.dumps(report, sort_keys=True), flush=True)

if __name__ == '__main__':
    main()
