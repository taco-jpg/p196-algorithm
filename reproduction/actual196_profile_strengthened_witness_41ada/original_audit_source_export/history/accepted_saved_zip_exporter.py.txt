#!/usr/bin/env python3
"""Recover only missing restoration evidence from the already preserved original Git ZIP."""
import base64, hashlib, json, os, pathlib, re, stat, sys
import urllib.error, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/original_restoration_log_readonly_recovery'
BRANCH = 'research/41ada-profile-strengthened-original-restoration-log-recovery'
WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-original-restoration-log-recovery.yml'
REVIEW_STATUS = 'PASS_JOINT_SAVED_GIT_ZIP_MISSING_RESTORATION_LOG_SOURCE'
ORIGINAL_RUN, ORIGINAL_JOB, ORIGINAL_ARTIFACT = 51768643337, 160040470009, 17842275891
ORIGINAL_SOURCE = '0802a01070f602e902d642e31708b7cdfbe6c6d2'
ORIGINAL_PARENT = '633bbde21d40f39f45595e046a9a09f1b2a8e186'
SAVED_ZIP_BLOB = '34cee4edca5621baef0b235a50bb1d66b2cb7bd1'
ZIP_BYTES, ZIP_FILES = 2606002, 301
ZIP_SHA = '420b3f42870694a55f680c8156fe8488eb7ef04c1e29efee1be4fcd53d2796b7'
PRIOR_CARRIER = 17843017738
PRIOR_DIRECTORY_SHA = 'd6f851a6950e418bcb1d48afd149ea8b90480b939d279263ce1862c9d8b4f50f'
PRIOR_FAILURE_SHA = 'f9363a290ccbe35e166b40caae076d624da521855f02862ffcf34c770bb817f2'
PRIOR_PUBLICATION_SHA = '778aa1300a520dc272f0a7be1fe065a8d41be83a2d9e35ede9b6bd43ff70c219'
ALREADY_EXTRACTED = 202
HERE = pathlib.Path(__file__).resolve().parent
PREFIX = 'P196_GIT_ZIP_EXPORT '
CHUNK = 3072
MAX_FILE = 4 * 1024**2
MAX_SELECTED = 8 * 1024**2
STATE = 'workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/hosted_first_official/'
MISSING_TARGETS = ('restoration_driver.log', 'restoration_failure.json', 'runtime_restoration.log',
    'restoration_started.json', 'download_receipt.json', 'runtime_layout_receipt.json',
    'restored_inputs.json', 'started.json')

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def strict_json(raw):
    def unique(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw.decode('utf-8'), object_pairs_hook=unique,
        parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def fields(value, expected, label):
    need(type(value) is dict, label + ' must be an object')
    canonical = lambda x: json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False)
    for key, item in expected.items():
        need(key in value and canonical(value[key]) == canonical(item), label + ' differs at ' + key)

def safe_name(name):
    need(type(name) is str and name and '\\' not in name and '\0' not in name and
         not any(ord(c) < 32 for c in name), 'Unsafe carrier name')
    path = pathlib.PurePosixPath(name)
    need(not path.is_absolute() and all(p not in ('', '.', '..') for p in name.split('/')) and
         path.as_posix() == name, 'Noncanonical carrier name')
    return name

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())

def emit(out, value):
    line = PREFIX + json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)
    print(line, flush=True)
    with (out / 'export.jsonl').open('a', encoding='utf-8') as stream:
        stream.write(line + '\n'); stream.flush()

def export_bytes(out, label, raw, origin):
    need(len(raw) <= MAX_FILE, 'Selected file bound')
    pin = {'label': label, 'bytes': len(raw), 'sha256': sha(raw), 'origin': origin}
    count = (len(raw) + CHUNK - 1) // CHUNK
    emit(out, {'type': 'FILE_BEGIN', **pin, 'chunks': count})
    for index in range(count):
        emit(out, {'type': 'FILE_CHUNK', 'label': label, 'index': index,
            'base64': base64.b64encode(raw[index * CHUNK:(index + 1) * CHUNK]).decode('ascii')})
    emit(out, {'type': 'FILE_END', **pin, 'chunks': count})
    return pin

def get_json(path):
    need(path.startswith('/') and '://' not in path, 'Fixed repository API')
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28',
        'User-Agent': 'p196-saved-diagnostic-readonly-export'}
    with urllib.request.urlopen(urllib.request.Request(API + path, headers=headers, method='GET'),
                                timeout=120) as response:
        raw = response.read(MAX_FILE + 1)
    need(len(raw) <= MAX_FILE, 'Provider metadata bound')
    return raw, strict_json(raw)

def fetch_saved_zip(out):
    raw_response, value = get_json('/git/blobs/' + SAVED_ZIP_BLOB)
    fields(value, {'sha': SAVED_ZIP_BLOB, 'size': ZIP_BYTES, 'encoding': 'base64'}, 'Saved Git ZIP object')
    need(type(value.get('content')) is str, 'Saved ZIP base64 payload')
    encoded = value['content'].replace('\n', '')
    raw = base64.b64decode(encoded, validate=True)
    need(base64.b64encode(raw).decode('ascii') == encoded, 'Canonical saved Git ZIP encoding')
    need(len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA, 'Exact previously saved original ZIP bytes')
    git_identity = hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()
    need(git_identity == SAVED_ZIP_BLOB, 'Exact original Git object identity')
    path = out / 'saved_original.zip'
    immutable(path, raw)
    metadata = {'schema': 'p196-saved-original-git-zip-readback-v1',
        'git_blob': SAVED_ZIP_BLOB, 'bytes': len(raw), 'sha256': sha(raw),
        'git_api_response_bytes': len(raw_response), 'git_api_response_sha256': sha(raw_response),
        'git_zip_reads': 1, 'actions_artifact_downloads': 0, 'proof_calls': 0}
    metadata_raw = (json.dumps(metadata, indent=2) + '\n').encode()
    immutable(out / 'saved_git_zip_readback.json', metadata_raw)
    export_bytes(out, 'saved_git_zip_readback.json', metadata_raw, 'NEW_READ_OF_EXISTING_GIT_ARCHIVE')
    return path

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Non-optimized Python')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPO and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
         'Only the reviewed first missing-log recovery activation')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'Exact owned source checkout')
    current_sha, current_run = os.environ['GITHUB_SHA'], int(os.environ['GITHUB_RUN_ID'])
    need(re.fullmatch(r'[0-9a-f]{40}', current_sha) is not None, 'Current source identity')
    plan_raw, manifest_raw, review_raw = [
        (HERE / name).read_bytes() for name in ('plan.json', 'source_manifest.json', 'independent_review.json')]
    plan, manifest, review = map(strict_json, (plan_raw, manifest_raw, review_raw))
    script_raw, workflow_raw = pathlib.Path(__file__).read_bytes(), (workspace / WORKFLOW).read_bytes()
    identity = {'original_run': ORIGINAL_RUN, 'original_job': ORIGINAL_JOB, 'original_source': ORIGINAL_SOURCE,
        'saved_zip_git_blob': SAVED_ZIP_BLOB, 'saved_zip_bytes': ZIP_BYTES, 'saved_zip_sha256': ZIP_SHA,
        'original_file_count': ZIP_FILES, 'already_extracted_member_count': ALREADY_EXTRACTED,
        'prior_carrier': PRIOR_CARRIER, 'prior_directory_sha256': PRIOR_DIRECTORY_SHA,
        'saved_git_zip_read_limit': 1, 'necessary_central_directory_read_limit': 1,
        'actions_artifact_downloads': 0, 'already_extracted_member_rereads': 0, 'proof_calls': 0, 'git_write_calls': 0}
    source_pins = {'plan_sha256': sha(plan_raw), 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'manifest_sha256': sha(manifest_raw)}
    fields(plan, {**identity, 'schema': 'p196-joint-saved-git-zip-missing-log-plan-v1',
        'status': 'SOURCE_BOUND_AWAITING_INDEPENDENT_REVIEW_AND_ACTIVATION', 'original_parent': ORIGINAL_PARENT,
        'script_sha256': sha(script_raw), 'workflow_sha256': sha(workflow_raw), 'automatic_retry': False}, 'Plan')
    need((HERE / 'workflow.yml.draft').read_bytes() == workflow_raw, 'Exact reviewed workflow')
    fields(review, {**identity, **source_pins, 'status': REVIEW_STATUS}, 'Independent review')
    need(type(review.get('reviewed_commit')) is str and
         re.fullmatch(r'[0-9a-f]{40}', review['reviewed_commit']) is not None, 'Reviewed source commit')
    rows = manifest['files']
    need(type(rows) is list and len(rows) == manifest['file_count'] and
         len({row['path'] for row in rows}) == len(rows), 'Unique source manifest')
    for row in rows:
        path = HERE / safe_name(row['path'])
        need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(HERE), 'Regular source input')
        raw = path.read_bytes()
        fields(row, {'bytes': len(raw), 'sha256': sha(raw)}, 'Pinned source input')
    dispatch = strict_json((HERE / 'dispatch.json').read_bytes())
    fields(dispatch, {**identity, **source_pins, 'mode': 'READ_ONLY_SAVED_GIT_ZIP_MISSING_RESTORATION_LOGS',
        'expected_parent': review['reviewed_commit'], 'independent_review_sha256': sha(review_raw)}, 'Dispatch')
    prior_raw = (HERE / 'reference/prior_carrier_directory.json').read_bytes()
    publication_raw = (HERE / 'reference/original_archive_publication.json').read_bytes()
    failure_raw = (HERE / 'reference/original_failure.json').read_bytes()
    need(sha(prior_raw) == PRIOR_DIRECTORY_SHA and sha(publication_raw) == PRIOR_PUBLICATION_SHA and
         sha(failure_raw) == PRIOR_FAILURE_SHA, 'Actual retained prior evidence')
    prior, publication, failure = map(strict_json, (prior_raw, publication_raw, failure_raw))
    fields(prior, {'carrier_artifact': PRIOR_CARRIER,
        'carrier_sha256': '2aca62fc88a9bebc28e263686a2b4510aa9e2b1f76448d8de58d11a591251092'},
        'Prior carrier directory')
    need(type(prior['files']) is list and len(prior['files']) == 207 and
         len({row['path'] for row in prior['files']}) == 207, 'Complete exact prior carrier directory')
    for row in prior['files']:
        safe_name(row['path'])
    excluded = {row['path'][len('original_members/'):] for row in prior['files']
                if row['path'].startswith('original_members/')}
    need(len(excluded) == ALREADY_EXTRACTED, 'Exactly 202 previously extracted original members')
    targets = {STATE + name for name in MISSING_TARGETS}
    need(not targets & excluded, 'Previously extracted members cannot be selected again')
    fields(publication, {'artifact_id': ORIGINAL_ARTIFACT, 'bytes': ZIP_BYTES,
        'sha256': ZIP_SHA, 'git_blob': SAVED_ZIP_BLOB}, 'Actual original ZIP publication')
    fields(failure, {'phase': 'EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION',
        'target_source_compilations': 0, 'metadata_freezer_invocations': 0,
        'official_wrapper_invocations': 0, 'old_import_compiles': 0, 'old_proof_replays': 0},
        'Original failure before proof dispatch')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_joint_original_restoration_log_readonly_recovery'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed recovery')
    out.mkdir()
    record = {'schema': 'p196-joint-saved-git-zip-missing-log-execution-v1', **identity,
        'status': 'STARTED_MISSING_LOG_RECOVERY_ONLY', 'phase': 'PROVIDER_SOURCE_IDENTITY',
        'hosted_run': current_run, 'hosted_source': current_sha, 'saved_git_zip_reads': 0,
        'necessary_central_directory_reads': 0, 'selected_member_reads': 0,
        'compiler_calls': 0, 'checker_calls': 0, 'reader_reruns': 0, 'control_calls': 0,
        'original_restoration_error': 'NOT_INTERPRETED', 'original_proof_acceptance': False,
        'automatic_retry': False, 'P196': 'UNRESOLVED'}
    failed = False
    try:
        providers = {}
        for label, path in (
            ('recovery_source_commit', '/git/commits/' + current_sha),
            ('recovery_source_runs', '/actions/runs?head_sha=' + current_sha + '&per_page=100')):
            raw, value = get_json(path)
            providers[label] = value
            immutable(out / 'provider' / (label + '.json'), raw)
            export_bytes(out, 'provider/' + label + '.json', raw, 'CURRENT_READ_ONLY_PROVIDER_RESPONSE')
        current = providers['recovery_source_commit']
        need(current['sha'] == current_sha and [p['sha'] for p in current['parents']] == [review['reviewed_commit']],
             'Reviewed single-parent child')
        listing = providers['recovery_source_runs']
        matches = [r for r in listing['workflow_runs'] if r['head_sha'] == current_sha and r['path'] == WORKFLOW]
        need(listing['total_count'] < 100 and len(matches) == 1 and matches[0]['id'] == current_run,
             'Exactly the first recovery run for this source')
        record.update(phase='SINGLE_READ_OF_EXISTING_GIT_ZIP', saved_git_zip_reads=1)
        immutable(out / 'git_zip_read_started.json', (json.dumps(record, indent=2) + '\n').encode())
        archive = fetch_saved_zip(out)
        record.update(phase='NECESSARY_CENTRAL_DIRECTORY_READ', necessary_central_directory_reads=1)
        # One explicit new directory read is necessary because the original diagnostic stopped before its inventory.
        with zipfile.ZipFile(archive) as saved:
            infos = saved.infolist()
            need(len(infos) <= 4096 and len({x.filename for x in infos}) == len(infos), 'Unique bounded directory')
            files = [x for x in infos if not x.is_dir()]
            need(len(files) == ZIP_FILES and sum(x.file_size for x in files) <= 128 * 1024**2,
                 'Exact original file count and bounded expansion')
            for info in infos:
                safe_name(info.filename[:-1] if info.is_dir() else info.filename)
                if not info.is_dir():
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                         not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                         0 <= info.file_size <= 16 * 1024**2, 'Regular bounded original entry')
            names = {x.filename for x in files}
            need(excluded <= names, 'All prior extracted names belong to the same complete saved original ZIP')
            indexed = {x.filename: x for x in files}
            for row in prior['files']:
                if row['path'].startswith('original_members/'):
                    name = row['path'][len('original_members/'):]
                    need(indexed[name].file_size == row['bytes'] and indexed[name].CRC == row['crc32'],
                         'Prior extracted member metadata matches the saved original directory')
            chosen = [x for x in files if x.filename in targets]
            need(len(chosen) <= 8 and all(x.filename not in excluded and x.file_size <= MAX_FILE for x in chosen) and
                 sum(x.file_size for x in chosen) <= MAX_SELECTED, 'Bounded previously unextracted targets only')
            index = {'schema': 'p196-saved-original-central-directory-v1',
                'saved_zip_git_blob': SAVED_ZIP_BLOB, 'saved_zip_sha256': ZIP_SHA,
                'files': [{'path': x.filename, 'bytes': x.file_size,
                    'compressed_bytes': x.compress_size, 'crc32': x.CRC} for x in files],
                'necessary_central_directory_reads': 1, 'already_extracted_member_count': len(excluded),
                'selected_paths': [x.filename for x in chosen], 'missing_targets': sorted(targets - names),
                'already_extracted_member_rereads': 0, 'full_original_materialization': False}
            raw_index = (json.dumps(index, indent=2) + '\n').encode()
            immutable(out / 'saved_original_directory.json', raw_index)
            export_bytes(out, 'saved_original_directory.json', raw_index, 'ONE_NECESSARY_SAVED_ORIGINAL_DIRECTORY_READ')
            record.update(phase='MISSING_RESTORATION_MEMBER_BYTES', exported_files=[],
                restoration_driver_present=STATE + 'restoration_driver.log' in names,
                missing_targets=sorted(targets - names))
            for info in sorted(chosen, key=lambda x: x.filename):
                raw = saved.read(info)
                record['selected_member_reads'] += 1
                need(len(raw) == info.file_size, 'Selected member length')
                immutable(out / 'selected' / info.filename, raw)
                record['exported_files'].append(export_bytes(out, info.filename, raw, 'EXACT_PREVIOUSLY_UNEXTRACTED_ORIGINAL_MEMBER'))
        record.update(status='PASS_SAVED_ORIGINAL_MISSING_MEMBER_BYTE_EXPORT_ONLY',
            phase='COMPLETE_RAW_MISSING_MEMBER_EXPORT_NO_PROOF_INFERENCE')
    except BaseException as error:
        failed = True
        record.update(status='INCOMPLETE_MISSING_LOG_RECOVERY_NO_PROOF_INFERENCE', error_class=type(error).__name__,
            http_status=error.code if isinstance(error, urllib.error.HTTPError) else None)
    finally:
        raw_record = (json.dumps(record, indent=2) + '\n').encode()
        immutable(out / 'execution_receipt.json', raw_record)
        export_bytes(out, 'execution_receipt.json', raw_record, 'NEW_MISSING_LOG_RECOVERY_EXECUTION_ONLY')
        emit(out, {'type': 'EXPORT_END', 'status': record['status'], 'receipt_sha256': sha(raw_record),
            'saved_zip_git_blob': SAVED_ZIP_BLOB, 'original_proof_acceptance': False,
            'original_restoration_error': 'NOT_INTERPRETED', 'proof_calls': 0, 'git_write_calls': 0})
    return 1 if failed else 0

if __name__ == '__main__':
    sys.exit(main())
