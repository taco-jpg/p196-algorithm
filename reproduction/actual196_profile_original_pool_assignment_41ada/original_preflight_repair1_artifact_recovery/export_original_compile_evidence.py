#!/usr/bin/env python3
"""Preserve selected exact original compile bytes; no proof execution or acceptance."""
import base64, hashlib, json, os, pathlib, re, stat, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
PACKAGE = 'reproduction/actual196_profile_original_pool_assignment_41ada/original_preflight_repair1_artifact_recovery'
BRANCH = 'research/41ada-original-pool-assignment-original-artifact-recovery1'
WORKFLOW = '.github/workflows/research-41ada-original-pool-assignment-original-artifact-recovery1.yml'
REVIEW_STATUS = 'PASS_ORIGINAL_POOL_ASSIGNMENT_SELECTED_COMPILE_RECOVERY_SOURCE'
ORIGINAL_RUN, ORIGINAL_JOB, ARTIFACT = 51920499791, 160526351542, 17900593497
ORIGINAL_SOURCE = '86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6'
ORIGINAL_PARENT = '69fefb2506bcd12871b6c31411bb77f4ba9cc3dd'
ORIGINAL_BRANCH = 'research/41ada-profile-original-pool-assignment-first-compile'
ORIGINAL_WORKFLOW = '.github/workflows/research-41ada-profile-original-pool-assignment-first-compile.yml'
ARTIFACT_NAME = 'p196-profile-original-pool-assignment-first-compile-51920499791-1'
SIZE = 40844369
SHA = 'f583a38fac473cf99b662c5be5095ca85e0f7c9eae2f3c2798a6822120df912e'
SELECTION_CONTRACT_SHA = 'cf8cb6db598520f2d425a45e5b622cfd979d745d6b0a2d94829addb8d3c77ec1'
SELECTED = json.loads(r'''[{"role":"compile_receipt","candidates":["tmp/p196_profile_original_pool_assignment_first_compile_staging/ProfileOriginalPoolAssignment/attempt_0001/receipt.json"],"minimum_bytes":1,"maximum_bytes":4194304,"expected_sha256":null},{"role":"compiled_object","candidates":["tmp/p196_profile_original_pool_assignment_first_compile_staging/ProfileOriginalPoolAssignment/attempt_0001/module.olean"],"minimum_bytes":64,"maximum_bytes":4194304,"expected_sha256":null},{"role":"source_snapshot","candidates":["tmp/p196_profile_original_pool_assignment_first_compile_staging/ProfileOriginalPoolAssignment/attempt_0001/source.lean.snapshot"],"minimum_bytes":7758,"maximum_bytes":7758,"expected_sha256":"ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599"},{"role":"compiler_log","candidates":["tmp/p196_profile_original_pool_assignment_first_compile_staging/ProfileOriginalPoolAssignment/attempt_0001/compiler.log"],"minimum_bytes":0,"maximum_bytes":262144,"expected_sha256":null},{"role":"compiled_only_report","candidates":["workspace/scratch/41adaf5a294f/profile_original_pool_assignment/first_compile/hosted_first_compile/compiled_only_report.json"],"minimum_bytes":1,"maximum_bytes":262144,"expected_sha256":null},{"role":"installation_receipt","candidates":["workspace/scratch/41adaf5a294f/profile_original_pool_assignment/first_compile/first_compile_installation.json"],"minimum_bytes":1,"maximum_bytes":65536,"expected_sha256":null},{"role":"import_inventory","candidates":["workspace/scratch/41adaf5a294f/profile_original_pool_assignment/first_compile/harness/import_inventory.json"],"minimum_bytes":80370,"maximum_bytes":80370,"expected_sha256":"65a982bb55ea89fa564c5da0567f3f8a17dd403378d1a5b8fdb99cf3a6a12ec7"}]''')
IDENTITY = json.loads(r'''{"original_run":51920499791,"original_job":160526351542,"original_attempt":1,"original_source":"86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6","original_artifact":17900593497,"original_artifact_bytes":40844369,"original_artifact_sha256":"f583a38fac473cf99b662c5be5095ca85e0f7c9eae2f3c2798a6822120df912e","original_archive_download_limit":1,"central_directory_read_limit":1,"selected_member_limit":7,"selected_member_bytes_limit":8388608,"stdout_raw_bytes_limit":10485760,"maximum_directory_entries":16384,"previously_acquired_original_body_reads":0,"original_log_request_attempts":1,"original_raw_log_received":false,"original_log_retries":0,"original_decoder_invocations":0,"proof_calls":0,"git_write_calls":0}''')
HERE = pathlib.Path(__file__).resolve().parent
PREFIX = 'P196_ORIGINAL_POOL_COMPILE_RECOVERY '
CHUNK = 3072
MAX_FILE = 4 * 1024**2
MAX_SELECTED_TOTAL = 8 * 1024**2
MAX_STDOUT_TOTAL = 10 * 1024**2
MAX_METADATA = 256 * 1024
EMITTED_BYTES = 0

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
    global EMITTED_BYTES
    need(len(raw) <= MAX_FILE and EMITTED_BYTES + len(raw) <= MAX_STDOUT_TOTAL, 'Selected file and aggregate bounds')
    EMITTED_BYTES += len(raw)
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
        'User-Agent': 'p196-original-pool-original-compile-readonly-recovery'}
    with urllib.request.urlopen(urllib.request.Request(API + path, headers=headers, method='GET'),
                                timeout=120) as response:
        raw = response.read(MAX_METADATA + 1)
    need(len(raw) <= MAX_METADATA, 'Provider metadata bound')
    return raw, strict_json(raw)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def download_original_artifact(path):
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
    request = urllib.request.Request(API + '/actions/artifacts/' + str(ARTIFACT) + '/zip',
        headers=headers, method='GET')
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(request, timeout=120)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), 'Expected carrier redirect')
        location = error.headers.get('Location', '')
        parsed = urllib.parse.urlsplit(location)
        need(parsed.scheme == 'https' and parsed.hostname and
             parsed.username is None and parsed.password is None, 'HTTPS carrier redirect')
        response = urllib.request.urlopen(urllib.request.Request(location, method='GET'), timeout=120)
    count, digest = 0, hashlib.sha256()
    partial = path.with_suffix('.partial')
    with response, partial.open('xb') as stream:
        while True:
            block = response.read(min(1024**2, SIZE + 1 - count))
            if not block:
                break
            stream.write(block); digest.update(block); count += len(block)
            need(count <= SIZE, 'Carrier exceeds exact size')
        stream.flush(); os.fsync(stream.fileno())
    need(count == SIZE and digest.hexdigest() == SHA, 'Carrier bytes differ')
    partial.rename(path)

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Non-optimized Python')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPO and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
         'Only the independently reviewed first original-evidence recovery')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'Exact owned checkout')
    current_sha, current_run = os.environ['GITHUB_SHA'], int(os.environ['GITHUB_RUN_ID'])
    need(re.fullmatch(r'[0-9a-f]{40}', current_sha) is not None, 'Current source identity')
    plan_raw, manifest_raw, review_raw = [
        (HERE / name).read_bytes() for name in ('plan.json', 'source_manifest.json', 'independent_review.json')]
    plan, manifest, review = map(strict_json, (plan_raw, manifest_raw, review_raw))
    script_raw, workflow_raw = pathlib.Path(__file__).read_bytes(), (workspace / WORKFLOW).read_bytes()
    identity = IDENTITY
    contract_raw = (HERE / 'selection_contract.json').read_bytes()
    need(sha(contract_raw) == SELECTION_CONTRACT_SHA, 'Exact selected original evidence contract')
    contract = strict_json(contract_raw)
    fields(contract, {**identity, 'selected_members': SELECTED,
        'original_parent': ORIGINAL_PARENT, 'original_artifact_name': ARTIFACT_NAME,
        'original_branch': ORIGINAL_BRANCH, 'original_workflow': ORIGINAL_WORKFLOW,
        'whole_original_archive_preserved': True, 'unselected_body_reads': 0},
        'Source-bound selection contract')
    pins = {'plan_sha256': sha(plan_raw), 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'manifest_sha256': sha(manifest_raw),
        'selection_contract_sha256': sha(contract_raw),
        'decoder_sha256': sha((HERE / 'decode_original_compile_stdout.js').read_bytes()),
        'decoder_contract_sha256': sha((HERE / 'decoder_contract.json').read_bytes())}
    fields(plan, {**identity, 'schema': 'p196-original-pool-original-compile-recovery-plan-v1',
        'status': 'SOURCE_BOUND_AWAITING_INDEPENDENT_REVIEW_AND_ACTIVATION',
        'original_parent': ORIGINAL_PARENT, 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'selection_contract_sha256': sha(contract_raw),
        'decoder_sha256': pins['decoder_sha256'],
        'decoder_contract_sha256': pins['decoder_contract_sha256'],
        'selected_members': SELECTED, 'automatic_retry': False}, 'Exact source plan')
    need((HERE / 'workflow.yml.draft').read_bytes() == workflow_raw, 'Exact reviewed workflow')
    fields(review, {**identity, **pins, 'status': REVIEW_STATUS}, 'Independent review')
    need(type(review.get('reviewed_commit')) is str and
         re.fullmatch(r'[0-9a-f]{40}', review['reviewed_commit']) is not None, 'Reviewed source commit')
    rows = manifest['files']
    need(type(rows) is list and len(rows) == manifest['file_count'] and
         len({row['path'] for row in rows}) == len(rows), 'Unique source manifest')
    for row in rows:
        path = HERE / safe_name(row['path'])
        need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(HERE), 'Regular source input')
        raw = path.read_bytes()
        fields(row, {'bytes': len(raw), 'sha256': sha(raw)}, 'Exact source input')
    dispatch = strict_json((HERE / 'dispatch.json').read_bytes())
    fields(dispatch, {**identity, **pins, 'mode': 'READ_ONLY_SELECTED_ORIGINAL_COMPILE_EVIDENCE_RECOVERY',
        'expected_parent': review['reviewed_commit'], 'independent_review_sha256': sha(review_raw)}, 'Dispatch')
    failure_raw = (HERE / 'reference/log_transport_failure.json').read_bytes()
    binding_raw = (HERE / 'reference/closed_original_intake_binding.json').read_bytes()
    need(sha(failure_raw) == contract['original_log_transport_failure_sha256'] and
         sha(binding_raw) == contract['original_closed_binding_sha256'], 'Exact retained original observation bytes')
    failure, original_binding = map(strict_json, (failure_raw, binding_raw))
    fields(failure, {'schema': 'p196-original-pool-repair1-original-log-transport-observation-v1',
        'status': 'ORIGINAL_LOG_TRANSPORT_ERROR_NO_BYTES_INTAKE_CLOSED',
        'provider_run_conclusion': 'success', 'provider_job_conclusion': 'success',
        'http_status': None, 'cause': 'UNKNOWN', 'original_log_requests': 1,
        'original_log_bytes_returned': 0, 'decoder_invocations': 0,
        'original_artifact_reads': 0, 'original_intake_closed': True,
        'log_retry_authorized': False, 'artifact_id': ARTIFACT, 'artifact_size': SIZE,
        'artifact_sha256': SHA, 'artifact_status': 'UNREAD',
        'compiler_replay_authorized': False, 'proof_acceptance': False,
        'full_kernel_acceptance': False}, 'Unrepeated original log transport failure')
    fields(original_binding, {'schema': 'p196-original-pool-preflight-repair1-actual-original-binding-v1',
        'source_commit': ORIGINAL_SOURCE, 'run_id': ORIGINAL_RUN, 'job_id': ORIGINAL_JOB,
        'attempt': 1, 'branch': ORIGINAL_BRANCH, 'workflow': ORIGINAL_WORKFLOW,
        'event': 'push', 'provider_conclusion': 'success', 'job_conclusion': 'success',
        'source_operations_commit': ORIGINAL_PARENT,
        'mathematical_source_commit': '77ee8d5a5da482b5d5ec58fd8c99d77c4d7580af',
        'source_sha256': 'ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599', 'source_bytes': 7758,
        'source_api_review_commit': '31f038d9b81ff08b5eac1499032aeec4cf4b7d12',
        'original_artifact_reads': 0, 'artifact_status': 'UNREAD',
        'original_log_requests': 1, 'decoder_invocations': 0, 'original_intake_closed': True,
        'original_log_sha256': None, 'original_log_bytes': None,
        'original_log_outcome': 'UNKNOWN_NO_BYTES_RETURNED',
        'original_log_error': 'Transport closed', 'actual_compiler_receipt': None,
        'actual_object': None, 'artifact_recovery_required': True,
        'proof_acceptance': False}, 'Exact closed original provider binding')
    need(failure['binding'] == original_binding, 'One retained original observation')
    fields(original_binding['artifact'], {'id': ARTIFACT, 'name': ARTIFACT_NAME,
        'size_in_bytes': SIZE, 'digest': 'sha256:' + SHA, 'expired': False},
        'Retained original artifact identity')
    fields(original_binding['artifact']['workflow_run'], {'id': ORIGINAL_RUN,
        'head_sha': ORIGINAL_SOURCE, 'head_branch': ORIGINAL_BRANCH},
        'Retained original artifact provenance')
    retained_commit = strict_json((HERE / 'reference/original_activation_commit.json').read_bytes())
    need(retained_commit['sha'] == ORIGINAL_SOURCE and
         [p['sha'] for p in retained_commit['parents']] == [ORIGINAL_PARENT],
         'Original activation single parent retained')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_original_pool_assignment_artifact_recovery_51920499791'
    need(not out.exists() and not out.is_symlink(), 'No resumed or repeated export')
    out.mkdir()
    record = {'schema': 'p196-original-pool-original-compile-recovery-execution-v1', **identity,
        'status': 'STARTED_UNREAD_ORIGINAL_COMPILE_EVIDENCE_RECOVERY', 'phase': 'PROVIDER_SOURCE_IDENTITY',
        'hosted_run': current_run, 'hosted_source': current_sha, 'hosted_attempt': 1,
        'hosted_job_name': os.environ.get('GITHUB_JOB'), 'original_archive_preserved': False,
        'original_log_requests': 0, 'unselected_body_reads': 0, 'original_receipt_interpretations': 0,
        'original_log_transport_cause': 'UNKNOWN',
        'original_archive_downloads': 0, 'central_directory_reads': 0, 'selected_member_reads': 0,
        'compiler_calls': 0, 'checker_calls': 0, 'reader_reruns': 0, 'restoration_calls': 0,
        'control_calls': 0, 'query_executions': 0, 'original_receipts_reserialized': False,
        'original_proof_acceptance_inferred': False, 'automatic_retry': False, 'P196': 'UNRESOLVED'}
    failed = False
    try:
        providers = {}
        for label, path in (
            ('export_source_commit', '/git/commits/' + current_sha),
            ('export_source_runs', '/actions/runs?head_sha=' + current_sha + '&per_page=100'),
            ('original_run', '/actions/runs/' + str(ORIGINAL_RUN)),
            ('original_artifact', '/actions/artifacts/' + str(ARTIFACT))):
            raw, value = get_json(path)
            providers[label] = value
            immutable(out / 'provider' / (label + '.json'), raw)
            export_bytes(out, 'provider/' + label + '.json', raw, 'CURRENT_READ_ONLY_PROVIDER_RESPONSE')
        current = providers['export_source_commit']
        need(current['sha'] == current_sha and [p['sha'] for p in current['parents']] == [review['reviewed_commit']],
             'Reviewed single-parent export child')
        listing = providers['export_source_runs']
        matches = [r for r in listing['workflow_runs'] if r['head_sha'] == current_sha and r['path'] == WORKFLOW]
        need(type(listing['total_count']) is int and listing['total_count'] < 100 and
             len(matches) == 1 and matches[0]['id'] == current_run, 'One first export run')
        original = providers['original_run']
        fields(original, {'id': ORIGINAL_RUN, 'head_sha': ORIGINAL_SOURCE, 'head_branch': ORIGINAL_BRANCH,
            'run_attempt': 1, 'path': ORIGINAL_WORKFLOW, 'event': 'push',
            'status': 'completed', 'conclusion': 'success'}, 'Original completed successful run')
        artifact = providers['original_artifact']
        fields(artifact, {'id': ARTIFACT, 'name': ARTIFACT_NAME, 'size_in_bytes': SIZE,
            'digest': 'sha256:' + SHA, 'expired': False}, 'Exact untouched successful artifact')
        fields(artifact['workflow_run'], {'id': ORIGINAL_RUN, 'head_sha': ORIGINAL_SOURCE,
            'head_branch': ORIGINAL_BRANCH}, 'Original artifact provenance')
        record.update(phase='SINGLE_ORIGINAL_SUCCESS_ARTIFACT_DOWNLOAD', original_archive_downloads=1)
        immutable(out / 'archive_download_started.json', (json.dumps(record, indent=2) + '\n').encode())
        archive = out / 'original_success_artifact.zip'
        download_original_artifact(archive)
        record.update(phase='ONE_CENTRAL_DIRECTORY_READ', central_directory_reads=1,
            original_archive_preserved=True, original_archive_bytes=SIZE, original_archive_sha256=SHA)
        with zipfile.ZipFile(archive) as saved:
            infos = saved.infolist()
            need(len(infos) <= 16384 and len({x.filename for x in infos}) == len(infos),
                 'Unique bounded original directory')
            files = [x for x in infos if not x.is_dir()]
            need(sum(x.file_size for x in files) <= 2 * 1024**3,
                 'Bounded declared original expansion; no other bodies read')
            for info in infos:
                safe_name(info.filename[:-1] if info.is_dir() else info.filename)
                need(len(info.filename.encode('utf-8')) <= 1024 and
                     info.orig_filename == info.filename and not info.flag_bits & 1 and
                     info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                     0 <= info.compress_size <= SIZE and 0 <= info.header_offset < SIZE,
                     'Canonical unencrypted bounded original directory entry')
                if info.is_dir():
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFDIR) and
                         info.file_size == 0, 'Regular empty directory entry')
                else:
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                         0 <= info.file_size <= 256 * 1024**2, 'Regular bounded original entry')
            chosen, names, total = [], set(), 0
            for row in SELECTED:
                matches = [x for x in files if x.filename in row['candidates']]
                need(len(matches) == 1, 'Unique exact owned selected member: ' + row['role'])
                info = matches[0]
                need(info.filename not in names and
                     row['minimum_bytes'] <= info.file_size <= row['maximum_bytes'],
                     'Selected original identity and size: ' + row['role'])
                names.add(info.filename); total += info.file_size
                chosen.append((row, info))
            need(len(chosen) == 7 and total <= MAX_SELECTED_TOTAL,
                 'Seven original bodies within aggregate bound before body reads')
            directory = {'schema': 'p196-original-pool-selected-compile-directory-v1',
                'original_artifact': ARTIFACT, 'original_artifact_sha256': SHA,
                'original_directory_entries': len(infos), 'original_directory_files': len(files),
                'central_directory_reads': 1, 'selected_total_bytes': total,
                'selected_members': [{'role': row['role'], 'path': info.filename,
                    'bytes': info.file_size, 'compressed_bytes': info.compress_size, 'crc32': info.CRC}
                    for row, info in chosen],
                'other_member_bodies_read': 0, 'original_log_requests': 0,
                'full_original_materialization': False}
            directory_raw = (json.dumps(directory, indent=2) + '\n').encode()
            need(len(directory_raw) <= 65536, 'Bounded selected directory record')
            immutable(out / 'selected_directory_metadata.json', directory_raw)
            export_bytes(out, 'selected_directory_metadata.json', directory_raw,
                'ONE_ORIGINAL_DIRECTORY_READ_WITHOUT_OTHER_MEMBER_BODIES')
            record['selected_members'] = []
            for row, info in chosen:
                record.update(phase='SELECTED_ORIGINAL_BODY_' + row['role'],
                    selected_member_reads=record['selected_member_reads'] + 1)
                with saved.open(info, 'r') as stream:
                    raw = stream.read(info.file_size + 1)
                need(len(raw) == info.file_size, 'Original member exact declared length')
                immutable(out / 'selected' / (row['role'] + '.bin'), raw)
                pin = export_bytes(out, 'original/' + row['role'], raw,
                    'EXACT_UNREAD_ORIGINAL_ARTIFACT_MEMBER')
                record['selected_members'].append({**pin, 'archive_path': info.filename})
                if row['expected_sha256'] is not None:
                    need(sha(raw) == row['expected_sha256'], 'Exact prior source pin')
        record.update(status='PASS_SELECTED_ORIGINAL_COMPILE_BYTE_EXPORT_ONLY',
            phase='COMPLETE_ORIGINAL_BYTES_NO_PROOF_ACCEPTANCE')
    except BaseException as error:
        failed = True
        record.update(status='INCOMPLETE_ORIGINAL_COMPILE_EXPORT_NO_PROOF_INFERENCE',
            error_class=type(error).__name__,
            http_status=error.code if isinstance(error, urllib.error.HTTPError) else None)
    finally:
        raw_record = (json.dumps(record, indent=2) + '\n').encode()
        need(len(raw_record) <= 65536, 'Bounded recovery execution receipt')
        immutable(out / 'execution_receipt.json', raw_record)
        export_bytes(out, 'execution_receipt.json', raw_record, 'NEW_SELECTED_BODY_RECOVERY_EXECUTION_ONLY')
        emit(out, {'type': 'EXPORT_END', 'status': record['status'], 'receipt_sha256': sha(raw_record),
            'original_artifact': ARTIFACT, 'original_artifact_sha256': SHA,
            'original_proof_acceptance_inferred': False, 'proof_calls': 0, 'git_write_calls': 0})
    return 1 if failed else 0

if __name__ == '__main__':
    sys.exit(main())
