#!/usr/bin/env python3
"""Export one original audit query from the untouched successful Joint artifact."""
import base64, hashlib, json, os, pathlib, re, stat, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/original_audit_source_export'
BRANCH = 'research/41ada-profile-strengthened-original-audit-source-export'
WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-original-audit-source-export.yml'
REVIEW_STATUS = 'PASS_JOINT_ORIGINAL_AXIOM_QUERY_EXPORT_SOURCE'
ORIGINAL_RUN, ORIGINAL_JOB, ARTIFACT = 51787225792, 160100051574, 17849616904
ORIGINAL_SOURCE = 'f3f66717aae37141cee925df8de89749df0bca59'
ORIGINAL_PARENT = 'f6a39c450c8c74e6c35c8f40302ee1b3d56032bd'
ORIGINAL_BRANCH = 'research/41ada-profile-strengthened-witness-first-official-repair2'
ORIGINAL_WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-witness-first-official-repair2.yml'
ARTIFACT_NAME = 'p196-profile-strengthened-witness-first-official-repair2-51787225792-1'
SIZE, ORIGINAL_FILES = 12547862, 866
SHA = '4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736'
ORIGINAL_RECEIPT_SHA = '354c33df6c5ee4a516df06d19c28d1ee198472afdaf32770235bf5a9f20dbc08'
ORIGINAL_INVOCATION_SHA = 'c369a0d127992a1a973377c988c11cbaeb3471f30e878a276a0cb6448d74dec9'
QUERY_MEMBER = 'workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean'
QUERY_MAX_BYTES = 16384
HERE = pathlib.Path(__file__).resolve().parent
PREFIX = 'P196_JOINT_QUERY_EXPORT '
CHUNK = 3072
MAX_FILE = 4 * 1024**2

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
        'User-Agent': 'p196-joint-original-audit-source-readonly-export'}
    with urllib.request.urlopen(urllib.request.Request(API + path, headers=headers, method='GET'),
                                timeout=120) as response:
        raw = response.read(MAX_FILE + 1)
    need(len(raw) <= MAX_FILE, 'Provider metadata bound')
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
         'Only the independently reviewed first audit-source export')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'Exact owned checkout')
    current_sha, current_run = os.environ['GITHUB_SHA'], int(os.environ['GITHUB_RUN_ID'])
    need(re.fullmatch(r'[0-9a-f]{40}', current_sha) is not None, 'Current source identity')
    plan_raw, manifest_raw, review_raw = [
        (HERE / name).read_bytes() for name in ('plan.json', 'source_manifest.json', 'independent_review.json')]
    plan, manifest, review = map(strict_json, (plan_raw, manifest_raw, review_raw))
    script_raw, workflow_raw = pathlib.Path(__file__).read_bytes(), (workspace / WORKFLOW).read_bytes()
    identity = {'original_run': ORIGINAL_RUN, 'original_job': ORIGINAL_JOB, 'original_source': ORIGINAL_SOURCE,
        'original_artifact': ARTIFACT, 'original_artifact_bytes': SIZE, 'original_artifact_sha256': SHA,
        'original_file_count': ORIGINAL_FILES, 'selected_member': QUERY_MEMBER,
        'selected_member_limit': 1, 'maximum_query_bytes': QUERY_MAX_BYTES,
        'original_archive_download_limit': 1, 'central_directory_read_limit': 1,
        'previously_emitted_body_reads': 0, 'proof_calls': 0, 'git_write_calls': 0}
    pins = {'plan_sha256': sha(plan_raw), 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'manifest_sha256': sha(manifest_raw)}
    fields(plan, {**identity, 'schema': 'p196-joint-original-audit-query-export-plan-v1',
        'status': 'SOURCE_BOUND_AWAITING_INDEPENDENT_REVIEW_AND_ACTIVATION',
        'original_parent': ORIGINAL_PARENT, 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'automatic_retry': False,
        'original_receipt_sha256': ORIGINAL_RECEIPT_SHA,
        'original_invocation_sha256': ORIGINAL_INVOCATION_SHA}, 'Exact source plan')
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
    fields(dispatch, {**identity, **pins, 'mode': 'READ_ONLY_SINGLE_ORIGINAL_AXIOM_QUERY_EXPORT',
        'expected_parent': review['reviewed_commit'], 'independent_review_sha256': sha(review_raw)}, 'Dispatch')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_joint_original_audit_source_export'
    need(not out.exists() and not out.is_symlink(), 'No resumed or repeated export')
    out.mkdir()
    record = {'schema': 'p196-joint-original-audit-query-export-execution-v1', **identity,
        'status': 'STARTED_ONE_MISSING_ORIGINAL_QUERY_EXPORT', 'phase': 'PROVIDER_SOURCE_IDENTITY',
        'hosted_run': current_run, 'hosted_source': current_sha,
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
        record.update(phase='ONE_CENTRAL_DIRECTORY_READ', central_directory_reads=1)
        with zipfile.ZipFile(archive) as saved:
            infos = saved.infolist()
            need(len(infos) <= 2048 and len({x.filename for x in infos}) == len(infos), 'Unique bounded original directory')
            files = [x for x in infos if not x.is_dir()]
            need(len(files) == ORIGINAL_FILES and sum(x.file_size for x in files) <= 512 * 1024**2,
                 'Exact observed 866 original files and bounded metadata expansion')
            for info in infos:
                safe_name(info.filename[:-1] if info.is_dir() else info.filename)
                if not info.is_dir():
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                         not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                         0 <= info.file_size <= 64 * 1024**2, 'Regular bounded original entry')
            chosen = [x for x in files if x.filename == QUERY_MEMBER]
            need(len(chosen) == 1 and 0 < chosen[0].file_size <= QUERY_MAX_BYTES,
                 'Exactly the recorded original audit-query member')
            info = chosen[0]
            directory = {'schema': 'p196-joint-single-audit-query-directory-v1',
                'original_artifact': ARTIFACT, 'original_artifact_sha256': SHA,
                'original_directory_files': len(files), 'central_directory_reads': 1,
                'selected_member': {'path': info.filename, 'bytes': info.file_size,
                    'compressed_bytes': info.compress_size, 'crc32': info.CRC},
                'other_member_bodies_read': 0, 'previously_emitted_body_reads': 0,
                'full_original_materialization': False}
            directory_raw = (json.dumps(directory, indent=2) + '\n').encode()
            immutable(out / 'selected_directory_metadata.json', directory_raw)
            export_bytes(out, 'selected_directory_metadata.json', directory_raw,
                'ONE_ORIGINAL_DIRECTORY_READ_WITHOUT_OTHER_MEMBER_BODIES')
            record.update(phase='SINGLE_ORIGINAL_AXIOM_QUERY_BODY', selected_member_reads=1)
            raw = saved.read(info)
            need(len(raw) == info.file_size, 'Original query exact member length')
            immutable(out / 'selected' / 'AxiomAudit.lean', raw)
            record['exported_query'] = export_bytes(out, QUERY_MEMBER, raw,
                'EXACT_PREVIOUSLY_UNREAD_ORIGINAL_AXIOM_QUERY')
        record.update(status='PASS_SINGLE_ORIGINAL_AXIOM_QUERY_BYTE_EXPORT_ONLY',
            phase='COMPLETE_ORIGINAL_QUERY_BYTES_NO_PROOF_EXECUTION')
    except BaseException as error:
        failed = True
        record.update(status='INCOMPLETE_ORIGINAL_QUERY_EXPORT_NO_PROOF_INFERENCE',
            error_class=type(error).__name__,
            http_status=error.code if isinstance(error, urllib.error.HTTPError) else None)
    finally:
        raw_record = (json.dumps(record, indent=2) + '\n').encode()
        immutable(out / 'execution_receipt.json', raw_record)
        export_bytes(out, 'execution_receipt.json', raw_record, 'NEW_SINGLE_BODY_EXPORT_EXECUTION_ONLY')
        emit(out, {'type': 'EXPORT_END', 'status': record['status'], 'receipt_sha256': sha(raw_record),
            'original_artifact': ARTIFACT, 'original_artifact_sha256': SHA,
            'original_proof_acceptance_inferred': False, 'proof_calls': 0, 'git_write_calls': 0})
    return 1 if failed else 0

if __name__ == '__main__':
    sys.exit(main())
