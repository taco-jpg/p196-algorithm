#!/usr/bin/env python3
"""Export one original depth diagnostic artifact using GET only; never infer a compiler verdict."""
import base64, hashlib, json, os, pathlib, re, stat, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
PACKAGE = 'reproduction/actual196_profile_reach_depth_41ada/original_diagnostic_readonly_export'
BRANCH = 'research/41ada-profile-reach-depth-original-diagnostic-readonly-export'
WORKFLOW = '.github/workflows/research-41ada-profile-reach-depth-original-diagnostic-readonly-export.yml'
REVIEW_STATUS = 'PASS_DEPTH_ORIGINAL_DIAGNOSTIC_READONLY_EXPORT_SOURCE'
RUN, JOB, ARTIFACT, SIZE, FILES = 51773701420, 160056905254, 17844435224, 2221269, 377
SOURCE = '998984c58a96bb4054c690c2764a2142ae81b279'
PARENT = 'f6801e7d61ea10ea9e98d841daa9dce2ce6ef84d'
SHA = 'a1b41b4d0a8b6de1573685fc419f5a4357b52e8e314be75897afe30153517ad8'
CARRIER_NAME = 'p196-profile-reach-depth-first-compile-51773701420-1'
CARRIER_BRANCH = 'research/41ada-profile-reach-depth-first-compile'
CARRIER_WORKFLOW = '.github/workflows/research-41ada-profile-reach-depth-first-compile.yml'
HERE = pathlib.Path(__file__).resolve().parent
PREFIX = 'P196_DEPTH_DIAGNOSTIC_EXPORT '
CHUNK = 3072
MAX_FILE = 4 * 1024**2
MAX_SELECTED = 8 * 1024**2
ROOT_STAGE = 'workspace/scratch/41adaf5a294f/profile_reach_depth/first_compile/'
ORIGINAL_PACKAGE = 'reproduction/actual196_profile_reach_depth_41ada/hosted_first_compile'
METADATA = ()
STAGES = ('hosted_first_compile/started.json', 'hosted_first_compile/restored_inputs.json',
    'hosted_first_compile/restoration_driver.log', 'hosted_first_compile/compile_invocation.json',
    'hosted_first_compile/compile_helper.log', 'hosted_first_compile/new_source_installation.log',
    'hosted_first_compile/compiled_only_report.json', 'first_compile_installation.json',
    'hosted_runtime/NATIVE_RUNTIME_READY.json', 'hosted_runtime/NATIVE_RUNTIME_FAILED.json')
COMPILE_MEMBERS = ('started.json', 'source.lean.snapshot', 'compiler.log',
    'receipt.json', 'mirrors.json', 'module.olean')
COMPILE_ROOTS = ('tmp/p196_profile_reach_depth_compile_staging/ProfileReachDepth/attempt_0001/',
    ROOT_STAGE + 'compile_history/ProfileReachDepth/attempt_0001/')
TARGET_SOURCE = 'workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachDepth.lean'
TARGET_OBJECT = TARGET_SOURCE[:-5] + '.olean'
SOURCE_SHA = '0ac8ac64bffb532834d3ddc44917fe1663a50f77cd691d977283655f6ebc5bbb'
CHECKOUTS = (ORIGINAL_PACKAGE + '/execution_evidence/',
    'home/runner/work/p196-algorithm/p196-algorithm/' + ORIGINAL_PACKAGE + '/execution_evidence/')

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
    pin = {'label': label, 'bytes': len(raw), 'sha256': sha(raw), 'origin': origin,
           'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
    count = (len(raw) + CHUNK - 1) // CHUNK
    emit(out, {'type': 'FILE_BEGIN', **pin, 'chunks': count})
    for index in range(count):
        chunk = raw[index * CHUNK:(index + 1) * CHUNK]
        emit(out, {'type': 'FILE_CHUNK', 'label': label, 'index': index,
            'bytes': len(chunk), 'sha256': sha(chunk),
            'base64': base64.b64encode(chunk).decode('ascii')})
    emit(out, {'type': 'FILE_END', **pin, 'chunks': count})
    return pin

def get_json(path):
    need(path.startswith('/') and '://' not in path, 'Fixed repository API')
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28',
        'User-Agent': 'p196-depth-original-diagnostic-readonly-export'}
    with urllib.request.urlopen(urllib.request.Request(API + path, headers=headers, method='GET'),
                                timeout=120) as response:
        raw = response.read(MAX_FILE + 1)
    need(len(raw) <= MAX_FILE, 'Provider metadata bound')
    return raw, strict_json(raw)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def download_carrier(path):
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

def selected(name):
    if name in (TARGET_SOURCE, TARGET_OBJECT) or name in {ROOT_STAGE + entry for entry in STAGES}:
        return True
    if name in {prefix + entry for prefix in COMPILE_ROOTS for entry in COMPILE_MEMBERS}:
        return True
    hosted_prefix = ROOT_STAGE + 'hosted_first_compile/'
    if name.startswith(hosted_prefix) and '/' not in name[len(hosted_prefix):] and \
            name.endswith(('.json', '.log')):
        return True
    return any(name.startswith(prefix) and '/' not in name[len(prefix):] and
               name.endswith(('.json', '.log')) for prefix in CHECKOUTS)

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Non-optimized Python')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPO and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
         'Only the reviewed first carrier-export activation')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'Exact owned source checkout')
    current_sha, current_run = os.environ['GITHUB_SHA'], int(os.environ['GITHUB_RUN_ID'])
    need(re.fullmatch(r'[0-9a-f]{40}', current_sha) is not None, 'Current source identity')
    plan_raw, manifest_raw, review_raw = [
        (HERE / name).read_bytes() for name in ('plan.json', 'source_manifest.json', 'independent_review.json')]
    plan, manifest, review = map(strict_json, (plan_raw, manifest_raw, review_raw))
    script_raw, workflow_raw = pathlib.Path(__file__).read_bytes(), (workspace / WORKFLOW).read_bytes()
    identity = {'carrier_run': RUN, 'carrier_job': JOB, 'carrier_source': SOURCE,
        'carrier_artifact': ARTIFACT, 'carrier_bytes': SIZE, 'carrier_sha256': SHA, 'carrier_files': FILES,
        'nested_original_archive_scans': 0, 'original_artifact_download_limit': 1, 'proof_calls': 0, 'git_write_calls': 0}
    source_pins = {'plan_sha256': sha(plan_raw), 'script_sha256': sha(script_raw),
        'workflow_sha256': sha(workflow_raw), 'manifest_sha256': sha(manifest_raw)}
    fields(plan, {**identity, 'schema': 'p196-depth-original-diagnostic-export-plan-v1',
        'status': 'SOURCE_BOUND_AWAITING_INDEPENDENT_REVIEW_AND_ACTIVATION', 'carrier_parent': PARENT,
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
    fields(dispatch, {**identity, **source_pins, 'mode': 'READ_ONLY_ORIGINAL_DEPTH_DIAGNOSTIC_EXPORT',
        'expected_parent': review['reviewed_commit'], 'independent_review_sha256': sha(review_raw)}, 'Dispatch')
    need(SIZE <= MAX_FILE, 'Exact original ZIP fits the bounded stdout export')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_depth_original_diagnostic_readonly_export'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed export')
    out.mkdir()
    record = {'schema': 'p196-depth-original-diagnostic-export-execution-v1', **identity,
        'status': 'STARTED_NO_PROOF_ACCEPTANCE', 'phase': 'PROVIDER_IDENTITY',
        'hosted_run': current_run, 'hosted_source': current_sha, 'carrier_downloads': 0,
        'carrier_directory_reads': 0, 'selected_member_reads': 0, 'compiler_calls': 0, 'checker_calls': 0,
        'reader_reruns': 0, 'control_calls': 0, 'original_stage_status': 'NOT_INTERPRETED',
        'original_proof_acceptance': False, 'original_compiler_status': None,
        'library_transfer_status': 'PENDING_NO_TRANSFER_ATTEMPT',
        'automatic_retry': False, 'P196': 'UNRESOLVED'}
    failed = False
    try:
        providers = {}
        for label, path in (
            ('export_source_commit', '/git/commits/' + current_sha),
            ('export_source_runs', '/actions/runs?head_sha=' + current_sha + '&per_page=100'),
            ('carrier_run', '/actions/runs/' + str(RUN)), ('carrier_job', '/actions/jobs/' + str(JOB)),
            ('carrier_artifact', '/actions/artifacts/' + str(ARTIFACT)), ('carrier_source_commit', '/git/commits/' + SOURCE)):
            raw, value = get_json(path)
            providers[label] = value
            immutable(out / 'provider' / (label + '.json'), raw)
            export_bytes(out, 'provider/' + label + '.json', raw, 'CURRENT_READ_ONLY_PROVIDER_RESPONSE')
        current = providers['export_source_commit']
        need(current['sha'] == current_sha and [p['sha'] for p in current['parents']] == [review['reviewed_commit']],
             'Reviewed single-parent child')
        listing = providers['export_source_runs']
        matches = [r for r in listing['workflow_runs'] if r['head_sha'] == current_sha and r['path'] == WORKFLOW]
        need(listing['total_count'] < 100 and len(matches) == 1 and matches[0]['id'] == current_run,
             'Exactly the first exporter run for this source')
        fields(providers['carrier_run'], {'id': RUN, 'run_attempt': 1, 'head_sha': SOURCE,
            'status': 'completed', 'conclusion': 'failure', 'event': 'push',
            'head_branch': CARRIER_BRANCH, 'path': CARRIER_WORKFLOW}, 'Diagnostic run')
        need(providers['carrier_run']['repository']['full_name'] == REPO, 'Diagnostic repository')
        fields(providers['carrier_job'], {'id': JOB, 'run_id': RUN, 'run_attempt': 1, 'head_sha': SOURCE,
            'status': 'completed', 'conclusion': 'failure'}, 'Diagnostic job')
        fields(providers['carrier_artifact'], {'id': ARTIFACT, 'name': CARRIER_NAME,
            'size_in_bytes': SIZE, 'digest': 'sha256:' + SHA, 'expired': False}, 'Diagnostic artifact')
        fields(providers['carrier_artifact']['workflow_run'],
            {'id': RUN, 'head_sha': SOURCE, 'head_branch': CARRIER_BRANCH}, 'Carrier provenance')
        source = providers['carrier_source_commit']
        need(source['sha'] == SOURCE and [p['sha'] for p in source['parents']] == [PARENT], 'Diagnostic parent')
        record.update(phase='SINGLE_SAVED_CARRIER_DOWNLOAD', carrier_downloads=1)
        immutable(out / 'download_started.json', (json.dumps(record, indent=2) + '\n').encode())
        archive = out / 'original_artifact.zip'
        download_carrier(archive)
        original_zip = archive.read_bytes()
        need(len(original_zip) == SIZE and sha(original_zip) == SHA, 'Exact original ZIP custody')
        record['original_archive_export'] = export_bytes(out, 'original_artifact.zip', original_zip,
            'EXACT_ORIGINAL_DEPTH_ARTIFACT_ZIP')
        del original_zip
        record.update(phase='SINGLE_OUTER_CARRIER_DIRECTORY', carrier_directory_reads=1)
        # One original directory read. Only selected stage members are decompressed, once each.
        with zipfile.ZipFile(archive) as carrier:
            infos = carrier.infolist()
            need(len(infos) <= 512 and len({x.filename for x in infos}) == len(infos), 'Unique bounded directory')
            files = [x for x in infos if not x.is_dir()]
            need(len(files) == FILES and sum(x.file_size for x in files) <= 64 * 1024**2,
                 'Exact carrier file count and bounded expansion')
            for info in infos:
                safe_name(info.filename[:-1] if info.is_dir() else info.filename)
                if info.is_dir():
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFDIR), 'Regular directory only')
                if not info.is_dir():
                    need(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                         not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                         0 <= info.file_size <= 4 * 1024**2, 'Regular bounded unencrypted carrier entry')
            names = {x.filename for x in files}
            index = {'schema': 'p196-original-depth-diagnostic-directory-v1', 'carrier_artifact': ARTIFACT,
                'carrier_sha256': SHA, 'files': [{'path': x.filename, 'bytes': x.file_size,
                    'compressed_bytes': x.compress_size, 'crc32': x.CRC} for x in files],
                'selected_paths': [x.filename for x in files if selected(x.filename)],
                'missing_metadata_in_this_carrier': [x for x in METADATA if x not in names],
                'missing_stage_paths_in_this_carrier': [ROOT_STAGE + x for x in STAGES if ROOT_STAGE + x not in names],
                'missing_members_are_absent_from_this_exact_original_archive': True,
                'nested_original_archive_reads': 0, 'original_stage_status': 'NOT_INTERPRETED',
                 'missing_compile_members': [prefix + entry for prefix in COMPILE_ROOTS
                     for entry in COMPILE_MEMBERS if prefix + entry not in names],
                 'complete_original_zip_sha256': SHA}
            raw_index = (json.dumps(index, indent=2) + '\n').encode()
            immutable(out / 'carrier_directory.json', raw_index)
            export_bytes(out, 'carrier_directory.json', raw_index, 'OUTER_CARRIER_DIRECTORY_ONLY')
            chosen = [x for x in files if selected(x.filename)]
            need(len(chosen) <= 64 and all(x.file_size <= MAX_FILE for x in chosen) and
                 sum(x.file_size for x in chosen) <= MAX_SELECTED, 'Bounded selected bytes')
            need(any(prefix + 'failure.json' in {x.filename for x in chosen} for prefix in CHECKOUTS),
                 'The original coordinator failure record must be retained')
            record.update(phase='ORIGINAL_SELECTED_STAGE_BYTES', exported_files=[])
            for info in sorted(chosen, key=lambda x: x.filename):
                need(not info.filename.endswith('.zip'), 'Nested ZIPs are never selected')
                raw = carrier.read(info)
                record['selected_member_reads'] += 1
                need(len(raw) == info.file_size, 'Selected member length')
                if info.filename == TARGET_SOURCE or info.filename in {
                        prefix + 'source.lean.snapshot' for prefix in COMPILE_ROOTS}:
                    need(len(raw) == 16330 and sha(raw) == SOURCE_SHA, 'Exact frozen depth source')
                immutable(out / 'selected' / info.filename, raw)
                record['exported_files'].append(export_bytes(out, info.filename, raw, 'EXACT_ORIGINAL_DEPTH_STAGE_MEMBER'))
        record.update(status='PASS_ORIGINAL_DEPTH_DIAGNOSTIC_BYTE_EXPORT_ONLY', phase='COMPLETE_NO_STAGE_INTERPRETATION')
    except BaseException as error:
        failed = True
        record.update(status='INCOMPLETE_CARRIER_EXPORT_NO_PROOF_INFERENCE', error_class=type(error).__name__,
            http_status=error.code if isinstance(error, urllib.error.HTTPError) else None)
    finally:
        raw_record = (json.dumps(record, indent=2) + '\n').encode()
        immutable(out / 'execution_receipt.json', raw_record)
        export_bytes(out, 'execution_receipt.json', raw_record, 'NEW_EXPORT_EXECUTION_ONLY')
        emit(out, {'type': 'EXPORT_END', 'status': record['status'], 'receipt_sha256': sha(raw_record),
            'carrier_artifact': ARTIFACT, 'original_proof_acceptance': False,
            'original_stage_status': 'NOT_INTERPRETED', 'proof_calls': 0, 'git_write_calls': 0})
    return 1 if failed else 0

if __name__ == '__main__':
    sys.exit(main())
