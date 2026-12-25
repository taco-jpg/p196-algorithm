#!/usr/bin/env python3
"""Export one original Rank compile ZIP and three missing bodies using GET only; no proof invocation."""
import base64, hashlib, json, os, pathlib, re, stat, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
PACKAGE = 'reproduction/actual196_profile_rank_soundness_41ada/original_compile_byte_export'
BRANCH = 'research/41ada-profile-rank-soundness-original-compile-byte-export'
WORKFLOW = '.github/workflows/research-41ada-profile-rank-soundness-original-compile-byte-export.yml'
REVIEW_STATUS = 'PASS_RANK_ORIGINAL_COMPILE_BYTE_EXPORT_SOURCE'
RUN, JOB, ARTIFACT, SIZE, FILES = 51777327965, 160068396889, 17845905222, 1986805, 270
SOURCE = 'c46d2e4fabb67021b0a385d112df08f75a30d79b'
PARENT = '91cd6e7ef9b2cecb76e91e6196e913f8c6b59489'
SHA = '0620b474485c02356d4f4eca0718a79f1a724e8f40fef35eaa2ffc6ba8c6156e'
CARRIER_NAME = 'p196-profile-rank-soundness-first-compile-51777327965-1'
CARRIER_BRANCH = 'research/41ada-profile-rank-soundness-first-compile'
CARRIER_WORKFLOW = '.github/workflows/research-41ada-profile-rank-soundness-first-compile.yml'
HERE = pathlib.Path(__file__).resolve().parent
PREFIX = 'P196_RANK_COMPILE_EXPORT '
CHUNK = 3072
MAX_FILE = 4 * 1024**2
MAX_SELECTED = 8 * 1024**2
ROOT_STAGE = 'workspace/scratch/41adaf5a294f/profile_rank_soundness/first_compile/'
ORIGINAL_PACKAGE = 'reproduction/actual196_profile_rank_soundness_41ada/hosted_first_compile'
METADATA = ()
STAGES = ('hosted_first_compile/compiled_only_report.json',)
COMPILE_MEMBERS = ('source.lean.snapshot', 'module.olean')
COMPILE_ROOTS = ('tmp/p196_profile_rank_soundness_compile_staging/ProfileRankSoundness/attempt_0001/',)
TARGET_SOURCE = 'workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileRankSoundness.lean'
TARGET_OBJECT = TARGET_SOURCE[:-5] + '.olean'
SOURCE_SHA = '273cd6adcdad1ceb9dbf75d4834998d6422757011621a0e611b613490a6cb059'
OBJECT_SHA = 'df60ca48a7852a4ab5520d4792a1cc6886034a5dc302dc0578fb38321383166a'
OBJECT_BYTES = 92000
REPORT_SHA = '711deaaf97d659ae14f9f31f14241715c338494fc3ddc27af20a935693ea396d'
RECEIPT_SHA = '71cadbd6cd5c3aec1f2235024030fc869434591fe0261ca27038d963f94e3c66'
SKIP_SHA = '614cb4ac8e68badc44d97bf7bb4b07fb1baa75193966ea1fd97fa3d0a1d97ae0'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness'
SELECTED = (COMPILE_ROOTS[0] + 'source.lean.snapshot', COMPILE_ROOTS[0] + 'module.olean',
            ROOT_STAGE + 'hosted_first_compile/compiled_only_report.json')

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
        'User-Agent': 'p196-rank-original-compile-byte-export'}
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
    return name in SELECTED

def retained_references():
    skip_raw = (HERE / 'reference/already_exported_stdout.json').read_bytes()
    need(sha(skip_raw) == SKIP_SHA, 'Exact previous 17-body stdout custody')
    skip = strict_json(skip_raw)
    fields(skip, {'schema': 'p196-rank-already-exported-original-stdout-bodies-v1',
        'custody_commit': 'e3898460e2aa4ebb710c57f18671c28cd1b31ca7',
        'original_run': RUN, 'original_job': JOB, 'original_source': SOURCE,
        'count': 17, 'repeat_body_reads': 0, 'archive_metadata_check_only': True}, 'Prior custody')
    rows = skip['rows']
    need(type(rows) is list and len(rows) == 17 and len({r['member'] for r in rows}) == 17,
         'Exactly 17 unique prior exported bodies')
    for row in rows:
        safe_name(row['member'])
        need(row['original_path'] == '/' + row['member'] and
             type(row['bytes']) is int and row['bytes'] >= 0 and
             type(row['crc32']) is int and 0 <= row['crc32'] < 2**32 and
             type(row['sha256']) is str and re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None and
             type(row['git_blob']) is str and re.fullmatch('[0-9a-f]{40}', row['git_blob']) is not None,
             'Typed retained stdout row')
    need(not set(SELECTED).intersection(r['member'] for r in rows), 'No exported body is selected again')
    receipt_raw = (HERE / 'reference/original_compile_receipt.json').read_bytes()
    need(sha(receipt_raw) == RECEIPT_SHA, 'Exact original stdout compile receipt')
    receipt = strict_json(receipt_raw)
    fields(receipt, {'status': 'COMPILER_SUCCESS', 'returncode': 0, 'module': MODULE,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'official_replay': False, 'old_import_build': False, 'timeout_seconds': 60,
        'virtual_memory_limit_bytes': 8589934592, 'protected_inputs_unchanged': True}, 'Original compile receipt')
    need(type(receipt['protected_inputs_before']) is dict and len(receipt['protected_inputs_before']) == 820 and
         receipt['protected_inputs_before'] == receipt['protected_inputs_after'], 'Original 820 unchanged protections')
    inventory_raw = (HERE / 'reference/accepted_import_inventory.json').read_bytes()
    need(sha(inventory_raw) == '3517b0655d500bcf2d0b462a49cf8d6b2c849463d564bfbf9805bbeae66c8192', 'Exact accepted 79-import inventory')
    inventory = strict_json(inventory_raw)
    need(len(inventory['modules']) == 79 and len({r['module'] for r in inventory['modules']}) == 79,
         'Exact accepted imported module set')
    closure = {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']}
               for r in inventory['modules']}
    need(MODULE not in closure, 'Target is the sole additive module')
    closure[MODULE] = {'source': SOURCE_SHA, 'object': OBJECT_SHA}
    return rows, receipt, closure

def validate_selected_bytes(selected_raw, receipt, closure):
    need(set(selected_raw) == set(SELECTED), 'Exactly the three missing original bodies')
    snapshot, obj, report_raw = (selected_raw[name] for name in SELECTED)
    need(len(snapshot) == 4286 and sha(snapshot) == SOURCE_SHA, 'Exact original compiler source snapshot')
    need(len(obj) == OBJECT_BYTES and obj[:5] == b'olean' and sha(obj) == OBJECT_SHA,
         'Genuine original nonempty compiled object')
    need(sha(report_raw) == REPORT_SHA, 'Exact original compiled-only report from the job log')
    report = strict_json(report_raw)
    fields(report, {'schema': 'p196-profile-rank-soundness-hosted-compiled-only-v1',
        'status': 'COMPILED_ONLY_OFFICIAL_PENDING', 'source_commit': SOURCE, 'run_id': RUN, 'run_attempt': 1,
        'module': MODULE, 'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'compile_receipt_sha256': RECEIPT_SHA,
        'compile_started_sha256': '5b6fc1184a1872a51c471c866ef9dcacb5db08dc400888649f544a69416b791f',
        'compiler_log_sha256': '97615a45504fa75b0b3d46beb38e883a1ee9f994ba699c836313c588a52c1e0a',
        'source_snapshot_sha256': SOURCE_SHA,
        'harness_sha256': '2172cd8dda7e068f395c8b1ef7f454f4a74665635aa70d412061e08f79abc111',
        'hosted_plan_sha256': '8f0d22197f0cc6c56fdcaed609cefd950ced32353cf3eb518df3c4621c95cd28',
        'compile_helper_invocations': 1, 'new_target_compilations': 1, 'accepted_dependencies': 79,
        'complete_closure': closure, 'original_protected_paths': 819, 'actual_compile_protection_entries': 820,
        'old_inputs_unchanged': True, 'old_import_compiles': 0, 'old_proof_replays': 0,
        'official_replays': 0, 'fresh_imported_axiom_audits': 0, 'full_kernel_acceptance': False,
        'planned_official_endpoints': ["Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness.ranked_support_subset_reach","Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness.ranked_direct_rows_exact","Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness.ranked_quotient_rows_exact"],
        'original_source_boundary': 'SOURCE_ONLY_UNCOMPILED_RANK_SOUNDNESS_HISTORY_PRESERVED',
        'P196': 'UNRESOLVED'}, 'Original compiled-only report')
    need(receipt['compiler_log_sha256'] == report['compiler_log_sha256'] and
         receipt['harness_sha256'] == report['harness_sha256'], 'Receipt/report source chain')
    return {'status': 'EXACT_ORIGINAL_COMPILED_ONLY_BYTES_BOUND_OFFICIAL_PENDING',
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'report_sha256': REPORT_SHA, 'compile_receipt_sha256': RECEIPT_SHA,
        'accepted_imports': 79, 'closure': 80, 'prior_stdout_body_reads': 0,
        'original_compiler_status': 'COMPILER_SUCCESS', 'official_acceptance': False}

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
    fields(plan, {**identity, 'schema': 'p196-rank-original-compile-byte-export-plan-v1',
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
    fields(dispatch, {**identity, **source_pins, 'mode': 'READ_ONLY_ORIGINAL_RANK_COMPILE_BYTE_EXPORT',
        'expected_parent': review['reviewed_commit'], 'independent_review_sha256': sha(review_raw)}, 'Dispatch')
    skip_rows, compile_receipt, expected_closure = retained_references()
    fields(plan, {'selected_member_count_limit': 3, 'prior_stdout_bodies': 17,
        'prior_stdout_body_reads': 0, 'prior_stdout_inventory_sha256': SKIP_SHA,
        'original_compile_receipt_sha256': RECEIPT_SHA, 'original_object_sha256': OBJECT_SHA,
        'original_object_bytes': OBJECT_BYTES, 'original_report_sha256': REPORT_SHA}, 'Pinned missing-byte scope')
    need(SIZE <= MAX_FILE, 'Exact original ZIP fits the bounded stdout export')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_rank_original_compile_byte_export'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed export')
    out.mkdir()
    record = {'schema': 'p196-rank-original-compile-byte-export-execution-v1', **identity,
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
            'status': 'completed', 'conclusion': 'success', 'event': 'push',
            'head_branch': CARRIER_BRANCH, 'path': CARRIER_WORKFLOW}, 'Diagnostic run')
        need(providers['carrier_run']['repository']['full_name'] == REPO, 'Diagnostic repository')
        fields(providers['carrier_job'], {'id': JOB, 'run_id': RUN, 'run_attempt': 1, 'head_sha': SOURCE,
            'status': 'completed', 'conclusion': 'success'}, 'Diagnostic job')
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
            'EXACT_ORIGINAL_RANK_ARTIFACT_ZIP')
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
            entries = {x.filename: x for x in files}
            for prior in skip_rows:
                need(prior['member'] in entries, 'Previously exported body remains in the original archive')
                info = entries[prior['member']]
                need(info.file_size == prior['bytes'] and info.CRC == prior['crc32'],
                     'Prior exported body directory metadata differs')
            record['prior_stdout_bodies_metadata_checked'] = len(skip_rows)
            record['prior_stdout_body_reads'] = 0
            index = {'schema': 'p196-original-rank-compile-byte-directory-v1', 'carrier_artifact': ARTIFACT,
                'carrier_sha256': SHA, 'files': [{'path': x.filename, 'bytes': x.file_size,
                    'compressed_bytes': x.compress_size, 'crc32': x.CRC} for x in files],
                'selected_paths': [x.filename for x in files if selected(x.filename)],
                'prior_stdout_inventory_sha256': SKIP_SHA, 'prior_stdout_bodies_not_read': [r['member'] for r in skip_rows],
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
            need(len(chosen) == 3 and all(x.file_size <= MAX_FILE for x in chosen) and
                 sum(x.file_size for x in chosen) <= MAX_SELECTED, 'Bounded selected bytes')
            need(len(chosen) == 3 and {x.filename for x in chosen} == set(SELECTED),
                 'All three missing original bytes are present exactly once')
            need(not {x.filename for x in chosen}.intersection(r['member'] for r in skip_rows),
                 'No previous exported body can be decompressed again')
            record.update(phase='ORIGINAL_SELECTED_STAGE_BYTES', exported_files=[])
            selected_raw = {}
            for info in sorted(chosen, key=lambda x: x.filename):
                need(not info.filename.endswith('.zip'), 'Nested ZIPs are never selected')
                raw = carrier.read(info)
                record['selected_member_reads'] += 1
                need(len(raw) == info.file_size, 'Selected member length')
                selected_raw[info.filename] = raw
                immutable(out / 'selected' / info.filename, raw)
                record['exported_files'].append(export_bytes(out, info.filename, raw, 'EXACT_ORIGINAL_RANK_STAGE_MEMBER'))
        record['compiled_only_byte_binding'] = validate_selected_bytes(selected_raw, compile_receipt, expected_closure)
        record.update(status='PASS_ORIGINAL_RANK_COMPILE_BYTE_EXPORT_ONLY', phase='COMPLETE_ORIGINAL_BYTE_BINDING_OFFICIAL_PENDING')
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
