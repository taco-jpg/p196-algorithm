#!/usr/bin/env python3
"""Preserve one failed original official artifact; no proof or success inference."""
import base64, hashlib, json, os, pathlib, re, stat, sys, urllib.error, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
# Bind only after the original official execution and artifact have been observed.
RUN = 51768643337
JOB = 160040470009
ARTIFACT = 17842275891
SOURCE = '0802a01070f602e902d642e31708b7cdfbe6c6d2'
SIZE = 2606002
SHA = '420b3f42870694a55f680c8156fe8488eb7ef04c1e29efee1be4fcd53d2796b7'
REPORT_SHA = None
MEMBER_COUNT = 301
OFFICIAL_PARENT = '633bbde21d40f39f45595e046a9a09f1b2a8e186'
OFFICIAL_REVIEW_SHA = 'b04379253961b860565015e367e23f330ef4ded3a33f393887a1f5a569189077'
OFFICIAL_DISPATCH_SHA = '8eeacc6bcb1f3b0970ad0398594e02478e5e0692083faa72fec121661a0da1fa'
SOURCE_SHA = '470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca'
OBJECT_SHA = 'de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e'
OBJECT_BYTES = 203512
HOSTED_PLAN_SHA = 'fea1398af4d1b7c0abad15e587561e16585525d305f3d1250fbba87e3c57ae89'
OFFICIAL_PLAN_SHA = 'f8e3dc320d128e949a86161fe545491216714881e360ae188a2261264585e502'
WRAPPER_SHA = '60e6e7262d7503842c32a3f7ece48b0c00864f915806c7a94a75cf7e5e8cebbf'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
COMPILE_RECEIPT_SHA = 'd44ff77e94628a1f81ee22352cbe04dbbd2f7aaedbc87dc7c29891af0336cc7b'
COMPILED_REPORT_SHA = '6a122a48163ca76a5ab0c94f3efa6a7ce67fbdf4dc7650421f9a5b1c13def5ad'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness'
ROOT = '/workspace/scratch/41adaf5a294f'
CHECKOUT_ROOT = 'home/runner/work/p196-algorithm/p196-algorithm'
ORIGINAL_PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/hosted_first_official'
ORIGINAL_BRANCH = 'research/41ada-profile-strengthened-witness-first-official'
ORIGINAL_WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-witness-first-official.yml'
HERE = pathlib.Path(__file__).resolve().parent
PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/original_official_failure_intake'
WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-original-official-failure-intake.yml'
BRANCH = 'research/41ada-profile-strengthened-original-official-failure-intake'
REVIEW_STATUS = 'PASS_PROFILE_STRENGTHENED_WITNESS_ORIGINAL_OFFICIAL_DIAGNOSTIC_REVIEW'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def request(path, body=None):
    need(path.startswith('/') and '://' not in path, 'Only the fixed repository API is allowed')
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28',
               'User-Agent': 'p196-original-artifact-diagnostic'}
    raw = None if body is None else json.dumps(body).encode()
    if raw is not None:
        headers['Content-Type'] = 'application/json'
    with urllib.request.urlopen(urllib.request.Request(API + path, data=raw, headers=headers), timeout=120) as response:
        return json.load(response)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def blob(raw):
    result = request('/git/blobs', {'content': base64.b64encode(raw).decode('ascii'), 'encoding': 'base64'})
    expected = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    need(result.get('sha') == expected, 'Published Git blob differs')
    return expected

def file_pin(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size,
                'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    return file_pin(path)

def dump(path, value):
    return immutable(path, (json.dumps(value, indent=2) + '\n').encode())

def download_original(path):
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(urllib.request.Request(
            API + '/actions/artifacts/' + str(ARTIFACT) + '/zip', headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), 'Expected artifact redirect')
        location = error.headers.get('Location', '')
        need(location.startswith('https://'), 'Artifact redirect must use HTTPS')
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=120)
    partial = path.with_suffix(path.suffix + '.partial')
    value, count = hashlib.sha256(), 0
    with response, partial.open('xb') as stream:
        while True:
            block = response.read(min(1024**2, SIZE + 1 - count))
            if not block:
                break
            stream.write(block); value.update(block); count += len(block)
            need(count <= SIZE, 'Original artifact exceeds its exact size')
        stream.flush(); os.fsync(stream.fileno())
    need(count == SIZE and value.hexdigest() == SHA, 'Original artifact bytes differ')
    partial.rename(path)
    return file_pin(path)

def publish_small(path):
    raw = path.read_bytes()
    need(len(raw) <= 4 * 1024**2, 'Metadata publication bound')
    return {'file': path.name, **file_pin(path), 'git_blob': blob(raw)}

def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'Duplicate JSON field')
            result[key] = value
        return result
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

def bounded_member_name(name):
    path = pathlib.PurePosixPath(name)
    need(type(name) is str and name and not path.is_absolute() and
         '\\' not in name and '\0' not in name and
         all(part not in ('', '.', '..') for part in name.split('/')) and
         not any(ord(c) < 32 for c in name) and path.as_posix() == name,
         'Original ZIP has a noncanonical member name')
    return path

def archive_members(archive, out, publication_cache):
    members, inventory = {}, []
    with zipfile.ZipFile(archive) as saved:
        infos = saved.infolist()
        need(len(infos) <= 4096 and len({x.filename for x in infos}) == len(infos),
             'Bounded unique original ZIP entries')
        files = [x for x in infos if not x.is_dir()]
        need(len(files) == MEMBER_COUNT, 'Exact observed original uploaded-file count')
        need(sum(x.file_size for x in files) <= 128 * 1024**2, 'Expanded original ZIP bound')
        for info in infos:
            if info.is_dir():
                bounded_member_name(info.filename[:-1])
                continue
            relative = bounded_member_name(info.filename)
            mode = info.external_attr >> 16
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG) and not info.flag_bits & 1 and
                 info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                 0 <= info.file_size <= 16 * 1024**2, 'Regular bounded unencrypted original file')
            raw = saved.read(info)  # CRC verification occurs once for each original member.
            need(len(raw) == info.file_size, 'Original member length differs')
            pin = immutable(out / 'original_members' / relative, raw)
            key = (pin['bytes'], pin['sha256'])
            if key not in publication_cache:
                publication_cache[key] = blob(raw)
            row = {'path': relative.as_posix(), **pin, 'crc32': info.CRC,
                   'git_blob': publication_cache[key]}
            members[relative.as_posix()] = raw
            inventory.append(row)
    dump(out / 'original_member_inventory.json', {
        'schema': 'p196-joint-original-official-artifact-inventory-v1',
        'original_artifact': ARTIFACT, 'original_archive_sha256': SHA,
        'member_count': len(inventory), 'files': inventory})
    return members, inventory

def require_fields(value, expected, label):
    need(type(value) is dict, label + ' is not a JSON object')
    for key, required in expected.items():
        need(key in value and canonical(value[key]) == canonical(required),
             label + ' differs at ' + key)

def unique_checkout_member(members, relative):
    path = ORIGINAL_PACKAGE + '/' + bounded_member_name(relative).as_posix()
    candidates = (path, CHECKOUT_ROOT + '/' + path)
    matches = [name for name in candidates if name in members]
    need(len(matches) == 1, 'Exactly one anchored current checkout member: ' + relative)
    return matches[0]

def actual_stage_inventory(inventory):
    suffix = '/profile_strengthened_witness/first_compile/official_gate/'
    return [row for row in inventory if suffix in '/' + row['path'] and
            ('/transport_kernel_verification/' in row['path'] or '/invocations/' in row['path'])]

def collect_original_diagnostic(members, inventory, references):
    root = ROOT.lstrip('/')
    state = root + '/profile_strengthened_witness/first_compile/hosted_first_official/'
    gate = root + '/profile_strengthened_witness/first_compile/official_gate/'
    indexed = {entry['path']: entry for entry in inventory}
    observed = []
    pinned = []
    # These are source/data byte comparisons only. Missing runtime files remain missing.
    expectations = {
        'plan.json': ('reference/hosted_plan.json', HOSTED_PLAN_SHA),
        'run_first_official.py': ('reference/run_first_official.py.txt', None),
        'source_manifest.json': ('reference/hosted_source_manifest.json', None),
        'requirements.json': ('reference/requirements.json', None),
        'dispatch.json': ('reference/official_dispatch.json', OFFICIAL_DISPATCH_SHA),
        'independent_hosted_review.json': ('reference/official_execution_review.json', OFFICIAL_REVIEW_SHA)}
    for relative, (reference, expected) in expectations.items():
        path = unique_checkout_member(members, relative)
        raw = members[path]
        need(raw == references[reference] and (expected is None or digest(raw) == expected),
             'The original failed checkout differs from its exact source: ' + relative)
        pinned.append(indexed[path])
    original_dispatch = strict_json(references['reference/official_dispatch.json'])
    original_review = strict_json(references['reference/official_execution_review.json'])
    require_fields(original_dispatch, {'schema': 'p196-profile-strengthened-witness-hosted-first-official-dispatch-v1',
        'mode': 'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_ONLY', 'expected_parent': OFFICIAL_PARENT,
        'independent_review_sha256': OFFICIAL_REVIEW_SHA, 'hosted_plan_sha256': HOSTED_PLAN_SHA,
        'plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
        'helper_sha256': HELPER_SHA, 'object_sha256': OBJECT_SHA,
        'compile_receipt_sha256': COMPILE_RECEIPT_SHA}, 'Original failed-attempt dispatch')
    require_fields(original_review, {'status': 'PASS_PROFILE_STRENGTHENED_WITNESS_FIRST_REPLAY_SOURCE_REVIEW',
        'hosted_status': 'PASS_PROFILE_STRENGTHENED_WITNESS_HOSTED_FIRST_OFFICIAL_PACKET',
        'reviewed_commit': OFFICIAL_PARENT, 'module': MODULE, 'accepted_dependencies': 82,
        'protected_paths': 1556, 'original_protected_paths': 1253, 'hosted_plan_sha256': HOSTED_PLAN_SHA,
        'plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
        'helper_sha256': HELPER_SHA, 'source_recompiles': 0, 'old_import_compiles': 0,
        'old_proof_replays': 0}, 'Existing original execution review')
    known = {
        state + 'official_execution_report.json',
        state + 'official_invocation_started.json',
        state + 'started.json',
        state + 'restored_inputs.json',
        state + 'restoration_driver.log',
        state + 'actual_plan_freeze.log',
        state + 'official_wrapper.log',
        gate + 'plan.json',
        gate + 'freeze_receipt.json',
        gate + 'invocations/ProfileStrengthenedWitness.json',
        gate + 'transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/receipt.json',
        gate + 'transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/official_kernel_replay.log',
        gate + 'transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/imported_axiom_audit.log'}
    checkout_evidence = ORIGINAL_PACKAGE + '/execution_evidence/'
    relevant = [name for name in members if
        name.startswith(state) or
        (name.startswith(gate) and ('/invocations/' in name or '/transport_kernel_verification/' in name or
                                   name.endswith('/freeze_receipt.json'))) or
        checkout_evidence in name]
    scalar_keys = ('schema', 'status', 'phase', 'module', 'source_commit', 'run_id', 'run_attempt',
                   'error_class', 'error_type', 'error', 'target_source_compilations',
                   'metadata_freezer_invocations', 'official_wrapper_invocations',
                   'compiler_calls', 'checker_calls', 'official_replays', 'source_recompile',
                   'source_recompiles', 'old_import_compiles', 'old_proof_replays', 'p196_compilations', 'p196_replays',
                   'object_sha256', 'object_bytes', 'official_receipt_sha256', 'invocation_sha256')
    for path in sorted(relevant):
        row = {'original_payload': indexed[path], 'interpretation': 'OBSERVED_BYTES_ONLY'}
        raw = members[path]
        if path.endswith('.json'):
            try:
                value = strict_json(raw)
                if type(value) is dict:
                    row['observed_scalar_fields'] = {
                        key: value[key] for key in scalar_keys if key in value and
                        type(value[key]) in (str, int, float, bool, type(None))}
                    if type(value.get('steps')) is list:
                        row['observed_steps'] = [
                            {key: step[key] for key in
                             ('stage', 'command', 'returncode', 'seconds', 'log_sha256') if key in step}
                            for step in value['steps'] if type(step) is dict]
                    for key in ('protected_before', 'protected_after', 'before', 'after'):
                        if type(value.get(key)) is dict:
                            row[key + '_entry_count'] = len(value[key])
                            row[key + '_canonical_sha256'] = digest(canonical(value[key]).encode('utf-8'))
                else:
                    row['json_top_level_type'] = type(value).__name__
            except Exception as error:
                row['json_read_error'] = {'class': type(error).__name__, 'message': str(error)}
        elif path.endswith('.log'):
            row['utf8_tail_of_original_log'] = raw[-16384:].decode('utf-8', errors='replace')
            row['tail_truncated'] = len(raw) > 16384
        observed.append(row)
    optional_pins = [
        (root + '/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileStrengthenedWitness.lean', SOURCE_SHA, 4829),
        (root + '/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileStrengthenedWitness.olean', OBJECT_SHA, OBJECT_BYTES),
        (root + '/profile_strengthened_witness/first_compile/compile_history/ProfileStrengthenedWitness/attempt_0001/receipt.json', COMPILE_RECEIPT_SHA, 551484),
        (gate + 'plan.json', OFFICIAL_PLAN_SHA, 429573),
        (gate + 'run_first_replay.py', WRAPPER_SHA, 28302),
        (gate + 'replay_owned_module.py', HELPER_SHA, 7552)]
    byte_observations = []
    for path, expected, size in optional_pins:
        item = {'path': path, 'present': path in members, 'expected_sha256': expected, 'expected_bytes': size}
        if path in members:
            raw = members[path]
            item.update(original_payload=indexed[path], exact_bytes_match=(digest(raw) == expected and len(raw) == size))
        byte_observations.append(item)
    return {'schema': 'p196-profile-strengthened-original-official-failure-diagnostic-v1',
        'status': 'PASS_ORIGINAL_FAILED_OFFICIAL_ARTIFACT_PRESERVATION_ONLY',
        'original_run': RUN, 'original_job': JOB, 'original_source': SOURCE,
        'original_source_parent': OFFICIAL_PARENT, 'original_artifact': ARTIFACT,
        'original_archive_sha256': SHA, 'original_archive_bytes': SIZE,
        'original_member_count': len(inventory), 'all_original_members_retained': True,
        'exact_original_checkout_bindings': pinned,
        'known_runtime_file_presence': {path: path in members for path in sorted(known)},
        'known_original_byte_observations': byte_observations, 'original_stage_evidence': observed,
        'official_helper_dispatch': 'NOT_INFERRED_FROM_PROVIDER_STATUS_REQUIRES_ORIGINAL_STAGE_REVIEW',
        'official_acceptance': False, 'new_proof_execution': False,
        'expected_relative_plan_entries': 1537, 'expected_absolute_import_entries': 164,
        'expected_complete_protection_entries': 1701,
        'actual_complete_protection_validation_performed': False,
        'reader_archive_scans': 1, 'reader_compiler_calls': 0, 'reader_checker_calls': 0,
        'reader_proof_replays': 0, 'reader_control_calls': 0, 'reader_solver_calls': 0,
        'reader_runtime_restorations': 0, 'reader_native_queries': 0,
        'P196': 'UNRESOLVED'}

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Metadata validation must remain enabled')
    # An unbound source packet refuses before any provider call or evidence output.
    need(all(type(value) is int and value > 0 for value in (RUN, JOB, ARTIFACT, SIZE, MEMBER_COUNT)) and
         SIZE <= 64 * 1024**2 and MEMBER_COUNT <= 4096 and
         type(SOURCE) is str and re.fullmatch(r'[0-9a-f]{40}', SOURCE) is not None and
         type(OFFICIAL_PARENT) is str and re.fullmatch(r'[0-9a-f]{40}', OFFICIAL_PARENT) is not None and
         all(type(value) is str and re.fullmatch(r'[0-9a-f]{64}', value) is not None
             for value in (SHA, OFFICIAL_REVIEW_SHA, OFFICIAL_DISPATCH_SHA)),
         'Actual original official run/artifact/dispatch identities remain UNBOUND')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_REPOSITORY') == REPO and os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
         'Only the reviewed sole original-official metadata reader')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'The exact owned source checkout is required')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_profile_strengthened_original_official_failure_intake'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed original official intake')
    out.mkdir()
    record = {'schema': 'p196-profile-strengthened-original-official-failure-intake-v1',
        'status': 'STARTED_NO_ACCEPTANCE', 'original_run': RUN, 'original_job': JOB,
        'original_source': SOURCE, 'original_artifact': ARTIFACT, 'artifact_bytes': SIZE,
        'artifact_sha256': SHA, 'observed_expected_member_count': MEMBER_COUNT,
        'hosted_run': int(os.environ['GITHUB_RUN_ID']), 'hosted_source': os.environ['GITHUB_SHA'],
        'archive_downloads': 0, 'archive_scans': 0, 'compiler_calls': 0, 'checker_calls': 0,
        'proof_replays': 0, 'runtime_restorations': 0, 'control_calls': 0, 'solver_calls': 0,
        'native_queries': 0, 'new_proof_execution': False, 'original_official_evidence_validated': False,
        'automatic_retry': False, 'P196': 'UNRESOLVED'}
    failed = None
    publication_cache = {}
    try:
        plan_raw = (HERE / 'plan.json').read_bytes()
        plan = strict_json(plan_raw)
        need(plan['status'] == 'BOUND_FAILED_ORIGINAL_OFFICIAL_ARTIFACT_PENDING_SINGLE_DIAGNOSTIC',
             'Only independently reviewed actual original-artifact bindings may execute')
        review = strict_json((HERE / 'independent_review.json').read_bytes())
        require_fields(review, {'status': REVIEW_STATUS, 'plan_sha256': digest(plan_raw),
            'reader_sha256': file_pin(pathlib.Path(__file__))['sha256'],
            'workflow_sha256': plan['workflow_sha256'], 'original_run': RUN,
            'original_job': JOB, 'original_source': SOURCE, 'original_artifact': ARTIFACT,
            'artifact_bytes': SIZE, 'artifact_sha256': SHA, 'original_member_count': MEMBER_COUNT,
            'official_execution_report_sha256': REPORT_SHA, 'object_sha256': OBJECT_SHA,
            'official_plan_sha256': OFFICIAL_PLAN_SHA, 'expected_protection_entries': 1701,
            'module_count': 1, 'endpoint_count': 1, 'reader_proof_calls': 0},
            'Exact independent actual-binding review')
        need(type(review['reviewed_commit']) is str and
             re.fullmatch(r'[0-9a-f]{40}', review['reviewed_commit']) is not None,
             'Exact reviewed parent commit')
        need(file_pin(workspace / WORKFLOW)['sha256'] == plan['workflow_sha256'] and
             file_pin(HERE / 'workflow.yml.draft')['sha256'] == plan['workflow_sha256'],
             'The live workflow exactly matches the inert reviewed draft')
        require_fields(plan, {'original_run': RUN, 'original_job': JOB, 'original_source': SOURCE,
            'original_artifact': ARTIFACT, 'artifact_bytes': SIZE, 'artifact_sha256': SHA,
            'original_member_count': MEMBER_COUNT, 'official_execution_report_sha256': REPORT_SHA,
            'original_source_parent': OFFICIAL_PARENT, 'official_execution_review_sha256': OFFICIAL_REVIEW_SHA,
            'official_dispatch_sha256': OFFICIAL_DISPATCH_SHA, 'object_sha256': OBJECT_SHA,
            'object_bytes': OBJECT_BYTES, 'hosted_plan_sha256': HOSTED_PLAN_SHA,
            'official_plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
            'helper_sha256': HELPER_SHA, 'expected_protection_entries': 1701,
            'module_count': 1, 'endpoint_count': 1, 'reader_proof_calls': 0}, 'Frozen original scope')
        need(plan['expected_original_outcome'] == 'INCOMPLETE_EVIDENCE_PRESERVATION_ONLY' and
             REPORT_SHA is None, 'Failure preservation cannot invent a success-report digest')
        references = {}
        for row in plan['references']:
            relative = bounded_member_name(row['path'])
            path = HERE / relative
            need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(HERE) and
                 file_pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']},
                 'Pinned inert reference bytes differ')
            need(row['path'] not in references, 'Duplicate reference name')
            references[row['path']] = path.read_bytes()
        need(set(references) == set(plan['required_reference_paths']) and
             len(references) == len(plan['required_reference_paths']) == 18,
             'The exact eighteen inert references are required')
        current = request('/git/commits/' + os.environ['GITHUB_SHA'])
        need(current['sha'] == os.environ['GITHUB_SHA'] and
             [x['sha'] for x in current['parents']] == [review['reviewed_commit']],
             'Activation is only a reviewed single-parent child')
        listing = request('/actions/runs?head_sha=' + os.environ['GITHUB_SHA'] + '&per_page=100')
        matching = [row for row in listing['workflow_runs']
                    if row['head_sha'] == os.environ['GITHUB_SHA'] and row['path'] == WORKFLOW]
        need(listing['total_count'] < 100 and len(matching) <= 1 and
             all(row['id'] == record['hosted_run'] for row in matching),
             'No second reader run for the same source')
        run = request('/actions/runs/' + str(RUN))
        job = request('/actions/jobs/' + str(JOB))
        artifact = request('/actions/artifacts/' + str(ARTIFACT))
        original_source = request('/git/commits/' + SOURCE)
        require_fields(run, {'id': RUN, 'run_attempt': 1, 'head_sha': SOURCE, 'status': 'completed',
            'event': 'push', 'head_branch': ORIGINAL_BRANCH, 'path': ORIGINAL_WORKFLOW},
            'Exact completed original official run')
        need(run['repository']['full_name'] == REPO, 'Owning original repository')
        require_fields(job, {'id': JOB, 'run_id': RUN, 'status': 'completed', 'head_sha': SOURCE},
                       'Exact completed original official job')
        require_fields(artifact, {'id': ARTIFACT,
            'name': 'p196-profile-strengthened-witness-first-official-' + str(RUN) + '-1',
            'size_in_bytes': SIZE, 'digest': 'sha256:' + SHA, 'expired': False},
            'Exact original provider artifact')
        require_fields(artifact['workflow_run'], {'id': RUN, 'head_sha': SOURCE}, 'Artifact source/run')
        need(original_source['sha'] == SOURCE and
             [entry['sha'] for entry in original_source['parents']] == [OFFICIAL_PARENT],
             'Original official source has the one independently reviewed parent')
        provider = {'run': run, 'job': job, 'artifact': artifact,
                    'original_source_commit': original_source, 'reader_source': current, 'reader_runs': listing}
        dump(out / 'original_provider_metadata.json', provider)
        archive = out / 'original_artifact.zip'
        record['archive_downloads'] = 1
        dump(out / 'original_download_started.json', record)
        download_original(archive)
        record['original_archive_git_blob'] = blob(archive.read_bytes())
        publication_cache[(SIZE, SHA)] = record['original_archive_git_blob']
        dump(out / 'original_archive_publication.json', {'artifact_id': ARTIFACT, 'bytes': SIZE,
            'sha256': SHA, 'git_blob': record['original_archive_git_blob']})
        record['archive_scans'] = 1
        members, inventory = archive_members(archive, out, publication_cache)
        record['original_member_count'] = len(inventory)
        dump(out / 'original_stage_inventory.json', {
            'schema': 'p196-joint-original-official-stage-inventory-v1',
            'status': 'ORIGINAL_BYTES_RETAINED_NO_INDEPENDENT_PROOF_EXECUTION',
            'original_run': RUN, 'original_source': SOURCE, 'original_archive_sha256': SHA,
            'files': actual_stage_inventory(inventory), 'all_original_members_retained': True})
        need(run.get('conclusion') == job.get('conclusion') == 'failure',
             'The diagnostic is bound only to the actually failed original run and job')
        diagnostic = collect_original_diagnostic(members, inventory, references)
        dump(out / 'original_official_diagnostic.json', diagnostic)
        record.update(status=diagnostic['status'],
            diagnostic=file_pin(out / 'original_official_diagnostic.json'),
            original_run_conclusion=run.get('conclusion'),
            original_job_conclusion=job.get('conclusion'),
            official_helper_dispatch='NOT_INFERRED_PENDING_ORIGINAL_STAGE_REVIEW',
            original_official_evidence_validated=False)
    except Exception as error:
        failed = error
        record.update(status='INCOMPLETE_ORIGINAL_OFFICIAL_READBACK_NO_NEW_ACCEPTANCE',
                      error_class=type(error).__name__, error=str(error), automatic_retry=False)
    finally:
        dump(out / 'original_official_intake_receipt.json', record)
    published = []
    for name in ('original_official_intake_receipt.json', 'original_provider_metadata.json',
                 'original_archive_publication.json', 'original_member_inventory.json',
                 'original_stage_inventory.json', 'original_official_diagnostic.json'):
        path = out / name
        if path.is_file():
            published.append(publish_small(path))
    dump(out / 'metadata_publication.json', {
        'schema': 'p196-joint-official-artifact-immutable-publication-v1', 'files': published,
        'original_archive_sha256': SHA, 'original_archive_git_blob': record.get('original_archive_git_blob'),
        'original_member_payloads_retained': record.get('original_member_count', 0),
        'git_ref_writes': 0, 'git_commit_writes': 0, 'proof_calls': 0})
    print(json.dumps({'status': record['status'], 'files': published,
        'original_archive_git_blob': record.get('original_archive_git_blob'),
        'output': str(out), 'original_official_evidence_validated': record['original_official_evidence_validated'],
        'new_proof_execution': False, 'P196': 'UNRESOLVED'}, sort_keys=True))
    if failed is not None:
        raise failed

if __name__ == '__main__':
    main()
