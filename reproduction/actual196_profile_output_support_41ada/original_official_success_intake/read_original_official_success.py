#!/usr/bin/env python3
"""Preserve and inspect one original official artifact; never execute archived code."""
import base64, hashlib, json, os, pathlib, re, stat, sys, urllib.error, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
# Exact original repaired first-official success; this reader has not run.
RUN = 51749878026
JOB = 159980073747
ARTIFACT = 17834847209
SOURCE = '6ee236e3e4005445210fc90824baa64930563748'
SIZE = 11719436
SHA = 'aaa3b605f7f5e4ccb4643a516c605c3668c543e26d2ae6040cb68e80e4c04153'
REPORT_SHA = '6e01576ff62e4e4d9538a63539ac4d3b58aa304cfdc037ecd42ed4619c4cd80c'
MEMBER_COUNT = 489
OFFICIAL_PARENT = 'a4c09db9b3acf2bb831927150b37d59c6896da28'
OFFICIAL_REVIEW_SHA = '9fb29a4f310f9804fdfc550904b30b20390d9c61ef0db5b57dba3d798f910223'
OFFICIAL_DISPATCH_SHA = 'aacf9ae1b5eed1503c0c37a8e3ffa92e8bdde4aad757decbcdcbbe0b2081e094'
OFFICIAL_RECEIPT_SHA = '09b1cc40162a05229517ba7f179de4f89975fb41bf83c9a4a8f8c90086d82561'
INVOCATION_SHA = '9179300fe4dbd7765f3ff67f1b273473c88a01449276ff11407374badd05580f'
CHECKOUT_ROOT = 'home/runner/work/p196-algorithm/p196-algorithm'
SOURCE_SHA = '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9'
OBJECT_SHA = 'fe3bddeb0188fadc0096c4681013696531f9a0e6ac7c59ba404a438db45c731b'
OBJECT_BYTES = 323648
HOSTED_PLAN_SHA = '7a9de212b2cce1d4e5cc4a3256850c4c2fb957f90d2498dfaa866a55c7c527dc'
OFFICIAL_PLAN_SHA = '319bca8fb9cccf58e09aa9c9d1a8f6320508ca041dec1bcc73286ec2712d3d95'
WRAPPER_SHA = '868d26c0e3f8cfbf4c27a3c1d05c8de52057f4fc22900be4f13a3ebe22955e89'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
COMPILE_RECEIPT_SHA = '8fdefb3328c427b6543b1ed86abc37ef35efbc78b5fdbb10560c0834e740289c'
COMPILED_REPORT_SHA = 'ed961b516b0d76810563883b5b152ec9e90586951e8624010ecb8e675dce9268'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport'
ROOT = '/workspace/scratch/41adaf5a294f'
ORIGINAL_PACKAGE = 'reproduction/actual196_profile_output_support_41ada/hosted_first_official'
ORIGINAL_BRANCH = 'research/41ada-profile-output-support-first-official-repair1'
ORIGINAL_WORKFLOW = '.github/workflows/research-41ada-profile-output-support-first-official-repair1.yml'
HERE = pathlib.Path(__file__).resolve().parent
PACKAGE = 'reproduction/actual196_profile_output_support_41ada/original_official_success_intake'
WORKFLOW = '.github/workflows/research-41ada-profile-output-original-official-success-intake.yml'
BRANCH = 'research/41ada-profile-output-original-official-success-intake'
REVIEW_STATUS = 'PASS_PROFILE_OUTPUT_ORIGINAL_OFFICIAL_SUCCESS_INTAKE_PACKET'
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

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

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
        'schema': 'p196-z-original-official-artifact-inventory-v1',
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
    suffix = '/profile_output_support/official_gate/'
    return [row for row in inventory if suffix in '/' + row['path'] and
            ('/transport_kernel_verification/' in row['path'] or '/invocations/' in row['path'])]

def read_official_evidence(members, inventory, references, plan, provider):
    root = ROOT.lstrip('/')
    gate = root + '/profile_output_support/official_gate'
    state = root + '/profile_output_support/hosted_first_official'
    official_path = gate + '/transport_kernel_verification/ProfileOutputSupport/attempt_0001/receipt.json'
    invocation_path = gate + '/invocations/ProfileOutputSupport.json'
    report_path = state + '/official_execution_report.json'

    def read(path, expected=None, size=None):
        need(path in members, 'Required original member is missing: ' + path)
        raw = members[path]
        need(expected is None or digest(raw) == expected, 'Pinned original member differs: ' + path)
        need(size is None or len(raw) == size, 'Original member size differs: ' + path)
        return raw

    def parsed(path, expected=None):
        return strict_json(read(path, expected))

    def checked_reference(path, reference):
        need(read(path) == references[reference], 'Original bytes differ from the frozen reference: ' + path)
        return strict_json(read(path))

    hosted = strict_json(references['reference/hosted_plan.json'])
    official = strict_json(references['reference/official_plan.json'])
    source_inventory = strict_json(references['reference/import_inventory.json'])
    restoration = strict_json(references['reference/accepted42_restoration.json'])
    protection_contract = strict_json(references['reference/expected_protections.json'])
    require_fields(hosted, {'module': MODULE, 'module_count': 1, 'endpoint_count': 8,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'compile_receipt_sha256': COMPILE_RECEIPT_SHA, 'compiled_report_sha256': COMPILED_REPORT_SHA,
        'official_plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
        'helper_sha256': HELPER_SHA, 'accepted_dependencies': 79, 'target_closure': 80,
        'official_plan_files': 962, 'protected_paths': 964, 'source_recompiles': 0,
        'old_import_compiles': 0, 'old_proof_replays': 0}, 'Original hosted plan')
    require_fields(official, {'module_count': 1, 'endpoint_count': 8, 'accepted_import_module_count': 79,
        'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0, 'source_recompile': False,
        'per_step_seconds': 1200, 'address_space_limit_bytes': 8589934592,
        'compiler_sha256': hosted['runtime']['compiler_sha256'],
        'checker_sha256': hosted['runtime']['checker_sha256']}, 'Frozen official plan')
    need(len(official['modules']) == 1, 'One new official module')
    row = official['modules'][0]
    require_fields(row, {'name': 'ProfileOutputSupport', 'module': MODULE,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'compile_receipt_sha256': COMPILE_RECEIPT_SHA,
        'compile_harness_sha256': hosted['harness_sha256']}, 'Exact target row')
    endpoints = [row['namespace'] + '.' + name for name in row['endpoints']]
    need(len(endpoints) == len(set(endpoints)) == 8 and
         canonical(endpoints) == canonical(hosted['endpoints']) == canonical(plan['endpoints']),
         'Eight exact ordered endpoint names')
    closure = official['closures']['ProfileOutputSupport']
    accepted = official['accepted_module_pins']
    need(len(accepted) == 79 and len(closure) == 80 and MODULE not in accepted and
         canonical(closure) == canonical({**accepted, MODULE: {'source': SOURCE_SHA, 'object': OBJECT_SHA}}),
         'Same complete80 source/object closure')
    need(len(source_inventory['modules']) == 79 and
         {item['module']: {'source': item['source_sha256'], 'object': item['object_sha256']}
          for item in source_inventory['modules']} == accepted, 'Exact79 recorded import pairs')

    expected = {path: pin['sha256'] for path, pin in official['files'].items()}
    need(len(expected) == 962, 'Exactly962 frozen relative file pins')
    for path in expected:
        bounded_member_name(path)
    require_fields(restoration, {'status': 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS',
        'module_count': 42, 'compile_calls': 0, 'kernel_replays': 0, 'ledger_writes': 0},
        'Original42 restoration metadata')
    for entry in restoration['protected_files']:
        need(entry['path'].startswith(ROOT + '/'), 'Original restoration path outside exact root')
        relative = entry['path'][len(ROOT) + 1:]
        bounded_member_name(relative)
        need(expected.get(relative) == entry['sha256'], 'Restoration protection absent from frozen plan')
    absolute = {}
    for entry in source_inventory['modules']:
        for kind in ('source', 'object'):
            relative = bounded_member_name(entry[kind]).as_posix()
            path = ROOT + '/' + relative
            need(path not in expected and path not in absolute, 'Duplicate absolute import protection')
            absolute[path] = entry[kind + '_sha256']
    need(len(absolute) == 158, 'Exactly158 additional absolute import keys')
    expected.update(absolute)
    require_fields(protection_contract, {'relative_plan_entries': 962, 'absolute_import_entries': 158,
        'complete_entries': 1120, 'keys_preserved_without_normalization': True,
        'expected_protected_map': expected}, 'Independently frozen protection contract')
    need(len(expected) == 1120, 'The full original protection map retains both path forms')

    # Read retained data only. No source import, runtime restoration or proof invocation.
    checked_reference(gate + '/plan.json', 'reference/official_plan.json')
    need(read(gate + '/run_first_replay.py', WRAPPER_SHA) == references['reference/run_first_replay.py.txt'],
         'Original wrapper is unchanged')
    need(read(gate + '/replay_owned_module.py', HELPER_SHA) == references['reference/replay_owned_module.py.txt'],
         'Original helper is unchanged')
    source_raw = read(root + '/' + row['source'], SOURCE_SHA)
    need(source_raw == references['reference/ProfileOutputSupport.lean.txt'], 'Original mathematical source is unchanged')
    object_raw = read(root + '/' + row['object'], OBJECT_SHA, OBJECT_BYTES)
    need(object_raw.startswith(b'olean') and OBJECT_BYTES >= 64, 'Genuine original Lean object')
    compile_receipt = checked_reference(root + '/' + row['compile_receipt'], 'reference/original_compile_receipt.json')
    require_fields(compile_receipt, {'status': 'COMPILER_SUCCESS', 'returncode': 0, 'module': MODULE,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'official_replay': False, 'old_import_build': False, 'protected_inputs_unchanged': True},
        'Previously accepted compile receipt')
    need(canonical(compile_receipt['protected_inputs_before']) == canonical(compile_receipt['protected_inputs_after'])
         and len(compile_receipt['protected_inputs_before']) == 821, 'Original compile protection evidence')
    read(root + '/' + row['compile_log'], row['compile_log_sha256'])
    need(read(root + '/' + row['source_snapshot'], SOURCE_SHA) == source_raw, 'Original compile source snapshot')
    compiled_object = root + '/profile_output_support/compile_history/ProfileOutputSupport/attempt_0001/module.olean'
    need(read(compiled_object, OBJECT_SHA, OBJECT_BYTES) == object_raw, 'Preserved compile-attempt object is exact')
    original_report = checked_reference(root + '/profile_output_support/hosted_first_compile/compiled_only_report.json',
                                        'reference/original_compiled_report.json')
    require_fields(original_report, {'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'compile_receipt_sha256': COMPILE_RECEIPT_SHA, 'complete_closure': closure}, 'Original compiled-only report')

    checkout_plan = unique_checkout_member(members, 'plan.json')
    need(read(checkout_plan, HOSTED_PLAN_SHA) == references['reference/hosted_plan.json'], 'Original hosted plan bytes')
    need(read(unique_checkout_member(members, 'run_first_official.py'), plan['coordinator_sha256']) ==
         references['reference/run_first_official.py.txt'], 'Original coordinator bytes')
    workflow_members = [path for path in (ORIGINAL_WORKFLOW, CHECKOUT_ROOT + '/' + ORIGINAL_WORKFLOW)
                        if path in members]
    need(len(workflow_members) == 1 and
         read(workflow_members[0], hosted['workflow_sha256']) == references['reference/hosted_workflow.yml.txt'],
         'Exactly one unchanged original official workflow')
    source_plan = strict_json(references['reference/endpoint_plan.json'])
    need(canonical(source_plan['endpoints']) == canonical(endpoints) and source_plan['module'] == MODULE and
         digest(references['reference/endpoint_plan.json']) == official['published_endpoint_plan_sha256'] and
         digest(references['reference/original_intake_readback.json']) == official['original_compile_readback_sha256'],
         'Existing original endpoint and compile-readback bindings')
    need(read(unique_checkout_member(members, 'source_manifest.json')) ==
         references['reference/hosted_source_manifest.json'], 'Original hosted source inventory')
    current_manifest = strict_json(references['reference/hosted_source_manifest.json'])
    need(current_manifest['schema'] == 'p196-hosted-z-official-source-manifest-v1' and
         current_manifest['file_count'] == len(current_manifest['files']) == 270 and
         len({entry['path'] for entry in current_manifest['files']}) == 270 and
         current_manifest['all_original_failed_members_retained'] is True and
         current_manifest['original_failed_archive_retained'] is True,
         'All270 current source and original-failure preservation files are bound')
    for entry in current_manifest['files']:
        read(unique_checkout_member(members, entry['path']), entry['sha256'], entry['bytes'])
    prior_diagnostic = checked_reference(
        unique_checkout_member(members, 'repair_evidence/diagnostic.json'),
        'reference/prior_failed_diagnostic.json')
    prior_failure = checked_reference(
        unique_checkout_member(members, 'repair_evidence/failure.json'),
        'reference/prior_failed_failure.json')
    prior_inventory = checked_reference(
        unique_checkout_member(members, 'repair_evidence/original_member_inventory.json'),
        'reference/prior_failed_inventory.json')
    require_fields(prior_diagnostic, {
        'status':'PASS_ORIGINAL_FAILED_OFFICIAL_ARTIFACT_PRESERVATION_ONLY',
        'original_run':51746109595, 'original_job':159968040712,
        'original_source':'b1822da66fd63b78453a3308c2bb64136937113a',
        'original_artifact':17832966610, 'original_member_count':235,
        'original_archive_sha256':'9a7f3f267b90fbad2f5a22f67d0780a601e694d473ca92616be9a363ff2eaa67',
        'all_original_members_retained':True}, 'Separately preserved original metadata failure')
    require_fields(prior_failure, {
        'status':'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW', 'phase':'ACTUAL_METADATA_ONLY_FREEZE',
        'target_source_compilations':0, 'metadata_freezer_invocations':1,
        'official_wrapper_invocations':0, 'old_import_compiles':0, 'old_proof_replays':0,
        'no_automatic_retry':True}, 'Original failed stage was never a proof invocation')
    require_fields(prior_inventory, {'original_artifact':17832966610, 'member_count':235,
        'original_archive_sha256':'9a7f3f267b90fbad2f5a22f67d0780a601e694d473ca92616be9a363ff2eaa67'},
        'Original failed inventory is unchanged')
    need(len(prior_inventory['files']) == len({entry['path'] for entry in prior_inventory['files']}) == 235,
         'All235 separately retained original failure members')
    for entry in prior_inventory['files']:
        relative = 'repair_evidence/original_members/' + bounded_member_name(entry['path']).as_posix()
        read(unique_checkout_member(members, relative), entry['sha256'], entry['bytes'])
    # Retain the nested original ZIP as opaque bytes; never open or scan it again.
    read(unique_checkout_member(members, 'repair_evidence/original_artifact.zip'),
         '9a7f3f267b90fbad2f5a22f67d0780a601e694d473ca92616be9a363ff2eaa67', 3845973)

    original_requirements = checked_reference(unique_checkout_member(members, 'requirements.json'),
                                             'reference/requirements.json')
    need(len(original_requirements['destinations']) == 964, 'Exact964 restoration destinations')

    execution_review_raw = read(gate + '/independent_replay_review.json', OFFICIAL_REVIEW_SHA)
    need(read(unique_checkout_member(members, 'independent_hosted_review.json'), OFFICIAL_REVIEW_SHA) ==
         execution_review_raw, 'Actual hosted and official reviews are the same bytes')
    execution_review = strict_json(execution_review_raw)
    dispatch = parsed(unique_checkout_member(members, 'dispatch.json'), OFFICIAL_DISPATCH_SHA)
    context = parsed(unique_checkout_member(members, 'execution_evidence/context.json'))
    bindings = {'hosted_plan_sha256': HOSTED_PLAN_SHA, 'coordinator_sha256': plan['coordinator_sha256'],
        'source_manifest_sha256': digest(references['reference/hosted_source_manifest.json']),
        'restorer_sha256': hosted['restorer_sha256'], 'requirements_sha256': hosted['requirements_sha256'],
        'harness_sha256': hosted['harness_sha256'], 'execution_inputs_sha256': hosted['execution_inputs_sha256'],
        'workflow_sha256': hosted['workflow_sha256'], 'freezer_sha256': hosted['freezer_sha256'],
        'plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA, 'helper_sha256': HELPER_SHA,
        'object_sha256': OBJECT_SHA, 'compile_receipt_sha256': COMPILE_RECEIPT_SHA}
    require_fields(execution_review, {'status': 'PASS_PROFILE_OUTPUT_SUPPORT_FIRST_REPLAY_SOURCE_REVIEW',
        'hosted_status': 'PASS_PROFILE_OUTPUT_SUPPORT_HOSTED_FIRST_OFFICIAL_PACKET',
        'reviewed_commit': OFFICIAL_PARENT, 'module': MODULE, 'accepted_dependencies': 79,
        'protected_paths': 964, 'original_protected_paths': 820,
        'source_recompiles': 0, 'old_import_compiles': 0, 'old_proof_replays': 0, **bindings},
        'Actual independent first-official execution review')
    require_fields(dispatch, {'schema': hosted['dispatch_schema'],
        'mode': 'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_ONLY', 'expected_parent': OFFICIAL_PARENT,
        'independent_review_sha256': OFFICIAL_REVIEW_SHA, **bindings}, 'Original official dispatch')
    require_fields(context, {'status': 'EXACT_REVIEWED_FIRST_HOSTED_CONTEXT',
        'independent_review_sha256': OFFICIAL_REVIEW_SHA, 'dispatch': dispatch,
        'bindings': bindings, 'compiler_helper_invocations': 0, 'official_replays': 0},
        'Original pre-execution context')
    require_fields(context['source_commit'], {'sha': SOURCE}, 'Original source commit')
    need([p['sha'] for p in context['source_commit']['parents']] == [OFFICIAL_PARENT] and
         [p['sha'] for p in provider['original_source_commit']['parents']] == [OFFICIAL_PARENT],
         'Exact single reviewed parent')
    require_fields(context['original_run'], {'id': RUN, 'head_sha': SOURCE, 'run_attempt': 1,
        'head_branch': ORIGINAL_BRANCH, 'path': ORIGINAL_WORKFLOW, 'event': 'push'},
        'Original captured run provenance')

    frozen = parsed(gate + '/freeze_receipt.json')
    require_fields(frozen, {'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
        'plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
        'object_sha256': OBJECT_SHA, 'compile_receipt_sha256': COMPILE_RECEIPT_SHA,
        'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}, 'Original metadata freeze')
    restored = parsed(state + '/restored_inputs.json')
    require_fields(restored, {'status': 'EXACT_964_SOURCE_BOUND_INPUTS_RESTORED',
        'requirements_sha256': hosted['requirements_sha256'], 'p196_compilations': 0, 'p196_replays': 0,
        'original_protected_paths': 820, 'actual_compile_protected_paths': 821,
        'compiled_target_restored_without_recompile': True,
        'restored_files': {entry['path']: entry['sha256'] for entry in original_requirements['destinations']}},
        'Original restoration record')
    started = parsed(state + '/official_invocation_started.json')
    require_fields(started, {'status': 'OFFICIAL_WRAPPER_STARTED', 'hosted_plan_sha256': HOSTED_PLAN_SHA,
        'official_plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
        'source_commit': SOURCE, 'run_id': RUN, 'source_recompiles': 0, 'old_import_compiles': 0,
        'old_proof_replays': 0, 'object_sha256': OBJECT_SHA, 'compile_receipt_sha256': COMPILE_RECEIPT_SHA},
        'Original first-official invocation marker')

    raw_invocation = read(invocation_path, INVOCATION_SHA)
    raw_official = read(official_path, OFFICIAL_RECEIPT_SHA)
    invocation, receipt = strict_json(raw_invocation), strict_json(raw_official)
    require_fields(invocation, {'schema': 'p196-profile-output-support-first-replay-invocation-v1',
        'status': 'PASS', 'module': MODULE, 'plan_sha256': OFFICIAL_PLAN_SHA,
        'wrapper_sha256': WRAPPER_SHA, 'helper_sha256': HELPER_SHA,
        'LEAN_SYSROOT': ROOT + '/anchored_successor_normalization/toolchain/lean-4.19.0-linux',
        'expected_closure': closure, 'protected_before': expected, 'protected_after': expected,
        'source_recompile': False, 'accepted_import_replays': 0, 'official_replays': 1,
        'fresh_endpoint_audits': 8, 'official_receipt': official_path[len(root) + 1:],
        'official_receipt_sha256': digest(raw_official)}, 'Actual original official invocation')
    require_fields(receipt, {'schema': 'p196-new-transport-first-official-replay-v1',
        'status': 'PASS', 'module': MODULE, 'before': closure, 'after': closure,
        'endpoints': endpoints, 'source_recompile': False,
        'address_space_limit_bytes': 8589934592, 'timeout_per_step': 1200,
        'compiler_sha256': official['compiler_sha256'], 'checker_sha256': official['checker_sha256']},
        'Original same-object official receipt')
    base = ROOT + '/anchored_successor_normalization/native/lean'
    toolchain = ROOT + '/anchored_successor_normalization/toolchain/lean-4.19.0-linux'
    checker = ROOT + '/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
    require_fields(receipt['environment'], {'LEAN_PATH': base, 'LEAN_NUM_THREADS': '1',
        'LD_LIBRARY_PATH': '/tmp/p196_41ada_runtime_io_repair:' + toolchain + '/lib:' + toolchain + '/lib/lean'},
        'Original proof environment')
    attempts = {name.split('/')[0] for name in
        (path[len(gate + '/transport_kernel_verification/ProfileOutputSupport/'):]
         for path in members if path.startswith(gate + '/transport_kernel_verification/ProfileOutputSupport/'))}
    need(attempts == {'attempt_0001'}, 'Only the original first official attempt is accepted')
    need({path for path in members if path.startswith(gate + '/invocations/') and path.endswith('.json')} ==
         {invocation_path}, 'Only the original owned invocation')
    commands = [('official_kernel_replay', [checker, '--verbose', MODULE]),
                ('imported_axiom_audit', [toolchain + '/bin/lean', '-j1', '-s65536',
                 '-DwarningAsError=true', '/' + official_path.rsplit('/', 1)[0] + '/AxiomAudit.lean'])]
    need(type(receipt['steps']) is list and len(receipt['steps']) == 2, 'Two original completed proof stages')
    attempt = official_path.rsplit('/', 1)[0]
    for step, (stage, command) in zip(receipt['steps'], commands):
        require_fields(step, {'stage': stage, 'command': command, 'returncode': 0},
                       'Original proof stage')
        need(type(step['seconds']) in (int, float) and step['seconds'] >= 0, 'Recorded actual stage duration')
        read(attempt + '/' + stage + '.log', step['log_sha256'])
    need(read(attempt + '/official_kernel_replay.log').decode('utf-8').strip() == 'replaying ' + MODULE,
         'The original checker replayed only the new module')
    audit_source = 'import ' + MODULE + '\n' + '\n'.join('#print axioms ' + name for name in endpoints) + '\n'
    need(read(attempt + '/AxiomAudit.lean').decode('utf-8') == audit_source,
         'Exact original eight imported audit queries')
    audit = _audit(read(attempt + '/imported_axiom_audit.log'), endpoints)
    need(list(invocation['ordered_axiom_audit']) == endpoints and
         canonical(invocation['ordered_axiom_audit']) == canonical(audit), 'Actual ordered audit-map binding')

    report = parsed(report_path, REPORT_SHA)
    require_fields(report, {'schema': 'p196-profile-output-support-hosted-first-official-result-v1',
        'status': 'FULL_KERNEL_PASS_ONE_MODULE_EIGHT_ENDPOINTS', 'source_commit': SOURCE,
        'run_id': RUN, 'run_attempt': 1, 'module': MODULE, 'module_count': 1, 'endpoint_count': 8,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'original_compile_receipt_sha256': COMPILE_RECEIPT_SHA,
        'original_compiled_report_sha256': COMPILED_REPORT_SHA,
        'original_compile_source': hosted['original_compile_source'],
        'original_compile_run': hosted['original_compile_run'],
        'original_compile_artifact': hosted['original_compile_artifact'],
        'hosted_plan_sha256': HOSTED_PLAN_SHA, 'official_plan_sha256': OFFICIAL_PLAN_SHA,
        'wrapper_sha256': WRAPPER_SHA, 'helper_sha256': HELPER_SHA,
        'official_receipt': official_path[len(root) + 1:], 'official_receipt_sha256': digest(raw_official),
        'invocation_receipt': invocation_path[len(root) + 1:], 'invocation_sha256': digest(raw_invocation),
        'accepted_dependencies': 79, 'target_closure': 80, 'complete_closure': closure,
        'original_protected_paths': 820, 'original_compile_protection_entries': 821,
        'official_plan_files': 962, 'actual_official_protection_entries': 1120,
        'all_restored_bytes_unchanged': True, 'same_object_replays': 1,
        'fresh_ordered_audits': audit, 'source_recompiles': 0, 'old_import_compiles': 0,
        'old_proof_replays': 0,
        'original_local_installation_session_13138': 'UNKNOWN_COMPLETION_NO_COMPILER_COMMAND_DISPATCHED',
        'P196': 'UNRESOLVED'}, 'Original actual official execution report')
    need(list(report['fresh_ordered_audits']) == endpoints, 'Original report preserves audit order')
    completion = parsed(unique_checkout_member(members, 'execution_evidence/completion.json'))
    require_fields(completion, {'status': report['status'], 'official_execution_report_sha256': REPORT_SHA,
        'official_receipt_sha256': digest(raw_official), 'invocation_sha256': digest(raw_invocation),
        'source_recompiles': 0, 'old_proof_replays': 0}, 'Original completion record')

    selected_paths = [report_path, invocation_path, official_path, gate + '/freeze_receipt.json',
        gate + '/plan.json', gate + '/run_first_replay.py', gate + '/replay_owned_module.py',
        gate + '/independent_replay_review.json', root + '/' + row['source'], root + '/' + row['object'],
        root + '/' + row['compile_receipt'], root + '/' + row['compile_log'], root + '/' + row['source_snapshot'],
        compiled_object, attempt + '/official_kernel_replay.log', attempt + '/imported_axiom_audit.log',
        attempt + '/AxiomAudit.lean']
    by_path = {entry['path']: entry for entry in inventory}
    return {'schema': 'p196-profile-output-original-official-evidence-readback-v1',
        'status': 'PASS_ORIGINAL_OFFICIAL_ONE_MODULE_EIGHT_ENDPOINTS_READBACK',
        'original_run': RUN, 'original_job': JOB, 'original_source': SOURCE, 'original_artifact': ARTIFACT,
        'original_archive_bytes': SIZE, 'original_archive_sha256': SHA, 'original_member_count': len(inventory),
        'module': MODULE, 'module_count': 1, 'endpoint_count': 8,
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': OBJECT_BYTES,
        'official_execution_report_sha256': REPORT_SHA, 'official_receipt_sha256': digest(raw_official),
        'invocation_sha256': digest(raw_invocation), 'original_compile_receipt_sha256': COMPILE_RECEIPT_SHA,
        'complete_closure': closure, 'accepted_dependencies': 79, 'target_closure': 80,
        'relative_plan_entries': 962, 'absolute_import_entries': 158, 'original_protection_entries': 1120,
        'full_original_protection_map_preserved': True, 'path_spellings_preserved': True,
        'fresh_original_ordered_audits': audit, 'original_same_object_replays': 1,
        'original_fresh_audits': 8, 'selected_original_payloads': [by_path[path] for path in selected_paths],
        'all_original_members_retained': True, 'original_stages': actual_stage_inventory(inventory),
        'prior_metadata_failure_run': 51746109595, 'prior_failed_member_count': 235,
        'prior_failed_archive_retained_opaque_without_rescan': True,
        'current_checkout_manifest_files': 270, 'nested_history_excluded_from_current_checkout_lookup': True,
        'reader_archive_scans': 1, 'reader_compiler_calls': 0, 'reader_checker_calls': 0,
        'reader_proof_replays': 0, 'reader_runtime_restorations': 0, 'reader_control_calls': 0,
        'reader_solver_calls': 0, 'reader_native_queries': 0,
        'evidence_scope': 'Readback of original receipts and bytes, not a second execution or global P196 result',
        'P196': 'UNRESOLVED'}

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Metadata validation must remain enabled')
    # An unbound source packet refuses before any provider call or evidence output.
    need(all(type(value) is int and value > 0 for value in (RUN, JOB, ARTIFACT, SIZE, MEMBER_COUNT)) and
         SIZE <= 64 * 1024**2 and MEMBER_COUNT <= 4096 and
         type(SOURCE) is str and re.fullmatch(r'[0-9a-f]{40}', SOURCE) is not None and
         type(OFFICIAL_PARENT) is str and re.fullmatch(r'[0-9a-f]{40}', OFFICIAL_PARENT) is not None and
         all(type(value) is str and re.fullmatch(r'[0-9a-f]{64}', value) is not None
             for value in (SHA, REPORT_SHA, OFFICIAL_REVIEW_SHA, OFFICIAL_DISPATCH_SHA,
                           OFFICIAL_RECEIPT_SHA, INVOCATION_SHA)),
         'Actual original official run/artifact/dispatch identities remain UNBOUND')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_REPOSITORY') == REPO and os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
         'Only the reviewed sole original-official metadata reader')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace / PACKAGE, 'The exact owned source checkout is required')
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_profile_output_original_official_success_intake'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed original official intake')
    out.mkdir()
    record = {'schema': 'p196-profile-output-original-official-success-intake-v1',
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
        need(plan['status'] == 'BOUND_ORIGINAL_OFFICIAL_ARTIFACT_PENDING_SINGLE_INTAKE',
             'Only independently reviewed actual original-artifact bindings may execute')
        review = strict_json((HERE / 'independent_review.json').read_bytes())
        require_fields(review, {'status': REVIEW_STATUS, 'plan_sha256': digest(plan_raw),
            'reader_sha256': file_pin(pathlib.Path(__file__))['sha256'],
            'workflow_sha256': plan['workflow_sha256'], 'original_run': RUN,
            'original_job': JOB, 'original_source': SOURCE, 'original_artifact': ARTIFACT,
            'artifact_bytes': SIZE, 'artifact_sha256': SHA, 'original_member_count': MEMBER_COUNT,
            'official_execution_report_sha256': REPORT_SHA, 'official_receipt_sha256': OFFICIAL_RECEIPT_SHA,
            'invocation_sha256': INVOCATION_SHA, 'object_sha256': OBJECT_SHA,
            'official_plan_sha256': OFFICIAL_PLAN_SHA, 'expected_protection_entries': 1120,
            'module_count': 1, 'endpoint_count': 8, 'reader_proof_calls': 0},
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
            'official_receipt_sha256': OFFICIAL_RECEIPT_SHA, 'invocation_sha256': INVOCATION_SHA,
            'original_source_parent': OFFICIAL_PARENT, 'official_execution_review_sha256': OFFICIAL_REVIEW_SHA,
            'official_dispatch_sha256': OFFICIAL_DISPATCH_SHA, 'object_sha256': OBJECT_SHA,
            'object_bytes': OBJECT_BYTES, 'hosted_plan_sha256': HOSTED_PLAN_SHA,
            'official_plan_sha256': OFFICIAL_PLAN_SHA, 'wrapper_sha256': WRAPPER_SHA,
            'helper_sha256': HELPER_SHA, 'expected_protection_entries': 1120,
            'module_count': 1, 'endpoint_count': 8, 'reader_proof_calls': 0}, 'Frozen original scope')
        need(plan['expected_original_outcome'] == 'FULL_PASS_EVIDENCE_EXPECTED',
             'This separate reader is bound only to the observed repaired official success')
        if plan['expected_original_outcome'] == 'FULL_PASS_EVIDENCE_EXPECTED':
            need(type(REPORT_SHA) is str and re.fullmatch(r'[0-9a-f]{64}', REPORT_SHA) is not None,
                 'A genuine observed official report digest is required')
        else:
            need(REPORT_SHA is None, 'An incomplete original run cannot invent a success-report digest')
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
             len(references) == len(plan['required_reference_paths']) == 21,
             'The exact twenty-one inert references are required')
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
            'name': 'p196-profile-output-support-first-official-repair1-' + str(RUN) + '-1',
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
            'schema': 'p196-z-original-official-stage-inventory-v1',
            'status': 'ORIGINAL_BYTES_RETAINED_NO_INDEPENDENT_PROOF_EXECUTION',
            'original_run': RUN, 'original_source': SOURCE, 'original_archive_sha256': SHA,
            'files': actual_stage_inventory(inventory), 'all_original_members_retained': True})
        if plan['expected_original_outcome'] == 'INCOMPLETE_EVIDENCE_PRESERVATION_ONLY':
            need(run.get('conclusion') != 'success' or job.get('conclusion') != 'success',
                 'A successful original run requires explicit success-evidence validation')
            record.update(status='ORIGINAL_INCOMPLETE_EVIDENCE_PRESERVED_NO_ACCEPTANCE',
                          original_run_conclusion=run.get('conclusion'),
                          original_job_conclusion=job.get('conclusion'))
        else:
            need(run.get('conclusion') == job.get('conclusion') == 'success',
                 'A provider failure cannot be promoted to successful official verification')
            evidence = read_official_evidence(members, inventory, references, plan, provider)
            dump(out / 'original_official_readback.json', evidence)
            record.update(status=evidence['status'],
                readback=file_pin(out / 'original_official_readback.json'),
                object_sha256=OBJECT_SHA, object_bytes=OBJECT_BYTES,
                official_execution_report_sha256=REPORT_SHA,
                official_receipt_sha256=evidence['official_receipt_sha256'],
                invocation_sha256=evidence['invocation_sha256'],
                original_official_evidence_validated=True, original_official_modules=1,
                original_official_endpoints=8)
    except Exception as error:
        failed = error
        record.update(status='INCOMPLETE_ORIGINAL_OFFICIAL_READBACK_NO_NEW_ACCEPTANCE',
                      error_class=type(error).__name__, error=str(error), automatic_retry=False)
    finally:
        dump(out / 'original_official_success_intake_receipt.json', record)
    published = []
    for name in ('original_official_success_intake_receipt.json', 'original_provider_metadata.json',
                 'original_archive_publication.json', 'original_member_inventory.json',
                 'original_stage_inventory.json', 'original_official_readback.json'):
        path = out / name
        if path.is_file():
            published.append(publish_small(path))
    dump(out / 'metadata_publication.json', {
        'schema': 'p196-z-official-artifact-immutable-publication-v1', 'files': published,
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
