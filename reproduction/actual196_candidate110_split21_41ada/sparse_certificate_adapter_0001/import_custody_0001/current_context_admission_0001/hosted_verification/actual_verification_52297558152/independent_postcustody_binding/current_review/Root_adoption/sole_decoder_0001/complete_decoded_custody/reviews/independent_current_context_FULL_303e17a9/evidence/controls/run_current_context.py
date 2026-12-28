#!/usr/bin/env python3
"""One distinctly authorized current-context verification of an already compiled target."""
import hashlib, json, os, pathlib, re, shutil, stat, subprocess, sys
sys.dont_write_bytecode = True
PACKAGE = "reproduction/actual196_candidate110_split21_41ada/sparse_certificate_adapter_0001/import_custody_0001/current_context_admission_0001/hosted_verification"
WORKSPACE = pathlib.Path('/home/runner/work/p196-algorithm/p196-algorithm')
ROOT = pathlib.Path("/tmp/p196_actual196_certificate_current_context_admission_0001")
OUT = pathlib.Path("/home/runner/work/_temp/actual196-certificate-current-context-admission-output")
PLAN_SHA = "ab972a5700a74a17f8e7ee0d056161763d7a8051e9195f3dffb0c4fa2df0b913"
SCOPE = "actual196-certificate-current-context-admission-0001"
BRANCH = "research/41ada-actual196-certificate-current-context-admission-0001"
MODULE = "P196.FoldedDFAMonitor.Actual196Certificate"
ROOT_BYTE_COMMIT = "9000b74372a77ff7ac591599d25c8496fe4e26f7"
PARTIAL_COMMIT = "0b748778c156c8e2d34e9bb48d6e87e6c22fd51d"
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')

def need(value, message):
    if not value:
        raise RuntimeError(message)

def typed_equal(left, right):
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        return left.keys() == right.keys() and all(typed_equal(left[k], right[k]) for k in left)
    if type(left) is list:
        return len(left) == len(right) and all(typed_equal(a, b) for a, b in zip(left, right))
    return left == right

def fields(value, expected, label):
    for key, wanted in expected.items():
        need(key in value and typed_equal(value[key], wanted), label + ' exact typed field ' + key)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def pin(path):
    return {'bytes': path.stat().st_size, 'sha256': sha(path)}

def checked(path, expected):
    need(path.is_file() and not path.is_symlink(), 'Regular immutable input')
    fields(pin(path), {'bytes': expected['bytes'], 'sha256': expected['sha256']}, 'Whole file')
    return path

def read(path, expected_sha=None):
    need(path.is_file() and not path.is_symlink(), 'Regular JSON control')
    need(expected_sha is None or sha(path) == expected_sha, 'Frozen JSON digest')
    return json.loads(path.read_bytes())

def write(path, value, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    if exclusive:
        with path.open('x') as stream:
            json.dump(value, stream, indent=2); stream.write('\n')
            stream.flush(); os.fsync(stream.fileno())
    else:
        temp = path.with_name(path.name + '.tmp')
        with temp.open('w') as stream:
            json.dump(value, stream, indent=2); stream.write('\n')
            stream.flush(); os.fsync(stream.fileno())
        os.replace(temp, path)

def readonly_tree(root):
    need(root.is_dir() and not root.is_symlink(), 'Owned regular directory')
    for path in root.rglob('*'):
        need(not path.is_symlink() and (path.is_file() or path.is_dir()), 'No special input or output entries')
        os.chmod(path, stat.S_IMODE(path.stat().st_mode) & ~0o222)
    os.chmod(root, stat.S_IMODE(root.stat().st_mode) & ~0o222)

def actual_environment():
    actual = {'candidate_sha': os.environ.get('GITHUB_SHA'), 'run_id': os.environ.get('GITHUB_RUN_ID'),
              'attempt': os.environ.get('GITHUB_RUN_ATTEMPT'), 'event': os.environ.get('GITHUB_EVENT_NAME'),
              'branch': os.environ.get('GITHUB_REF_NAME'), 'repository': os.environ.get('GITHUB_REPOSITORY'),
              'logical_job': os.environ.get('GITHUB_JOB')}
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         pathlib.Path(os.environ.get('GITHUB_WORKSPACE', '')) == WORKSPACE and
         pathlib.Path(os.environ.get('RUNNER_TEMP', '')) == pathlib.Path('/home/runner/work/_temp'),
         'Exact isolated hosted environment')
    fields(actual, {'repository': 'taco-jpg/p196-algorithm', 'branch': BRANCH,
                    'attempt': '1', 'event': 'push', 'logical_job': 'verify-current-context'}, 'Actual tuple')
    need(type(actual['candidate_sha']) is str and HEX40.fullmatch(actual['candidate_sha']) and
         type(actual['run_id']) is str and actual['run_id'].isdigit() and
         not actual['run_id'].startswith('0'), 'Exact actual candidate and run')
    return actual

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Python assertions enabled')
    package = WORKSPACE / PACKAGE
    actual = actual_environment()
    need(not ROOT.exists() and not ROOT.is_symlink() and not OUT.exists() and not OUT.is_symlink(),
         'Fresh unique runtime and output; consumed attempts are never retried')
    ROOT.mkdir()
    OUT.mkdir()
    write(OUT / 'actual_context.json', actual, exclusive=True)
    phase = 'METADATA_ADMISSION'
    restorer_entered = False
    official_entered = False
    completed = False
    try:
        plan = read(package / 'plan.json', PLAN_SHA)
        fields(plan, {'schema': 'p196.actual196_certificate.current_context_admission.plan.v1',
                      'scope_id': SCOPE, 'module': MODULE, 'source_compilations': 0,
                      'accepted_dependency_kernel_replays': 0, 'target_kernel_limit': 1,
                      'fresh_axiom_audit_limit': 1, 'accepted_dependencies': 21,
                      'restored_context_modules': 22, 'target_reachable_closure': 21,
                      'restored_paths': 48, 'distinct_payloads': 48}, 'Current plan')
        for relative, expected in plan['frozen_controls'].items():
            need('..' not in pathlib.PurePosixPath(relative).parts and not pathlib.PurePosixPath(relative).is_absolute(),
                 'Canonical frozen control path')
            checked(package / relative, expected)
        expected_auth_sha = os.environ.get('P196_ADMISSION_AUTHORIZATION_SHA256', '')
        need(HEX64.fullmatch(expected_auth_sha), 'Externally anchored Root authorization digest')
        auth = read(package / 'Root_admission_reservation.json', expected_auth_sha)
        fields(auth, {'schema': 'p196.root.actual196_certificate.current_context_admission.reservation.v1',
                      'status': 'ROOT_RESERVED_CURRENT_CONTEXT_ADMISSION', 'authorized': True,
                      'scope_id': SCOPE, 'module': MODULE, 'plan_sha256': PLAN_SHA,
                      'branch': BRANCH, 'attempt': 1, 'event': 'push',
                      'Root_byte_authority_commit': ROOT_BYTE_COMMIT,
                      'accepted_dependency_authority_commit': PARTIAL_COMMIT,
                      'source_compilation_limit': 0, 'accepted_dependency_replay_limit': 0,
                      'target_kernel_limit': 1, 'fresh_axiom_audit_limit': 1,
                      'bootstrap_artifact_limit': 2, 'old_scope_reentry': False,
                      'automatic_retry': False}, 'Root current authorization')
        for key in ('operations_commit', 'Root_reservation_commit', 'Root_operations_commit'):
            need(type(auth[key]) is str and HEX40.fullmatch(auth[key]), 'Root immutable commit ' + key)
        dispatch = read(package / 'dispatch.json', auth['dispatch_sha256'])
        fields(dispatch, {'schema': 'p196.actual196_certificate.current_context_admission.dispatch.v1',
                          'operations_commit': auth['operations_commit'], 'plan_sha256': PLAN_SHA,
                          'coordinator_sha256': sha(pathlib.Path(__file__)),
                          'transport_plan_sha256': auth['transport_plan_sha256']}, 'Current dispatch')
        review_paths = [
            ('independent_operations_review.json', 'independent_operations_review_sha256', plan['required_independent_fields']),
            ('independent_decoder_source_review.json', 'independent_decoder_review_sha256', plan['required_decoder_review_fields']),
            ('Root_operations_adoption.json', 'Root_operations_adoption_sha256', plan['required_Root_fields'])]
        for relative, selector, expected in review_paths:
            review = read(package / relative, dispatch[selector])
            fields(review, expected, 'Accepted current review ' + relative)
            fields(review, {'reviewed_commit': auth['operations_commit']}, 'Current reviewed operations')
        need(dispatch['Root_operations_adoption_sha256'] == auth['Root_operations_adoption_sha256'],
             'Exact genuine Root operations body')
        transport_plan = read(package / 'transport/transport_plan.json', dispatch['transport_plan_sha256'])
        need(transport_plan['admission_plan']['sha256'] == PLAN_SHA and
             transport_plan['coordinator']['sha256'] == sha(pathlib.Path(__file__)),
             'Current diagnostic source is bound to this coordinator')
        transport_auth = read(package / 'Root_transport_reservation.json')
        fields(transport_auth, {'status': 'ROOT_RESERVED_CONTEXT_ADMISSION_STDOUT_TRANSPORT',
                 'authorized': True, 'admission_scope_id': SCOPE,
                 'transport_plan_sha256': dispatch['transport_plan_sha256'], 'admission_plan_sha256': PLAN_SHA,
                 'admission_authorization_sha256': expected_auth_sha,
                 'Root_reservation_commit': auth['Root_reservation_commit'],
                 'candidate_controls_parent': auth['operations_commit'],
                 'accepted_context_authority_commit': PARTIAL_COMMIT, 'target_byte_authority_commit': ROOT_BYTE_COMMIT,
                 'producer_sha256': transport_plan['producer']['sha256'],
                 'decoder_sha256': transport_plan['decoder']['sha256'],
                 'input_context_sha256': transport_plan['input_context']['sha256'],
                 'branch': BRANCH, 'producer_limit': 1, 'original_limit': 1, 'observer_limit': 1,
                 'decoder_limit': 1, 'archive_limit': 0, 'old_scope_reentry': False}, 'Current transport reservation')
        root_bytes = read(package / 'reference/Root_target_byte_adoption.json',
                          plan['frozen_controls']['reference/Root_target_byte_adoption.json']['sha256'])
        prior = read(package / 'reference/Root_partial_import_adoption.json',
                     plan['frozen_controls']['reference/Root_partial_import_adoption.json']['sha256'])
        inventory = read(package / 'import_inventory.json', plan['frozen_controls']['import_inventory.json']['sha256'])
        fields(root_bytes, {'schema': 'p196.root.exact_cache_copy.byte_recovery_adoption.v1',
                            'status': 'TARGET_BYTE_CUSTODY_ACCEPTED_CURRENT_IMPORT_CONTEXT_NOT_ACCEPTED',
                            'full_import_context_accepted': False}, 'Root byte-only authority')
        need(prior['accepted_import_count'] == 21 and len(prior['accepted_imports']) == 21 and
             prior['missing_import'] == MODULE and prior['complete_closure_ready'] is False,
             'Prior accepted dependency descriptors remain distinct from target admission')
        accepted = {row['module']: row for row in prior['accepted_imports']}
        need(len(accepted) == 21 and len(inventory['modules']) == 21 and
             inventory['pending_full_dependency_modules'] == [], 'Exact list-valued pending dependency boundary')
        for row in inventory['modules']:
            original = accepted[row['module']]
            for key in ('source', 'object', 'restoration'):
                need(typed_equal(row[key], original[key]), 'Accepted module pair and locator retained: ' + row['module'])
        target = inventory['target']
        key_evidence = root_bytes['byte_key_binding']
        need(typed_equal(target['source'], key_evidence['source']) and
             typed_equal(target['object'], key_evidence['whole_object']) and
             typed_equal(target['trace'], key_evidence['whole_trace']) and
             target['prior_accepted_key'] == key_evidence['replay_key'] == key_evidence['historical_key'],
             'Exact recovered target source/object/trace and historical key')
        replacements = []
        for mismatch in root_bytes['context_differences']:
            current = accepted[mismatch['module']]['object']
            need(current == {k: mismatch['expected'][k] for k in ('bytes', 'sha256')} and
                 current['sha256'] != mismatch['observed']['sha256'],
                 'Rejected cache object is replaced by the exact already accepted object')
            replacements.append({'module': mismatch['module'], 'expected': current,
                                 'rejected_cache_sha256': mismatch['observed']['sha256']})
        need(len(replacements) == 4, 'Four actual context replacements remain explicit')
        controls = {relative: dict(expected)
                    for relative, expected in plan['frozen_controls'].items()}
        actual_control_paths = [
            'plan.json', 'run_current_context.py', 'dispatch.json', 'Root_admission_reservation.json',
            'Root_transport_reservation.json', 'independent_operations_review.json',
            'independent_decoder_source_review.json', 'Root_operations_adoption.json',
            'transport/transport_plan.json']
        for relative in actual_control_paths:
            controls[relative] = pin(package / relative)
        write(OUT / 'coordinator_runtime_controls.json', {
            'schema': 'p196.actual196_certificate.current_context_admission.runtime_controls.v1',
            'actual': actual, 'controls': controls}, exclusive=True)
        write(OUT / 'operation_claim.json', {
            'schema': 'p196.actual196_certificate.current_context_admission.operation_claim.v1',
            'status': 'ENTERED_ONCE_NO_RETRY', 'actual': actual, 'scope_id': SCOPE,
            'operations_commit': auth['operations_commit'], 'Root_reservation_commit': auth['Root_reservation_commit'],
            'plan_sha256': PLAN_SHA, 'authorization_sha256': expected_auth_sha,
            'source_compilations': 0, 'target_kernel_limit': 1, 'fresh_axiom_audit_limit': 1,
            'unknown_entry_consumes_attempt': True, 'old_scope_reentry': False}, exclusive=True)
        for relative in controls:
            path = package / relative
            os.chmod(path, stat.S_IMODE(path.stat().st_mode) & ~0o222)
        for relative in ('actual_context.json', 'operation_claim.json', 'coordinator_runtime_controls.json'):
            os.chmod(OUT / relative, 0o444)
        phase = 'EXACT_RESTORATION'
        (OUT / 'restoration').mkdir()
        restorer_entered = True
        environment = {k: v for k, v in os.environ.items() if k not in {'PYTHONOPTIMIZE', 'PYTHONPATH', 'PYTHONHOME'}}
        with (OUT / 'restoration_dispatch.log').open('xb') as log:
            result = subprocess.run([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'),
                                     '--package', str(package)], env=environment, cwd=WORKSPACE,
                                    stdout=log, stderr=subprocess.STDOUT, timeout=1500)
        need(result.returncode == 0, 'Exact restoration completed; failures remain opaque')
        restored = read(OUT / 'restoration/restored_inputs.json')
        requirements = read(package / 'requirements.json', plan['frozen_controls']['requirements.json']['sha256'])
        need(restored['requirements_sha256'] == plan['frozen_controls']['requirements.json']['sha256'] and
             restored['restored_files'] == {row['path']: row['sha256'] for row in requirements['destinations']} and
             restored['accepted_dependency_pairs'] == 21 and restored['restored_context_modules'] == 22 and
             restored['p196_compilations'] == restored['p196_replays'] == 0,
             'Complete48-path restored receipt with no proof calls')
        phase = 'RESTORED_CONTEXT_BINDING'
        B = pathlib.Path(plan['project_root'])
        expected_project = {str(pathlib.Path(row['path']).relative_to(B))
                            for row in requirements['destinations'] if pathlib.Path(row['path']).is_relative_to(B)}
        observed_project = {str(path.relative_to(B)) for path in B.rglob('*') if path.is_file()}
        need(observed_project == expected_project and len(observed_project) == 46,
             'No extra project source/object/sidecar resolution candidates')
        for row in requirements['destinations']:
            checked(pathlib.Path(row['path']), row)
            os.chmod(row['path'], stat.S_IMODE(pathlib.Path(row['path']).stat().st_mode) & ~0o222)
        readonly_tree(B)
        (ROOT / 'loader_empty').mkdir()
        (ROOT / 'empty_home').mkdir()
        os.chmod(ROOT / 'loader_empty', 0o555)
        os.chmod(ROOT / 'empty_home', 0o555)
        write(OUT / 'input_context_receipt.json', {
            'schema': 'p196.actual196_certificate.current_context_admission.restored_context_binding.v1',
            'actual': actual, 'plan_sha256': PLAN_SHA,
            'inventory_sha256': plan['frozen_controls']['import_inventory.json']['sha256'],
            'requirements_sha256': plan['frozen_controls']['requirements.json']['sha256'],
            'input_context_sha256': plan['frozen_controls']['input_context.json']['sha256'],
            'target': target, 'accepted_dependency_count': 21, 'physical_context_modules': 22,
            'target_reachable_closure': 21, 'rejected_cache_replacements': replacements,
            'restored_input_pins': requirements['destinations'], 'source_compilations': 0,
            'current_context_accepted': False}, exclusive=True)
        for key, name in [('source', 'Actual196Certificate.lean'), ('object', 'Actual196Certificate.olean'),
                          ('trace', 'Actual196Certificate.trace')]:
            source = pathlib.Path(target[key + '_path'])
            destination = OUT / 'snapshots' / name
            destination.parent.mkdir(exist_ok=True)
            shutil.copyfile(source, destination)
            checked(destination, target[key])
        shutil.copyfile(B / 'lean-toolchain', OUT / 'snapshots/lean-toolchain')
        shutil.copyfile(ROOT / 'hosted_runtime/NATIVE_RUNTIME_READY.json', OUT / 'runtime_ready.json')
        phase = 'ONE_CURRENT_CONTEXT_KERNEL_AND_FRESH_AUDIT'
        official_entered = True
        result = subprocess.run([sys.executable, '-B', '-E', str(package / 'official/verify_current_context.py'),
                                 '--package', str(package), '--plan-sha256', PLAN_SHA],
                                cwd=WORKSPACE, env=environment, timeout=240)
        need(result.returncode == 0, 'Current-context verifier completed')
        report = read(OUT / 'official_report.json')
        need(report['status'] == 'PASS_CURRENT_CONTEXT_STAGES_INDEPENDENT_REVIEW_PENDING' and
             report['target_checker_invocations'] == report['fresh_audit_lean_invocations'] == 1 and
             report['source_compilations'] == 0 and report['Root_FULL_accepted'] is False,
             'Exact current stage results remain pending independent FULL review')
        completed = True
        phase = 'STAGES_COMPLETE_REVIEW_PENDING'
    except BaseException as error:
        write(OUT / 'admission_failure.json', {
            'schema': 'p196.actual196_certificate.current_context_admission.coordinator_failure.v1',
            'status': 'CURRENT_CONTEXT_ADMISSION_INCOMPLETE', 'actual': actual, 'phase': phase,
            'error_class': type(error).__name__, 'source_compilations': 0,
            'restoration_entered': restorer_entered, 'official_wrapper_entered': official_entered,
            'actual_subject_counts_require_saved_helper_receipts': True, 'automatic_retry': False,
            'current_context_accepted': False}, exclusive=True)
    finally:
        write(OUT / 'coordinator_receipt.json', {
            'schema': 'p196.actual196_certificate.current_context_admission.coordinator_receipt.v1',
            'status': 'STAGES_COMPLETE_REVIEW_PENDING' if completed else 'INCOMPLETE',
            'actual': actual, 'phase': phase, 'plan_sha256': PLAN_SHA,
            'source_compilations': 0, 'restoration_entered': restorer_entered,
            'official_wrapper_entered': official_entered, 'Root_FULL_accepted': False,
            'old_scope_reentry': False, 'P196': 'UNRESOLVED'}, exclusive=True)
        readonly_tree(OUT)
    if not completed:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
