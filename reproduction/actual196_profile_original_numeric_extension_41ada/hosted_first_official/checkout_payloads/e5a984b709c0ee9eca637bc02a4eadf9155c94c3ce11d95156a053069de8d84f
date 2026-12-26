#!/usr/bin/env python3
"""Restore retained Compact bytes and run only its pending first same-object official verification."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.request
import urllib.error

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_compact_transition_separator/official_recovery1'
STATE = D / 'hosted_official_recovery'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = '89e9455b8a55cb47f9e16f381b7d66332ffba60787906208fbbb9688b92805be'
REPOSITORY = 'taco-jpg/p196-algorithm'
NAMES = ('ProfileCompactTransitionSeparator',)
COUNTS = (2,)

def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def checked(path, pin, size=None):
    need(path.is_file() and not path.is_symlink(), 'Regular pinned file required')
    need(size is None or path.stat().st_size == size, 'Pinned size differs')
    need(digest(path) == pin, 'Pinned digest differs')
    return path


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())


def load_json(path, pin=None):
    if pin is not None:
        checked(path, pin)
    return json.loads(path.read_bytes())


def safe_relative(name):
    path = Path(name)
    need(not path.is_absolute() and path.parts and '..' not in path.parts and
         '\\' not in name and path.as_posix() == name, 'Canonical relative path')
    return path


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api(relative, token):
    need(relative.startswith(('git/commits/', 'actions/runs')), 'Only dispatch metadata API')
    request = urllib.request.Request(
        'https://api.github.com/repos/' + REPOSITORY + '/' + relative,
        headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'})
    with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as response:
        raw = response.read((8 << 20) + 1)
    need(len(raw) <= (8 << 20), 'Bounded metadata response')
    return json.loads(raw)


def copy_exact(source, target, pin, size):
    checked(source, pin, size)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.parent.resolve().is_relative_to(ROOT), 'Owned materialization destination')
    if target.exists():
        checked(target, pin, size)
        return
    need(not target.is_symlink(), 'No dangling destination link')
    with source.open('rb') as incoming, target.open('xb') as outgoing:
        shutil.copyfileobj(incoming, outgoing, length=1 << 20)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    checked(target, pin, size)


def sanitized_environment():
    return {key: value for key, value in os.environ.items()
            if key not in {'GH_TOKEN', 'GITHUB_TOKEN', 'PYTHONOPTIMIZE'}}


def child(command, log_path, timeout, env):
    with log_path.open('xb') as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                                cwd=ROOT, env=env, timeout=timeout)
        log.flush()
        os.fsync(log.fileno())
    need(result.returncode == 0, 'Owned child returned nonzero; original log retained')


ORIGINAL = ROOT / 'profile_compact_transition_separator/repair1_verification'
STAGE = ORIGINAL / 'stages/00_ProfileCompactTransitionSeparator'
GATE = STAGE / 'official_gate'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'
ORIGINAL_PLAN_SHA = '77553dc08ec12ef1a9eec26cda19f4b8430dc3c453603ad1ce57deca54a6f490'
ORIGINAL_COMPILE_SHA = '61ff6dc3da0975f51fcb35139109b21e48983839cec5ab13ef42bf6dd945ab8b'
ORIGINAL_OBJECT_SHA = '3a5b1444ceb2268b59c54b358354f1f8f6f88dde8a3852ddc687338556fd6ddd'

def selected(value, keys):
    need(type(keys) is list and keys and all(type(k) is str for k in keys), 'Explicit original acceptance selector')
    for key in keys:
        need(type(value) is dict and key in value, 'Original acceptance field exists')
        value = value[key]
    return value

def context(package, plan, evidence):
    env = os.environ
    need(__debug__ and sys.flags.optimize == 0, 'Optimization forbidden')
    need(plan['schema'] == 'p196-compact-same-object-official-recovery-plan-v1' and
         plan['status'] == 'BOUND_ORIGINAL_COMPILED_ACCEPTANCE_PENDING_ROOT_ACTIVATION',
         'Original compiled-only acceptance must be bound before any restoration')
    acceptance_row = plan['original_compile_acceptance']
    need(type(acceptance_row) is dict, 'No recovery from a pending independent original acceptance')
    acceptance_path = checked(package / safe_relative(acceptance_row['path']),
                              acceptance_row['sha256'], acceptance_row['bytes'])
    acceptance = load_json(acceptance_path)
    expected_acceptance = {
        'status': acceptance_row['status'],
        'primary_sha256': '9a58e3806f6cb977c08846313f8785da871e21608bfb9cecc386195f3bf704f1',
        'source_sha256': '2be3a1042e72b0680d4ec9cafa1934b4bf70873a96dd33f4785d893bae6bea76',
        'object_sha256': ORIGINAL_OBJECT_SHA, 'compile_receipt_sha256': ORIGINAL_COMPILE_SHA}
    need(acceptance_row['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_STRICT_COMPILE' and
         set(acceptance_row['selectors']) == set(expected_acceptance), 'Actual independent original acceptance roles')
    for role, value in expected_acceptance.items():
        need(selected(acceptance, acceptance_row['selectors'][role]) == value,
             'Exact original compiled-only acceptance: ' + role)
    need(env.get('GITHUB_ACTIONS') == 'true' and env.get('GITHUB_REPOSITORY') == REPOSITORY and
         env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1',
         'Only the first original hosted recovery attempt')
    need(env.get('GITHUB_REF') == 'refs/heads/' + plan['branch'] and
         env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +
         '@refs/heads/' + plan['branch'], 'Exact reviewed recovery branch and workflow')
    need(plan['module_count'] == 1 and plan['endpoint_count'] == 2 and
         plan['module'] == MODULE and plan['accepted_dependency_modules'] == 84 and
         plan['complete_target_closure'] == 85 and plan['compile_calls_allowed'] == 0 and
         plan['official_helper_calls_allowed'] == 1 and
         plan['old_proof_replays_allowed'] == plan['native_queries_allowed'] == 0,
         'Only one pending same-object replay and two fresh ordered audits')
    head, run_text = env.get('GITHUB_SHA', ''), env.get('GITHUB_RUN_ID', '')
    need(re.fullmatch('[0-9a-f]{40}', head) is not None and run_text.isdigit(), 'Actual recovery source and run')
    token = env.get('GH_TOKEN', '')
    need(token, 'Read-only owning repository token')
    workspace = Path(env['GITHUB_WORKSPACE']).resolve()
    need(package == workspace / plan['package'] and not package.is_relative_to(ROOT),
         'Separate immutable checkout and exact restoration roots')
    dispatch = load_json(package / 'dispatch.json')
    review_path = checked(package / 'execution_review.json', dispatch['independent_review_sha256'])
    review = load_json(review_path)
    need(dispatch['schema'] == 'p196-compact-same-object-official-recovery-dispatch-v1' and
         dispatch['mode'] == 'OFFICIAL_ONLY_RETAINED_COMPILED_OBJECT' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None,
         'Exact independently reviewed recovery dispatch')
    need(review['status'] == 'PASS_COMPACT_SAME_OBJECT_RECOVERY_EXECUTION_BOUNDARY' and
         review['same_object_only'] is True and review['compile_calls_allowed'] == 0 and
         review['official_helper_calls_allowed'] == 1 and review['fresh_endpoint_audits'] == 2 and
         review['old_proof_replays_allowed'] == review['native_queries_allowed'] == 0,
         'Fresh independent authorization; no compile or accepted-proof replay')
    bindings = {
        'plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
        'source_manifest_sha256': digest(package / 'source_manifest.json'),
        'requirements_sha256': plan['requirements_sha256'], 'restorer_sha256': plan['restorer_sha256'],
        'recovery_guard_sha256': plan['recovery_guard_sha256'], 'wrapper_sha256': plan['wrapper_sha256'],
        'workflow_sha256': plan['workflow_sha256'], 'helper_sha256': plan['helper_sha256'],
        'printer_sha256': plan['printer_sha256'],
        'original_plan_sha256': ORIGINAL_PLAN_SHA,
        'original_wrapper_sha256': plan['original_wrapper_sha256'],
        'original_authorization_sha256': plan['original_authorization_sha256'],
        'original_compile_receipt_sha256': ORIGINAL_COMPILE_SHA,
        'original_object_sha256': ORIGINAL_OBJECT_SHA,
        'original_compile_acceptance_sha256': acceptance_row['sha256'],
        'expected_original_protected_map_sha256': plan['expected_original_protected_map_sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact named-file recovery binding: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-compact-same-object-official-recovery-source-manifest-v1' and
         len(manifest['files']) == len({r['path'] for r in manifest['files']}), 'Unique frozen recovery source inventory')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    direct_pins = {
        'requirements.json': 'requirements_sha256', 'restore_inputs.py': 'restorer_sha256',
        'recovery_binding.py': 'recovery_guard_sha256', 'run_first_replay.py': 'wrapper_sha256',
        'print_retained_diagnostics.py': 'printer_sha256',
        'expected_original_protected_map.json': 'expected_original_protected_map_sha256'}
    for name, field in direct_pins.items():
        checked(package / name, plan[field])
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    commit = api('git/commits/' + head, token)
    need(commit['sha'] == head and [r['sha'] for r in commit['parents']] == [dispatch['expected_parent']],
         'Actual recovery commit has exactly the reviewed parent')
    run = api('actions/runs/' + run_text, token)
    need(run['id'] == int(run_text) and run['run_attempt'] == 1 and run['head_sha'] == head and
         run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path'] and
         run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY, 'Actual first recovery identity')
    listing = api('actions/runs?head_sha=' + head + '&per_page=100', token)
    need(listing['total_count'] < 100, 'Complete bounded source-run listing')
    matching = [r for r in listing['workflow_runs'] if r['head_sha'] == head and r['path'] == plan['workflow_path']]
    need(len(matching) <= 1 and all(r['id'] == int(run_text) for r in matching), 'No duplicate recovery run')
    observed = {
        'status': 'EXACT_REVIEWED_COMPACT_OFFICIAL_ONLY_RECOVERY_CONTEXT',
        'source_commit': head, 'original_commit': commit, 'original_run': run, 'source_run_listing': listing,
        'dispatch': dispatch, 'dispatch_sha256': digest(package / 'dispatch.json'),
        'execution_review_sha256': digest(review_path), 'source_manifest_sha256': digest(package / 'source_manifest.json'),
        'plan_sha256': PLAN_SHA, 'bindings': bindings, 'compile_calls': 0,
        'official_helper_calls': 0, 'old_proof_replays': 0}
    dump(evidence / 'context.json', observed)
    return manifest, observed

def materialize_source(package, plan, manifest, observed):
    need(not D.exists() and not ORIGINAL.exists(), 'Fresh recovery and retained-original destination roots')
    target = BASE.joinpath(*MODULE.split('.')).with_suffix('.lean')
    need(not target.exists() and not target.with_suffix('.olean').exists(), 'No existing target bytes to replace')
    D.mkdir(parents=True)
    STATE.mkdir()
    for row in manifest['files']:
        copy_exact(package / safe_relative(row['path']), D / 'prepared_source' / row['path'],
                   row['sha256'], row['bytes'])
    for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json'):
        path = package / name
        copy_exact(path, D / 'prepared_source' / name, digest(path), path.stat().st_size)
    bound = plan['original_compile_acceptance']
    source = package / safe_relative(bound['path'])
    copy_exact(source, D / 'prepared_source' / bound['path'], bound['sha256'], bound['bytes'])
    dump(D / 'execution_context.json', observed)
    dump(D / 'recovery_started.json', {
        'status': 'REVIEWED_OFFICIAL_ONLY_RECOVERY_STARTED',
        'plan_sha256': PLAN_SHA, 'original_plan_sha256': ORIGINAL_PLAN_SHA,
        'original_compile_receipt_sha256': ORIGINAL_COMPILE_SHA, 'original_object_sha256': ORIGINAL_OBJECT_SHA,
        'compile_calls': 0, 'official_wrapper_calls': 0, 'official_helper_calls': 0,
        'old_proof_replays': 0, 'native_queries': 0})

def complete_protection(package, plan, manifest):
    requirements = load_json(package / 'requirements.json', plan['requirements_sha256'])
    need(requirements['required_paths'] == len(requirements['destinations']) == 1732 and
         requirements['distinct_payloads'] == len(requirements['contents']) == 1142,
         'Every original strict pin plus the declared original failure evidence')
    rows = list(requirements['destinations'])
    for row in manifest['files']:
        rows.append({'path': str(D / 'prepared_source' / row['path']),
                     'sha256': row['sha256'], 'bytes': row['bytes']})
    for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json'):
        path = D / 'prepared_source' / name
        rows.append({'path': str(path), 'sha256': digest(path), 'bytes': path.stat().st_size})
    bound = plan['original_compile_acceptance']
    rows.append({'path': str(D / 'prepared_source' / bound['path']), 'sha256': bound['sha256'], 'bytes': bound['bytes']})
    for path in (D / 'execution_context.json', D / 'hosted_runtime/NATIVE_RUNTIME_READY.json',
                 STATE / 'runtime_layout_receipt.json', D / 'recovery_started.json'):
        rows.append({'path': str(path), 'sha256': digest(path), 'bytes': path.stat().st_size})
    out = {}
    for row in rows:
        path = Path(row['path'])
        need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts,
             'Owned exact protection destination')
        checked(path, row['sha256'], row['bytes'])
        need(str(path) not in out or out[str(path)] == row['sha256'], 'No conflicting protection aliases')
        out[str(path)] = row['sha256']
    return out

def execute(package, evidence, state):
    checked(package / 'plan.json', PLAN_SHA)
    plan = load_json(package / 'plan.json')
    state['phase'] = 'SOURCE_AND_DISPATCH_PREFLIGHT'
    manifest, observed = context(package, plan, evidence)
    materialize_source(package, plan, manifest, observed)
    state['phase'] = 'EXACT_ORIGINAL_INPUT_RESTORATION'
    state['restoration_calls'] = 1
    restorer_env = sanitized_environment()
    restorer_env['GH_TOKEN'] = os.environ['GH_TOKEN']
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 5400, restorer_env)
    restored = load_json(STATE / 'restored_inputs.json')
    requirements = load_json(package / 'requirements.json')
    expected_restored = {r['path']: r['sha256'] for r in requirements['destinations']}
    need(restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['restored_files'] == expected_restored and
         restored['p196_compilations'] == restored['p196_replays'] == 0,
         'All retained original inputs restored without proof execution')
    checked(GATE / 'plan.json', ORIGINAL_PLAN_SHA, 431047)
    original_plan = load_json(GATE / 'plan.json')
    need(len(original_plan['files']) == 1720 and original_plan['module_count'] == 1 and
         original_plan['endpoint_count'] == 2 and len(original_plan['accepted_module_pins']) == 84 and
         len(original_plan['closures']['ProfileCompactTransitionSeparator']) == 85,
         'Original strict official plan unchanged')
    checked(GATE / 'run_first_replay.py', plan['original_wrapper_sha256'], 25879)
    checked(GATE / 'batch_stage_authorization.json', plan['original_authorization_sha256'], 752)
    checked(GATE / 'replay_owned_module.py', plan['helper_sha256'])
    history = GATE / 'transport_kernel_verification/ProfileCompactTransitionSeparator'
    invocation_path = GATE / 'invocations/ProfileCompactTransitionSeparator.json'
    need(not (GATE / 'transport_kernel_verification').exists() and not (GATE / 'invocations').exists(),
         'The original failed wrapper never dispatched a helper; refuse any existing helper history')
    before = complete_protection(package, plan, manifest)
    wrapper = checked(D / 'prepared_source/run_first_replay.py', plan['wrapper_sha256'])
    guard_path = checked(D / 'prepared_source/recovery_binding.py', plan['recovery_guard_sha256'])
    spec = importlib.util.spec_from_file_location('p196_compact_same_object_recovery_binding', guard_path)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    state['phase'] = 'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_AND_TWO_AUDITS'
    dump(D / 'official_wrapper_started.json', {
        'status': 'FIRST_CORRECTED_WRAPPER_DISPATCH',
        'wrapper_sha256': plan['wrapper_sha256'], 'original_plan_sha256': ORIGINAL_PLAN_SHA,
        'original_object_sha256': ORIGINAL_OBJECT_SHA, 'compile_calls': 0,
        'official_wrapper_calls': 1, 'official_helper_calls': None,
        'helper_dispatch_status': 'UNKNOWN_UNTIL_ORIGINAL_HELPER_EVIDENCE',
        'old_proof_replays': 0, 'native_queries': 0})
    state['official_wrapper_calls'] = 1
    state['official_helper_calls'] = None
    child([sys.executable, '-B', '-E', str(wrapper), 'ProfileCompactTransitionSeparator'],
          D / 'official_wrapper.log', 2600, sanitized_environment())
    receipt_path = history / 'attempt_0001/receipt.json'
    receipt, invocation = load_json(receipt_path), load_json(invocation_path)
    need(invocation['official_receipt_sha256'] == digest(receipt_path) and
         invocation['plan_sha256'] == ORIGINAL_PLAN_SHA and
         invocation['wrapper_sha256'] == plan['wrapper_sha256'], 'Genuine corrected-wrapper result identity')
    row = original_plan['modules'][0]
    endpoints = [row['namespace'] + '.' + e for e in row['endpoints']]
    closure = original_plan['closures']['ProfileCompactTransitionSeparator']
    axioms = guard.check_official(MODULE, closure, endpoints, receipt, invocation,
        receipt_path.parent / 'official_kernel_replay.log',
        receipt_path.parent / 'imported_axiom_audit.log', receipt_path.parent / 'AxiomAudit.lean')
    expected = load_json(package / 'expected_original_protected_map.json',
                         plan['expected_original_protected_map_sha256'])
    need(invocation['protected_before'] == invocation['protected_after'] == expected and len(expected) == 1888,
         'All 1720 relative pins and 168 absolute imported-pair spellings unchanged')
    after = complete_protection(package, plan, manifest)
    need(before == after, 'Original evidence and every new recovery source remain unchanged')
    state['official_helper_calls'] = 1
    state['fresh_endpoint_audits'] = 2
    state['phase'] = 'ORIGINAL_SAME_OBJECT_VERIFICATION_COMPLETE'
    report = {
        'schema': 'p196-compact-original-same-object-official-recovery-result-v1',
        'status': 'FULL_KERNEL_PASS_ONE_MODULE_TWO_ENDPOINTS',
        'independent_acceptance': 'PENDING_ORIGINAL_RESULT_REVIEW',
        'provider': {'head': observed['source_commit'], 'run_id': observed['original_run']['id'],
                     'attempt': observed['original_run']['run_attempt']},
        'original_compile_run_id': 51834679383, 'original_compile_job_id': 160251290043,
        'original_compile_source': 'c3e49d72d80b7e64ad46624290da422532ba4418',
        'original_compile_receipt_sha256': ORIGINAL_COMPILE_SHA,
        'original_object_sha256': ORIGINAL_OBJECT_SHA, 'original_object_bytes': 72152,
        'original_plan_sha256': ORIGINAL_PLAN_SHA,
        'original_authorization_sha256': plan['original_authorization_sha256'],
        'original_failed_wrapper_sha256': plan['original_wrapper_sha256'],
        'recovery_wrapper_sha256': plan['wrapper_sha256'],
        'recovery_guard_sha256': plan['recovery_guard_sha256'],
        'recovery_plan_sha256': PLAN_SHA,
        'original_compiled_acceptance_sha256': plan['original_compile_acceptance']['sha256'],
        'independent_execution_review_sha256': observed['execution_review_sha256'],
        'module': MODULE, 'module_count': 1, 'endpoint_count': 2,
        'accepted_dependency_modules': 84, 'target_closure': 85,
        'official_receipt_sha256': digest(receipt_path),
        'invocation_receipt_sha256': digest(invocation_path),
        'ordered_axiom_audit': axioms,
        'original_protected_key_count': len(expected),
        'complete_recovery_protected_before': before, 'complete_recovery_protected_after': after,
        'protected_inputs_unchanged': True, 'source_recompile': False,
        'compile_calls': 0, 'official_wrapper_calls': 1, 'official_helper_calls': 1,
        'fresh_kernel_replays': 1, 'fresh_endpoint_audits': 2,
        'old_import_compiles': 0, 'old_proof_replays': 0, 'Characterization_calls': 0,
        'native_queries': 0, 'solver_calls': 0}
    dump(D / 'official_recovery_report.json', report)
    print(json.dumps({'status': report['status'], 'report_sha256': digest(D / 'official_recovery_report.json'),
                      'official_receipt_sha256': digest(receipt_path),
                      'invocation_receipt_sha256': digest(invocation_path)}), flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'One recovery coordinator invocation')
    evidence.mkdir()
    state = {'phase': 'NOT_STARTED', 'restoration_calls': 0, 'compile_calls': 0,
             'official_wrapper_calls': 0, 'official_helper_calls': 0, 'fresh_endpoint_audits': 0,
             'old_import_compiles': 0, 'old_proof_replays': 0, 'Characterization_calls': 0,
             'native_queries': 0, 'solver_calls': 0}
    try:
        execute(package, evidence, state)
    except BaseException as error:
        failure = {'status': 'INCOMPLETE_OR_FAILED_PRESERVE_ORIGINALS',
                   'error_class': type(error).__name__, **state}
        if type(error) is RuntimeError:
            failure['owned_precondition_message'] = str(error)[:600]
        if isinstance(error, urllib.error.HTTPError):
            failure['http_status'] = error.code if type(error.code) is int and 100 <= error.code <= 599 else None
            failure['bounded_decimal_headers'] = {}
            for name in ('x-ratelimit-limit', 'x-ratelimit-remaining', 'x-ratelimit-used', 'x-ratelimit-reset', 'retry-after'):
                value = error.headers.get(name) if error.headers is not None else None
                if type(value) is str and re.fullmatch('[0-9]{1,20}', value):
                    failure['bounded_decimal_headers'][name] = value
        dump(evidence / 'failure.json', failure)
        raise RuntimeError('Recovery incomplete; original logs and safe stage metadata are retained') from None

if __name__ == '__main__':
    main()
