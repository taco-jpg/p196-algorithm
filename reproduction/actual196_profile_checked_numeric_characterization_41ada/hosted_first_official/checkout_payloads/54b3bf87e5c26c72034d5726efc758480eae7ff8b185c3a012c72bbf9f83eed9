#!/usr/bin/env python3
"""First same-object official recovery for the already compiled certificate-completeness stage."""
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
ORIGINAL = ROOT / 'profile_numeric_certificate_chain/linter_repair_0001'
D = ROOT / 'profile_numeric_certificate_chain/stage0_official_recovery_0001'
STATE = D / 'hosted_first_official'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = '2198bf5947ec299a141724e35eefc205bc075fa286f8c37b10f3f03caf0932da'
REPOSITORY = 'taco-jpg/p196-algorithm'
NAMES = ('ProfileCompactCertificateCompleteness',)
COUNTS = (3,)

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


def context(package, plan, evidence):
    env = os.environ
    need(__debug__ and sys.flags.optimize == 0, 'Optimization forbidden')
    need(env.get('GITHUB_ACTIONS') == 'true' and env.get('GITHUB_REPOSITORY') == REPOSITORY and
         env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1',
         'Only the first original push attempt of this separately reviewed recovery')
    need(env.get('GITHUB_REF') == 'refs/heads/' + plan['branch'], 'Owned recovery branch')
    need(env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +
         '@refs/heads/' + plan['branch'], 'Exact recovery workflow')
    need(plan['schema'] == 'p196-certificate-stage0-official-recovery-hosted-plan-v1' and
         plan['status'] == 'BOUND_ORIGINAL_STAGE0_OBJECT_PENDING_ROOT_ACTIVATION' and
         plan['module_count'] == 1 and plan['endpoint_count'] == 3 and
         plan['maximum_new_target_compilations'] == 0 and
         plan['maximum_new_same_object_replays'] == 1 and plan['maximum_new_endpoint_audits'] == 3 and
         plan['stage1_execution_authorized'] is False,
         'One original stage-zero object, its first replay and three audits only')
    need(plan['actual_strict_acceptance'] is not None and plan['actual_original_context_intake'] is not None,
         'Both original evidence gates must have genuine published receipts')
    head = env.get('GITHUB_SHA', '')
    run_text = env.get('GITHUB_RUN_ID', '')
    need(re.fullmatch('[0-9a-f]{40}', head) is not None and run_text.isdigit(), 'Actual source and run')
    token = env.get('GH_TOKEN', '')
    need(token, 'Read-only owning repository token')
    workspace = Path(env['GITHUB_WORKSPACE']).resolve()
    need(package == workspace / plan['package'] and not package.is_relative_to(ROOT),
         'Separate immutable checkout and restoration roots')
    dispatch = load_json(package / 'dispatch.json')
    review_path = package / 'execution_review.json'
    checked(review_path, dispatch['independent_review_sha256'])
    review = load_json(review_path)
    need(dispatch['schema'] == 'p196-certificate-stage0-official-recovery-dispatch-v1' and
         dispatch['mode'] == 'FIRST_STAGE0_SAME_OBJECT_OFFICIAL_ONLY' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None,
         'Fresh exact single-parent recovery dispatch')
    need(review['status'] == 'PASS_NUMERIC_CERTIFICATE_STAGE0_OFFICIAL_RECOVERY_SOURCE_AND_EXECUTION_BOUNDARY' and
         review['runtime_actual_binding_authorized'] is True and
         type(review['maximum_new_target_compilations']) is int and review['maximum_new_target_compilations'] == 0 and
         type(review['maximum_new_same_object_replays']) is int and review['maximum_new_same_object_replays'] == 1 and
         type(review['maximum_new_endpoint_audits']) is int and review['maximum_new_endpoint_audits'] == 3 and
         review['stage1_execution_authorized'] is False and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'A new independent gate, never the superseded historical execution review')
    bindings = {
        'plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
        'source_manifest_sha256': digest(package / 'source_manifest.json'),
        'requirements_sha256': plan['requirements_sha256'],
        'restorer_sha256': plan['restorer_sha256'],
        'binding_guard_sha256': plan['binding_guard_sha256'],
        'official_plan_sha256': plan['official_plan_sha256'],
        'official_wrapper_sha256': plan['official_wrapper_sha256'],
        'helper_sha256': plan['helper_sha256'],
        'original_context_sha256': plan['original_context_sha256'],
        'strict_acceptance_sha256': plan['strict_acceptance_sha256'],
        'workflow_sha256': plan['workflow_sha256'],
        'diagnostic_sha256': plan['diagnostic_sha256'],
        'diagnostic_contract_sha256': plan['diagnostic_contract_sha256'],
        'diagnostic_budget_sha256': plan['diagnostic_budget_sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact current recovery dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-certificate-stage0-official-recovery-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}),
         'Exact unique recovery source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    named = {
        'restore_inputs.py': plan['restorer_sha256'],
        'requirements.json': plan['requirements_sha256'],
        'batch_binding.py': plan['binding_guard_sha256'],
        'expected_official_plan.json': plan['official_plan_sha256'],
        'expected_run_first_replay.py': plan['official_wrapper_sha256'],
        'run_first_replay.py.template': plan['official_template_sha256'],
        'replay_owned_module.py': plan['helper_sha256'],
        'print_retained_diagnostics.py': plan['diagnostic_sha256'],
        'diagnostic_contract.json': plan['diagnostic_contract_sha256'],
        'diagnostic_budget.json': plan['diagnostic_budget_sha256']}
    for name, pin in named.items():
        checked(package / name, pin)
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    commit = api('git/commits/' + head, token)
    need(commit['sha'] == head and [row['sha'] for row in commit['parents']] == [dispatch['expected_parent']],
         'Actual recovery source has exactly the independently reviewed parent')
    run = api('actions/runs/' + run_text, token)
    need(run['id'] == int(run_text) and run['run_attempt'] == 1 and run['head_sha'] == head and
         run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path'] and
         run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY,
         'Actual unique recovery run identity')
    listing = api('actions/runs?head_sha=' + head + '&per_page=100', token)
    need(listing['total_count'] < 100, 'Complete bounded source-run listing')
    matching = [row for row in listing['workflow_runs'] if row['head_sha'] == head and row['path'] == plan['workflow_path']]
    need(len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching),
         'No second recovery run for this source and workflow')
    observed = {
        'schema': 'p196-certificate-stage0-official-recovery-execution-context-v1',
        'status': 'EXACT_REVIEWED_STAGE0_OFFICIAL_RECOVERY_CONTEXT', 'source_commit': head,
        'original_commit': commit, 'original_run': run, 'source_run_listing': listing,
        'dispatch': dispatch, 'execution_review_sha256': digest(review_path),
        'source_manifest_sha256': digest(package / 'source_manifest.json'), 'plan_sha256': PLAN_SHA,
        'bindings': bindings, 'new_target_compilations': 0, 'official_wrapper_invocations': 0,
        'actual_official_helper_calls': 0, 'stage1_started': False}
    need(len((json.dumps(observed, indent=2) + '\n').encode('utf-8')) <= 262144,
         'Complete original recovery context fits its reviewed stdout bound before any restoration')
    dump(evidence / 'context.json', observed)
    return manifest, observed

def load_guard(package, plan):
    path = checked(package / 'batch_binding.py', plan['binding_guard_sha256'])
    spec = importlib.util.spec_from_file_location('p196_fixed_numeric_certificate_chain_binding', path)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    return guard

def materialize_source(package, plan, manifest, observed):
    need(not D.exists(), 'Fresh recovery directory; old original stage remains a separate immutable input')
    D.mkdir(parents=True)
    STATE.mkdir()
    for row in manifest['files']:
        copy_exact(package / safe_relative(row['path']), D / 'prepared_source' / row['path'],
                   row['sha256'], row['bytes'])
    for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json'):
        p = package / name
        copy_exact(p, D / 'prepared_source' / name, digest(p), p.stat().st_size)
    workspace = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    workflow = workspace / plan['workflow_path']
    copy_exact(workflow, D / 'active_workflow.yml', plan['workflow_sha256'], workflow.stat().st_size)
    dump(D / 'execution_context.json', observed)

def execute(package, evidence, state):
    checked(package / 'plan.json', PLAN_SHA)
    plan = load_json(package / 'plan.json')
    manifest, observed = context(package, plan, evidence)
    state['phase'] = 'FRESH_RECOVERY_SOURCE_MATERIALIZATION'
    materialize_source(package, plan, manifest, observed)
    prepared = D / 'prepared_source'
    checked(prepared / 'restore_inputs.py', plan['restorer_sha256'])
    requirements = load_json(prepared / 'requirements.json')
    need(requirements['status'] == 'EXACT_ORIGINAL_STAGE0_INPUTS_AND_CUSTODY_BOUND' and
         requirements['pending_original_context_custody'] == [] and
         len(requirements['destinations']) == requirements['required_paths'] == plan['restoration_paths'] and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['restoration_payloads'] and
         requirements['original_strict_protected_paths'] == 2513 and
         requirements['original_official_plan_files'] == 2523 and
         requirements['compiled_target_restored_without_recompile'] is True,
         'All original protections and the actual selected context are bound')
    state['phase'] = 'ONE_EXACT_ORIGINAL_INPUT_RESTORATION'
    restore_env = dict(os.environ)
    restore_env.pop('PYTHONOPTIMIZE', None)
    state['restoration_helper_invocations'] = 1
    child([sys.executable, '-B', '-E', str(prepared / 'restore_inputs.py'), '--package', str(prepared)],
          STATE / 'restoration_driver.log', 1800, restore_env)
    restored = load_json(STATE / 'restored_inputs.json')
    required = {row['path']: row['sha256'] for row in requirements['destinations']}
    need(len(required) == len(requirements['destinations']) and
         restored['status'] == 'EXACT_ORIGINAL_STAGE0_INPUTS_RESTORED' and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         restored['source_object_import_pairs'] == 86 and restored['restored_files'] == required,
         'Exact original bytes restored once with no target compilation')
    guard = load_guard(prepared, plan)
    guard.recovery_authority()
    accepted, inventory, inputs, binding = guard.base_dependencies()
    need(len(accepted) == 86, 'Only the actual accepted eighty-six dependencies')
    original_plan_path = ORIGINAL / 'stages/00_ProfileCompactCertificateCompleteness/official_gate/plan.json'
    original_plan = load_json(checked(original_plan_path, plan['original_official_plan_sha256']))
    official_plan = load_json(checked(prepared / 'expected_official_plan.json', plan['official_plan_sha256']))
    row = official_plan['modules'][0]
    need(official_plan['module_count'] == 1 and official_plan['endpoint_count'] == 3 and
         official_plan['stage_index'] == 0 and row['name'] == NAMES[0] and
         official_plan['accepted_module_pins'] == accepted,
         'Original compiled stage-zero scope only')
    guard.exact(row, original_plan['modules'][0], 'Same original source, object and strict evidence descriptors')
    cr = load_json(checked(ROOT / row['compile_receipt'], plan['original_compile_receipt_sha256'], 1111241))
    need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0 and
         cr['object_sha256'] == row['object_sha256'] == plan['original_object_sha256'] and
         cr['object_bytes'] == row['object_bytes'] == 128520 and
         cr['protected_inputs_before'] == cr['protected_inputs_after'] and
         len(cr['protected_inputs_before']) == 2513, 'Original strict success is reused without a compiler call')
    original_before = {}
    for path, pin in original_plan['files'].items():
        checked(ROOT / safe_relative(path), pin['sha256'], pin['bytes'])
        original_before[path] = pin['sha256']
    need(len(original_before) == 2523, 'Every original official protection remains unchanged')
    dump(D / 'original_protection_validation.json', {
        'schema': 'p196-certificate-stage0-original-input-preservation-check-v1',
        'status': 'PASS_EXACT_ORIGINAL_INPUTS_BEFORE_FIRST_OFFICIAL_PROOF',
        'original_compile_receipt_sha256': plan['original_compile_receipt_sha256'],
        'original_official_plan_sha256': plan['original_official_plan_sha256'],
        'original_context_sha256': plan['original_context_sha256'],
        'original_object_sha256': plan['original_object_sha256'],
        'original_compile_protection_entries': 2513, 'original_official_plan_files': 2523,
        'restored_paths': len(required), 'all_original_files_unchanged': True,
        'new_target_compilations': 0, 'official_wrapper_invocations': 0, 'stage1_started': False})
    gate = D / 'official_gate'
    need(not gate.exists(), 'Fresh first-proof recovery gate')
    gate.mkdir()
    for source, target, pin in (
        ('expected_official_plan.json', 'plan.json', plan['official_plan_sha256']),
        ('expected_run_first_replay.py', 'run_first_replay.py', plan['official_wrapper_sha256']),
        ('replay_owned_module.py', 'replay_owned_module.py', plan['helper_sha256'])):
        path = prepared / source
        copy_exact(path, gate / target, pin, path.stat().st_size)
    dump(gate / 'metadata_binding.json', {
        'schema': 'p196-certificate-stage0-official-recovery-exact-copy-binding-v1',
        'status': 'EXACT_PREPUBLISHED_PLAN_WRAPPER_AND_SAME_ORIGINAL_OBJECT',
        'not_an_independent_review': True,
        'source_commit': observed['source_commit'], 'hosted_plan_sha256': PLAN_SHA,
        'execution_review_sha256': observed['execution_review_sha256'],
        'official_plan_sha256': plan['official_plan_sha256'],
        'official_wrapper_sha256': plan['official_wrapper_sha256'],
        'helper_sha256': plan['helper_sha256'],
        'original_source_commit': plan['original_source_commit'], 'original_run_id': plan['original_run_id'],
        'original_compile_receipt_sha256': plan['original_compile_receipt_sha256'],
        'original_object_sha256': plan['original_object_sha256'],
        'new_target_compilations': 0, 'old_import_compiles': 0, 'official_wrapper_invocations': 0})
    guard.require_official_authorization(0, official_plan, gate / 'run_first_replay.py')
    need(not (gate / 'invocations').exists() and not (gate / 'transport_kernel_verification').exists(),
         'No earlier official operation in this fresh recovery')
    dump(D / 'official_invocation_started.json', {
        'status': 'FIRST_STAGE0_SAME_OBJECT_OFFICIAL_RECOVERY_STARTING',
        'module': row['module'], 'original_object_sha256': row['object_sha256'],
        'official_plan_sha256': plan['official_plan_sha256'],
        'wrapper_sha256': plan['official_wrapper_sha256'], 'helper_sha256': plan['helper_sha256'],
        'new_target_compilations': 0, 'official_wrapper_invocations': 1,
        'actual_official_helper_calls': None, 'old_import_replays': 0, 'stage1_started': False})
    state['phase'] = 'FIRST_STAGE0_SAME_OBJECT_OFFICIAL_REPLAY_AND_THREE_AUDITS'
    state['official_wrapper_invocations'] = 1
    state['actual_official_helper_calls'] = None
    child([sys.executable, '-B', '-E', str(gate / 'run_first_replay.py'), NAMES[0]],
          D / 'official_wrapper.log', 2600, sanitized_environment())
    rp = gate / 'transport_kernel_verification' / NAMES[0] / 'attempt_0001/receipt.json'
    ip = gate / 'invocations' / (NAMES[0] + '.json')
    receipt, invocation = load_json(rp), load_json(ip)
    need(invocation['official_receipt_sha256'] == digest(rp) and
         invocation['plan_sha256'] == plan['official_plan_sha256'] and
         invocation['wrapper_sha256'] == plan['official_wrapper_sha256'] and
         invocation['helper_sha256'] == plan['helper_sha256'],
         'Actual result uses the separately reviewed recovery wrapper and helper')
    endpoints = [row['namespace'] + '.' + endpoint for endpoint in row['endpoints']]
    closure = official_plan['closures'][NAMES[0]]
    need(len(closure) == 87, 'Exact original eighty-seven-module same-object closure')
    observed_axioms = guard.check_official(row['module'], closure, endpoints, receipt, invocation,
        rp.parent / 'official_kernel_replay.log', rp.parent / 'imported_axiom_audit.log',
        rp.parent / 'AxiomAudit.lean')
    need(len(invocation['protected_before']) == plan['expected_official_protection_keys'] and
         invocation['protected_before'] == invocation['protected_after'],
         'Complete original and recovery protection map before and after proof')
    for path, pin in guard.original_map(invocation['protected_before']).items():
        checked(Path(path), pin)
    for path, pin in original_before.items():
        need(invocation['protected_before'].get(path) == pin and digest(ROOT / path) == pin,
             'All original 2523 protections preserved through the first official proof')
    checked(ROOT / row['object'], row['object_sha256'], row['object_bytes'])
    checked(ROOT / row['compile_receipt'], plan['original_compile_receipt_sha256'], 1111241)
    state.update(phase='ORIGINAL_STAGE0_OFFICIAL_COMPLETE', actual_official_helper_calls=1,
                 completed_same_object_replays=1, completed_endpoint_audits=3)
    dump(D / 'verified_report.json', {
        'schema': 'p196-certificate-stage0-original-same-object-official-recovery-result-v1',
        'status': 'PASS_FIRST_STAGE0_OFFICIAL_PENDING_INDEPENDENT_ORIGINAL_EVIDENCE_REVIEW',
        'independent_acceptance': None, 'module_count': 1, 'endpoint_count': 3,
        'module': row['module'], 'source_commit': observed['source_commit'],
        'run_id': observed['original_run']['id'], 'attempt': 1,
        'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
        'object_bytes': row['object_bytes'], 'original_source_commit': plan['original_source_commit'],
        'original_run_id': plan['original_run_id'], 'original_job_id': plan['original_job_id'],
        'original_attempt': 1, 'original_compile_receipt_sha256': plan['original_compile_receipt_sha256'],
        'original_official_plan_sha256': plan['original_official_plan_sha256'],
        'original_failed_wrapper_sha256': plan['original_failed_wrapper_sha256'],
        'actual_strict_acceptance_sha256': plan['strict_acceptance_sha256'],
        'original_context_sha256': plan['original_context_sha256'],
        'hosted_plan_sha256': PLAN_SHA, 'execution_review_sha256': observed['execution_review_sha256'],
        'official_plan_sha256': plan['official_plan_sha256'],
        'wrapper_sha256': plan['official_wrapper_sha256'], 'helper_sha256': plan['helper_sha256'],
        'official_receipt': str(rp.relative_to(ROOT)), 'official_receipt_sha256': digest(rp),
        'invocation': str(ip.relative_to(ROOT)), 'invocation_sha256': digest(ip),
        'kernel_log_sha256': digest(rp.parent / 'official_kernel_replay.log'),
        'audit_log_sha256': digest(rp.parent / 'imported_axiom_audit.log'),
        'audit_query_sha256': digest(rp.parent / 'AxiomAudit.lean'),
        'ordered_axiom_audit': observed_axioms, 'closure_modules': 87, 'accepted_dependency_modules': 86,
        'original_compile_protection_entries': 2513, 'original_official_plan_files': 2523,
        'official_protection_entries': len(invocation['protected_before']),
        'all_original_protections_unchanged': True, 'original_successful_compilation_reused': True,
        'new_target_compilations': 0, 'old_import_compiles': 0, 'old_proof_replays': 0,
        'actual_official_helper_calls': 1, 'same_object_official_replays': 1,
        'fresh_endpoint_audits': 3, 'stage1_started': False, 'runtime_restorations': 1,
        'solver_calls': 0, 'native_queries': 0, 'P196': 'UNRESOLVED'})

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    need(re.fullmatch('[0-9a-f]{64}', PLAN_SHA) is not None, 'Inert recovery cannot execute before actual source binding')
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'Never repeat this original recovery execution')
    evidence.mkdir()
    state = {'phase': 'SOURCE_AND_DISPATCH_PREFLIGHT', 'stage_index': 0,
             'new_target_compilations': 0, 'restoration_helper_invocations': 0,
             'official_wrapper_invocations': 0, 'actual_official_helper_calls': 0,
             'completed_same_object_replays': 0, 'completed_endpoint_audits': 0, 'stage1_started': False}
    try:
        execute(package, evidence, state)
        dump(evidence / 'completion.json', {
            'status': 'STAGE0_OFFICIAL_RECOVERY_COMPLETE_PENDING_INDEPENDENT_READBACK', **state,
            'verified_report_sha256': digest(D / 'verified_report.json'),
            'old_import_compiles': 0, 'old_proof_replays': 0, 'native_queries': 0})
    except BaseException as error:
        dump(evidence / 'failure.json', {
            'status': 'INCOMPLETE_ORIGINAL_RECOVERY_PRESERVED', **state,
            'error_class': type(error).__name__,
            'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,
            'old_import_compiles': 0, 'old_proof_replays': 0, 'native_queries': 0,
            'no_automatic_retry': True, 'successful_stages_must_never_repeat': True,
            'actual_proof_status_requires_original_retained_receipts': True})
        raise RuntimeError('Stage-zero recovery stopped; retain original evidence without retry') from None

if __name__ == '__main__':
    main()
