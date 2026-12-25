#!/usr/bin/env python3
"""One reviewed hosted first compile; official verification remains a separate task."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.request

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_reach_depth/compile_repair_0001'
STATE = D / 'hosted_first_compile'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
STAGING = Path('/tmp/p196_profile_reach_depth_compile_repair_0001_staging')
PLAN_SHA = '30ed59d2869eb3f19a34670e34b24c79947a5678dc85d72342c093778ad9e089'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth'
GROUP = 'ProfileReachDepth'
TARGET = BASE.joinpath(*MODULE.split('.')).with_suffix('.lean')
REPOSITORY = 'taco-jpg/p196-algorithm'

class OwnedValidationFailure(RuntimeError):
    """Only need() raises this with reviewed local validation labels."""
    pass

def safe_owned_need_message(error):
    if type(error) is not OwnedValidationFailure or len(error.args) != 1:
        return None
    message = error.args[0]
    if (type(message) is not str or len(message) > 200 or
            re.fullmatch(r'[A-Za-z0-9 .,:;_()/+-]+', message) is None or
            any(marker in message for marker in
                ('://', 'Authorization', 'Bearer ', 'github_pat_', 'ghp_', 'gho_', 'ghu_', 'ghs_', 'ghr_'))):
        return None
    return message

def need(ok, message):
    if not ok:
        raise OwnedValidationFailure(message)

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

def imported(text):
    result = []
    for line in text.splitlines():
        if line.startswith('import '):
            result.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    return result

def old_snapshot(inputs):
    rows = inputs['protected_files']
    need(len(rows) == len({row['path'] for row in rows}) == 819, 'Original 819 entries')
    result = {}
    for row in rows:
        path = Path(row['path'])
        need(path.is_absolute() and path.is_relative_to(ROOT), 'Protected original absolute path')
        checked(path, row['sha256'])
        result[str(path)] = row['sha256']
    return result

def installed_closure(inventory, source, old):
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    need(len(rows) == len(by_name) == inventory['accepted_dependency_modules'] == 79 and
         inventory['prospective_total_module_closure'] == 80 and inventory['module'] == MODULE,
         'Actual 79-import inventory')
    direct = imported(source.read_text())
    need(direct == inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness'], 'Exact new direct import')
    observed = {}
    for name, row in by_name.items():
        sp = ROOT / safe_relative(row['source'])
        op = ROOT / safe_relative(row['object'])
        checked(sp, row['source_sha256'], row['source_bytes'])
        checked(op, row['object_sha256'], row['object_bytes'])
        with op.open('rb') as stream:
            need(stream.read(5) == b'olean', 'Genuine imported object magic')
        need(old[str(sp)] == row['source_sha256'] and old[str(op)] == row['object_sha256'],
             'Every imported pair is in the unchanged original protection map')
        need(imported(sp.read_text()) == row['direct_p196_imports'], 'Actual direct import graph')
        observed[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    reached, todo = set(), list(direct)
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'No missing imported dependency')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached, 'Exact transitive closure, no count inference')
    return observed

def copy_exact(source, target, pin, size):
    checked(source, pin, size)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.parent.resolve().is_relative_to(ROOT) or
         target.parent == Path('/tmp/p196_depth_repair_compile_operations_independent_review'),
         'Owned materialization destination')
    if target.exists():
        checked(target, pin, size)
        return
    need(not target.is_symlink(), 'No dangling destination link')
    with source.open('rb') as incoming, target.open('xb') as outgoing:
        shutil.copyfileobj(incoming, outgoing, length=1 << 20)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    checked(target, pin, size)

def context(package, plan, evidence):
    env = os.environ
    need(__debug__ and sys.flags.optimize == 0, 'Optimization forbidden')
    need(env.get('GITHUB_ACTIONS') == 'true' and env.get('GITHUB_REPOSITORY') == REPOSITORY and
         env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1',
         'Only the first original hosted push attempt')
    need(env.get('GITHUB_REF') == 'refs/heads/' + plan['branch'], 'Owned temporary branch')
    need(env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +
         '@refs/heads/' + plan['branch'], 'Exact owned workflow')
    head = env.get('GITHUB_SHA', '')
    need(re.fullmatch('[0-9a-f]{40}', head) is not None, 'Actual full source commit')
    run_text = env.get('GITHUB_RUN_ID', '')
    need(run_text.isdigit(), 'Actual provider run identifier')
    token = env.get('GH_TOKEN', '')
    need(token, 'Read-only owning repository token')
    workspace = Path(env['GITHUB_WORKSPACE']).resolve()
    need(package == workspace / plan['package'] and not package.is_relative_to(ROOT),
         'Separate immutable checkout and restoration roots')
    dispatch = load_json(package / 'dispatch.json')
    review_path = package / 'independent_hosted_review.json'
    checked(review_path, dispatch['independent_review_sha256'])
    review = load_json(review_path)
    need(dispatch['schema'] == plan['dispatch_schema'] and dispatch['mode'] == 'FIRST_REPAIRED_SOURCE_COMPILE_ONLY' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None, 'Exact reviewed single-parent dispatch')
    need(review['status'] == plan['required_review_status'] and review['module'] == MODULE and
         type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 79 and
         type(review['protected_paths']) is int and review['protected_paths'] == 819 and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Independent hosted operations scope')
    bindings = {'plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
                'source_manifest_sha256': digest(package / 'source_manifest.json'),
                'restorer_sha256': plan['restorer_sha256'], 'installer_sha256': plan['installer_sha256'],
                'requirements_sha256': plan['requirements_sha256'], 'harness_sha256': plan['harness_sha256'],
                'execution_inputs_sha256': plan['execution_inputs_sha256'],
                'workflow_sha256': plan['workflow_sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-hosted-depth-repair-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    parent_inventory = load_json(package / 'history/parent_source_inventory.json',
                                 plan['parent_source_inventory_sha256'])
    need(parent_inventory['commit'] == plan['compile_preparation_commit'] and
         parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 107,
         'Exact 107 repaired source and retained-history files')
    for row in parent_inventory['files']:
        checked(workspace / plan['parent_source_prefix'] / safe_relative(row['path']),
                row['sha256'], row['bytes'])
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    commit = api('git/commits/' + head, token)
    need(commit['sha'] == head and [row['sha'] for row in commit['parents']] == [dispatch['expected_parent']],
         'Actual source has exactly the reviewed parent')
    run = api('actions/runs/' + run_text, token)
    need(run['id'] == int(run_text) and run['run_attempt'] == 1 and run['head_sha'] == head and
         run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path'] and
         run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY,
         'Actual original run identity')
    listing = api('actions/runs?head_sha=' + head + '&per_page=100', token)
    need(listing['total_count'] < 100, 'Complete bounded source-run listing')
    matching = [row for row in listing['workflow_runs']
                if row['head_sha'] == head and row['path'] == plan['workflow_path']]
    need(len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching),
         'No other original run for the same source and workflow')
    observed = {'status': 'EXACT_REVIEWED_FIRST_HOSTED_CONTEXT', 'source_commit': commit,
                'original_run': run, 'source_run_listing': listing, 'dispatch': dispatch,
                'independent_review_sha256': digest(review_path), 'bindings': bindings,
                'compiler_helper_invocations': 0, 'official_replays': 0}
    dump(evidence / 'context.json', observed)
    return workspace, parent_inventory, observed

def original_failure_boundary(package, plan, inputs):
    boundary = load_json(package / 'history/original_failure_boundary.json',
                         plan['original_failure_boundary_sha256'])
    need(boundary['status'] == 'ORIGINAL_COMPILER_ERROR_REPAIRED_SOURCE_NOT_EXECUTED' and
         boundary['original_run_id'] == 51773701420 and
         boundary['original_job_id'] == 160056905254 and boundary['original_run_attempt'] == 1 and
         boundary['original_source_commit'] == '998984c58a96bb4054c690c2764a2142ae81b279' and
         boundary['global_target_compile_ordinal'] == 2 and boundary['repaired_source_local_attempt'] == 1 and
         boundary['original_workflow_rerun_allowed'] is False and
         boundary['accepted_proof_replay_allowed'] is False,
         'Exact original failed run and distinct repaired-source boundary')
    need(boundary['repaired_source_sha256'] == plan['source_sha256'] and
         boundary['repaired_source_review_sha256'] == plan['source_api_review_sha256'],
         'Exact reviewed repaired source')
    history = package / 'history/original_failure'
    previous = load_json(history / 'receipt.json', boundary['original_receipt_sha256'])
    checked(history / 'compiler.log', boundary['original_log_sha256'])
    checked(history / 'source.lean.txt', boundary['original_source_sha256'], 16330)
    checked(history / 'custody_readback.json', boundary['original_custody_readback_sha256'])
    need(previous['module'] == MODULE and previous['status'] == 'COMPILER_ERROR' and
         type(previous['returncode']) is int and previous['returncode'] == 1 and
         previous['source_sha256'] == boundary['original_source_sha256'] and
         previous['harness_sha256'] == boundary['original_harness_sha256'] and
         previous['compiler_sha256'] == boundary['original_compiler_sha256'] ==
         plan['runtime']['compiler_sha256'] and
         previous['compiler_log_sha256'] == boundary['original_log_sha256'] and
         previous['command'] == boundary['original_command'] and
         previous['stage_path'] == boundary['original_stage'] and
         previous['workspace_attempt'] == boundary['original_workspace_attempt'] and
         previous['timeout_seconds'] == 60 and previous['virtual_memory_limit_bytes'] == 8589934592 and
         previous['official_replay'] is False and previous['old_import_build'] is False and
         'object_sha256' not in previous and 'object_bytes' not in previous,
         'Original compiler error has no accepted object')
    expected = {row['path']: row['sha256'] for row in inputs['protected_files']}
    need(len(expected) == len(inputs['protected_files']) == 819 and str(TARGET) not in expected,
         'Original accepted inputs remain the exact separate 819 map')
    expected[str(TARGET)] = boundary['original_source_sha256']
    need(previous['protected_inputs_unchanged'] is True and
         previous['protected_inputs_before'] == previous['protected_inputs_after'] == expected and
         len(expected) == 820,
         'Actual original 820 protections unchanged')
    return {'run_id': boundary['original_run_id'], 'job_id': boundary['original_job_id'],
            'source_commit': boundary['original_source_commit'],
            'source_sha256': boundary['original_source_sha256'],
            'status': previous['status'], 'receipt_sha256': boundary['original_receipt_sha256'],
            'compiler_log_sha256': boundary['original_log_sha256'],
            'custody_commit': boundary['original_custody_commit'],
            'custody_readback_sha256': boundary['original_custody_readback_sha256'],
            'original_workflow_rerun': False, 'accepted_old_object': False}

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

def validate_receipt(plan, inputs, old, closure, evidence, provenance):
    stage = STAGING / GROUP / 'attempt_0001'
    attempt = D / 'compile_history' / GROUP / 'attempt_0001'
    need(sorted(x.name for x in (STAGING / GROUP).glob('attempt_*')) == ['attempt_0001'] and
         sorted(x.name for x in (D / 'compile_history' / GROUP).glob('attempt_*')) == ['attempt_0001'],
         'Exactly the first new compiler attempt')
    cr = load_json(stage / 'receipt.json')
    started = load_json(stage / 'started.json')
    exact_command = [str(LEAN), '-j1', '-s262144', '-DwarningAsError=true', '-o',
                     str(stage / 'module.olean'), str(TARGET)]
    need(cr['status'] == 'COMPILER_SUCCESS' and type(cr['returncode']) is int and cr['returncode'] == 0 and
         cr['module'] == MODULE and cr['source_sha256'] == plan['source_sha256'] and
         cr['harness_sha256'] == plan['harness_sha256'] and cr['compiler_sha256'] == plan['runtime']['compiler_sha256'] and
         cr['command'] == exact_command and cr['timeout_seconds'] == 60 and
         cr['virtual_memory_limit_bytes'] == 8589934592 and cr['official_replay'] is False and
         cr['old_import_build'] is False, 'Genuine strict successful compile receipt')
    need(cr['stage_path'] == str(stage) and cr['workspace_attempt'] == str(attempt) and
         cr['LEAN_PATH'] == str(BASE) and cr['LEAN_SYSROOT'] == str(LEAN.parent.parent),
         'Exact compiler inputs and isolated paths')
    need(started['status'] == 'RUNNING' and started['module'] == MODULE and
         started['source_sha256'] == cr['source_sha256'] and started['command'] == exact_command and
         started['protected_inputs_before'] == cr['protected_inputs_before'],
         'Original started record retained')
    need(cr['protected_inputs_unchanged'] is True and
         cr['protected_inputs_before'] == cr['protected_inputs_after'], 'All compile-time protections unchanged')
    expected = dict(old)
    expected[str(TARGET)] = plan['source_sha256']
    expected_normal = {str(Path(name).resolve(strict=True)): pin for name, pin in expected.items()}
    normalized = {}
    for name, pin in cr['protected_inputs_before'].items():
        path = Path(name)
        checked(path, pin)
        resolved = str(path.resolve(strict=True))
        need(resolved in expected_normal and expected_normal[resolved] == pin, 'No unrelated recorded input')
        need(resolved not in normalized or normalized[resolved] == pin, 'Consistent original path aliases')
        normalized[resolved] = pin
    need(normalized == expected_normal and
         all(cr['protected_inputs_before'].get(name) == pin for name, pin in old.items()),
         'Original full 819 map and new source preserved in actual compile')
    need(old_snapshot(inputs) == old, 'Original protections after compile')
    source_snapshot = checked(stage / 'source.lean.snapshot', plan['source_sha256'], 16421)
    checked(TARGET, plan['source_sha256'], 16421)
    obj = checked(stage / 'module.olean', cr['object_sha256'], cr['object_bytes'])
    need(type(cr['object_bytes']) is int and cr['object_bytes'] >= 64, 'Genuine new object size')
    with obj.open('rb') as stream:
        need(stream.read(5) == b'olean', 'New object magic')
    checked(stage / 'compiler.log', cr['compiler_log_sha256'])
    mirrors = load_json(stage / 'mirrors.json')
    need(mirrors['receipt_sha256'] == digest(stage / 'receipt.json') and
         all(row['status'] == 'MATCH' for row in mirrors['mirrors'].values()), 'All original compile mirrors completed')
    need(set(mirrors['mirrors']) ==
         {'source.lean.snapshot', 'compiler.log', 'receipt.json', 'attempt_object', 'installed_object'},
         'Exact original mirror set')
    for name in ['started.json', 'source.lean.snapshot', 'compiler.log', 'receipt.json', 'mirrors.json']:
        checked(attempt / name, digest(stage / name), (stage / name).stat().st_size)
    for path in [attempt / 'module.olean', TARGET.with_suffix('.olean')]:
        checked(path, cr['object_sha256'], cr['object_bytes'])
    new_closure = dict(closure)
    new_closure[MODULE] = {'source': plan['source_sha256'], 'object': cr['object_sha256']}
    need(len(new_closure) == 80, 'Genuine additive target closure')
    report = {
        'schema': 'p196-profile-reach-depth-hosted-compiled-only-v1',
        'status': 'COMPILED_ONLY_OFFICIAL_PENDING',
        'source_commit': provenance['original_run']['head_sha'],
        'run_id': provenance['original_run']['id'], 'run_attempt': 1,
        'module': MODULE, 'source_sha256': plan['source_sha256'],
        'object_sha256': cr['object_sha256'], 'object_bytes': cr['object_bytes'],
        'compile_receipt_sha256': digest(stage / 'receipt.json'),
        'compile_started_sha256': digest(stage / 'started.json'),
        'compiler_log_sha256': cr['compiler_log_sha256'], 'source_snapshot_sha256': digest(source_snapshot),
        'harness_sha256': plan['harness_sha256'], 'hosted_plan_sha256': PLAN_SHA,
        'compile_helper_invocations': 1, 'new_target_compilations': 1,
        'accepted_dependencies': 79, 'complete_closure': new_closure,
        'original_protected_paths': 819, 'actual_compile_protection_entries': len(cr['protected_inputs_before']),
        'old_inputs_unchanged': True, 'old_import_compiles': 0, 'old_proof_replays': 0,
        'official_replays': 0, 'fresh_imported_axiom_audits': 0, 'full_kernel_acceptance': False,
        'planned_official_endpoints': plan['endpoints'],
        'original_source_boundary': 'ORIGINAL_COMPILER_ERROR_PRESERVED_REPAIRED_SOURCE_FIRST_COMPILE',
        'original_failed_compilation': provenance['original_failed_compilation'],
        'global_target_compile_ordinal': 2, 'repaired_source_local_attempt': 1,
        'required_next_stage': 'Independent review of a same-object official replay and eight fresh imported endpoint audits.',
        'P196': 'UNRESOLVED'}
    dump(STATE / 'compiled_only_report.json', report)
    dump(evidence / 'completion.json', {
        'status': report['status'], 'report_sha256': digest(STATE / 'compiled_only_report.json'),
        'actual_compile_receipt_sha256': report['compile_receipt_sha256'],
        'official_replays': 0, 'old_import_compiles': 0, 'old_proof_replays': 0})
    print(json.dumps({'status': report['status'], 'module': MODULE,
                      'object_sha256': cr['object_sha256'], 'report_sha256': digest(STATE / 'compiled_only_report.json')}))

def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(plan['module'] == MODULE and plan['accepted_dependencies'] == 79 and
         plan['protected_paths'] == 819 and plan['target_closure'] == 80 and
         plan['hosted_target_compile_limit'] == 1 and plan['official_replays'] == 0 and
         plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592,
         'Frozen first-compile-only scope')
    operations_pin = plan['compile_operations_review_sha256']
    need(type(operations_pin) is str and re.fullmatch('[0-9a-f]{64}', operations_pin) is not None,
         'Independent depth repair compile operations review is unbound')
    workspace, parent_inventory, provenance = context(package, plan, evidence)
    original_inputs = load_json(workspace / plan['parent_source_prefix'] / 'harness/execution_inputs.json',
                                plan['execution_inputs_sha256'])
    previous_failure = original_failure_boundary(package, plan, original_inputs)
    provenance['original_failed_compilation'] = previous_failure
    checked(package / 'history/actual_count_derivation.json',
            plan['actual_count_derivation_sha256'])
    checked(package / 'history/hosted_scope_authorization.json', plan['scope_authorization_sha256'])
    need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists() and
         not Path('/tmp/p196_depth_repair_compile_operations_independent_review').exists(), 'Fresh hosted roots; no second attempt')
    need(shutil.disk_usage(ROOT.parent).free >= 8 * 1024**3, 'Eight GiB reserved for exact hosted restoration')
    ROOT.mkdir()
    STATE.mkdir(parents=True)
    dump(STATE / 'started.json', {
        'status': 'FIRST_HOSTED_EXECUTION_RUNNING', 'hosted_plan_sha256': PLAN_SHA,
        'source_commit': provenance['original_run']['head_sha'], 'run_id': provenance['original_run']['id'],
        'prior_original_run_id': 51773701420, 'prior_original_status': 'COMPILER_ERROR',
        'repaired_source_prior_compiler_invocations': 0, 'global_target_compile_ordinal': 2,
        'compile_helper_invocations': 0, 'official_replays': 0})
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    state['phase'] = 'EXACT_INPUT_RESTORATION'
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, dict(os.environ))
    restored = load_json(STATE / 'restored_inputs.json')
    need(restored['status'] == 'EXACT_819_PRIOR_PATHS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['p196_compilations'] == restored['p196_replays'] == 0,
         'Actual byte restoration completed without P196 proof')
    state['phase'] = 'NEW_SOURCE_MATERIALIZATION'
    for row in parent_inventory['files']:
        copy_exact(workspace / plan['parent_source_prefix'] / row['path'], D / 'prepared_source' / row['path'],
                   row['sha256'], row['bytes'])
    review_path = Path('/tmp/p196_depth_repair_compile_operations_independent_review/final_independent_review.json')
    operations = checked(package / 'independent_compile_operations_review.json', plan['compile_operations_review_sha256'])
    copy_exact(operations, review_path, plan['compile_operations_review_sha256'], operations.stat().st_size)
    inputs = load_json(D / 'prepared_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    old = old_snapshot(inputs)
    need(restored['restored_files'] == old, 'Restoration equals the original protected map exactly')
    inventory = load_json(D / 'prepared_source/harness/import_inventory.json', plan['inventory_sha256'])
    closure = installed_closure(inventory, D / 'prepared_source/ProfileReachDepth.lean.txt', old)
    checked(package / 'install_new_source.py', plan['installer_sha256'])
    state['phase'] = 'NEW_SOURCE_INSTALLATION'
    child([sys.executable, '-B', '-E', str(package / 'install_new_source.py')],
          STATE / 'new_source_installation.log', 180, sanitized_environment())
    installation = load_json(D / 'first_compile_installation.json')
    need(installation['status'] == 'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL' and
         installation['compiler_calls'] == installation['checker_calls'] == 0 and
         installation['old_protected_inputs_unchanged'] is True and installation['old_protected_rows'] == 819 and
         installation['source_sha256'] == plan['source_sha256'] and installation['harness_sha256'] == plan['harness_sha256'],
         'Actual new installation without compiler')
    checked(D / 'harness/compile_new_module.py', plan['harness_sha256'])
    checked(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    need(old_snapshot(inputs) == old and not TARGET.with_suffix('.olean').exists() and
         not (D / 'compile_history').exists() and not STAGING.exists(), 'First compile remains fresh')
    need(plan['compiler_command'] == [
        'python3', '-B', 'profile_reach_depth/compile_repair_0001/harness/compile_new_module.py', MODULE,
        '--group', GROUP, '--seconds', '60', '--stack-kib', '262144'], 'Unchanged reviewed compiler-helper command')
    state['phase'] = 'FIRST_REPAIRED_SOURCE_COMPILE'
    dump(STATE / 'compile_invocation.json', {
        'status': 'NEW_COMPILER_HELPER_STARTING', 'command': plan['compiler_command'],
        'source_commit': provenance['original_run']['head_sha'],
        'source_sha256': plan['source_sha256'], 'harness_sha256': plan['harness_sha256'],
        'installation_receipt_sha256': digest(D / 'first_compile_installation.json'),
        'prior_protected_files': old, 'compile_helper_invocations': 1,
        'old_import_compiles': 0, 'old_proof_replays': 0, 'official_replays': 0})
    state['compile_helper_invocations'] = 1
    child(plan['compiler_command'], STATE / 'compile_helper.log', 180, sanitized_environment())
    state['phase'] = 'GENUINE_RECEIPT_READBACK'
    need(original_failure_boundary(package, plan, inputs) == previous_failure,
         'Original failed-source custody unchanged after new compile')
    validate_receipt(plan, inputs, old, closure, evidence, provenance)
    state['phase'] = 'COMPILED_ONLY_OFFICIAL_PENDING'

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'Never repeat the original hosted execution')
    evidence.mkdir()
    state = {'phase': 'SOURCE_AND_DISPATCH_PREFLIGHT', 'compile_helper_invocations': 0}
    try:
        execute(package, evidence, state)
    except BaseException as error:
        dump(evidence / 'failure.json', {
            'status': 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW', **state,
            'error_class': type(error).__name__, 'official_replays': 0,
            'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,
            'owned_validation_message': safe_owned_need_message(error),
            'old_import_compiles': 0, 'old_proof_replays': 0,
            'no_automatic_retry': True,
            'actual_compile_status_must_be_read_from_retained_original_stage': True})
        raise RuntimeError('Hosted first compile incomplete; original evidence is retained without retry') from None

if __name__ == '__main__':
    main()
