#!/usr/bin/env python3
"""Restore one genuine compiled object and run only its first official replay and one imported audit."""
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
D = ROOT / 'profile_strengthened_witness/first_compile'
STATE = D / 'hosted_first_official'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = '2d72208f852208394533526a14093e333cb3454f27b720e6ccd22117f99eff3a'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness'
GROUP = 'ProfileStrengthenedWitness'
TARGET = BASE.joinpath(*MODULE.split('.')).with_suffix('.lean')
REPOSITORY = 'taco-jpg/p196-algorithm'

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

def safe_metadata_http_failure(error, state):
    try:
        role = state.get('metadata_request_role')
        if (not isinstance(error, urllib.error.HTTPError) or
                role not in ('source_commit', 'current_run', 'source_run_listing')):
            return None
        status = error.code
        if type(status) is not int or not 100 <= status <= 599:
            return None
        selected, omitted = {}, []
        for name in ('x-ratelimit-limit', 'x-ratelimit-remaining', 'x-ratelimit-used',
                     'x-ratelimit-reset', 'retry-after'):
            values = error.headers.get_all(name, []) if error.headers is not None else []
            if (len(values) == 1 and type(values[0]) is str and
                    re.fullmatch(r'[0-9]{1,20}', values[0]) is not None):
                selected[name] = {'raw_decimal': values[0]}
            else:
                omitted.append(name)
        return {'schema': 'p196-joint-safe-metadata-http-failure-v1',
                'role': role, 'http_status': status,
                'numeric_headers': selected, 'headers_absent_or_rejected': omitted,
                'additional_requests': 0, 'automatic_retries': 0,
                'diagnostic_response_body_reads': 0}
    except BaseException:
        return None

def imported(text):
    result = []
    for line in text.splitlines():
        if line.startswith('import '):
            result.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    return result

def old_snapshot(inputs):
    rows = inputs['protected_files']
    need(len(rows) == len({row['path'] for row in rows}) == 1253, 'Original 1253 entries')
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
    need(len(rows) == len(by_name) == inventory['accepted_dependency_modules'] == 82 and
         inventory['prospective_total_module_closure'] == 83 and inventory['module'] == MODULE,
         'Actual 82-import inventory')
    direct = imported(source.read_text())
    need(direct == inventory['direct_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound'], 'Exact new direct import')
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
         target.parent == Path('/tmp/p196_z_compile_operations_independent_review'),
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

def context(package, plan, evidence, state):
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
    need(dispatch['schema'] == plan['dispatch_schema'] and dispatch['mode'] == 'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_ONLY' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None, 'Exact reviewed single-parent dispatch')
    need(review['status'] == plan['required_review_status'] and review['module'] == MODULE and
         type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 82 and
         type(review['protected_paths']) is int and review['protected_paths'] == 1556 and
         review['original_protected_paths'] == 1253 and review['source_recompiles'] == 0 and
         review['hosted_status'] == 'PASS_PROFILE_STRENGTHENED_WITNESS_HOSTED_FIRST_OFFICIAL_PACKET' and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Independent hosted operations scope')
    bindings = {'hosted_plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
                'source_manifest_sha256': digest(package / 'source_manifest.json'),
                'restorer_sha256': plan['restorer_sha256'],
                'requirements_sha256': plan['requirements_sha256'], 'harness_sha256': plan['harness_sha256'],
                'execution_inputs_sha256': plan['execution_inputs_sha256'],
                'workflow_sha256': plan['workflow_sha256'], 'freezer_sha256': plan['freezer_sha256'],
                'plan_sha256': plan['official_plan_sha256'], 'wrapper_sha256': plan['wrapper_sha256'],
                'helper_sha256': plan['helper_sha256'],
                'object_sha256': plan['object_sha256'], 'compile_receipt_sha256': plan['compile_receipt_sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-hosted-joint-official-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    prior = load_json(package / 'history/restoration_collision_0001/original_coordinator_failure.json',
                      plan['repair']['original_failure_sha256'])
    need(prior['phase'] == 'EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION' and
         prior['status'] == 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW' and
         all(type(prior[key]) is int and prior[key] == 0 for key in
             ('target_source_compilations', 'metadata_freezer_invocations', 'official_wrapper_invocations',
              'old_import_compiles', 'old_proof_replays')) and prior['no_automatic_retry'] is True,
         'Original failed hosted operation dispatched no proof stage')
    prior_context = load_json(package / 'history/restoration_collision_0001/original_context.json',
                              plan['repair']['original_context_sha256'])
    need(prior_context['source_commit']['sha'] == plan['repair']['original_failed_hosted_source'] and
         prior_context['original_run']['head_sha'] == plan['repair']['original_failed_hosted_source'] and
         prior_context['original_run']['id'] == plan['repair']['original_failed_hosted_run'] and
         prior_context['compiler_helper_invocations'] == prior_context['official_replays'] == 0,
         'Retained original failure belongs to the exact failed hosted source and run')
    checked(package / 'history/restoration_collision_0001/source_data_readback.json',
            plan['repair']['diagnosis_sha256'])
    checked(package / 'history/restoration_collision_0001/original_compile_runtime_ready.json',
            plan['repair']['original_protected_runtime_ready_sha256'], 3983)
    checked(package / 'print_retained_diagnostics.py', plan['repair']['diagnostics_sha256'])
    continuation = plan['continuation']
    prior_preflight = load_json(package / 'history/metadata_preflight_0001/original_stage/failure.json',
                                continuation['original_failure_sha256'])
    need(prior_preflight['phase'] == 'SOURCE_AND_DISPATCH_PREFLIGHT' and
         prior_preflight['status'] == 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW' and
         prior_preflight['error_class'] == 'HTTPError' and
         all(type(prior_preflight[key]) is int and prior_preflight[key] == 0 for key in
             ('target_source_compilations', 'metadata_freezer_invocations', 'official_wrapper_invocations',
              'old_import_compiles', 'old_proof_replays')) and prior_preflight['no_automatic_retry'] is True,
         'Original metadata failure dispatched no restoration or proof stage')
    prior_listing = load_json(package / 'history/metadata_preflight_0001/provider/discovery.json',
                              continuation['original_run_listing_sha256'])
    prior_jobs = load_json(package / 'history/metadata_preflight_0001/provider/jobs.json',
                           continuation['original_jobs_sha256'])
    need(prior_listing['total_count'] == 1 and len(prior_listing['workflow_runs']) == 1 and
         prior_listing['workflow_runs'][0]['id'] == continuation['original_preflight_run'] and
         prior_listing['workflow_runs'][0]['head_sha'] == continuation['original_preflight_source'] and
         prior_listing['workflow_runs'][0]['run_attempt'] == 1 and
         prior_jobs['total_count'] == 1 and len(prior_jobs['jobs']) == 1 and
         prior_jobs['jobs'][0]['id'] == continuation['original_preflight_job'] and
         prior_jobs['jobs'][0]['run_id'] == continuation['original_preflight_run'] and
         prior_jobs['jobs'][0]['conclusion'] == 'failure',
         'Original metadata failure provider identity is preserved')
    observation = load_json(package / 'history/metadata_preflight_0001/http_observation/observation.json',
                            continuation['observation_sha256'])
    need(observation['status'] == 'THREE_ORIGINAL_METADATA_ROLES_RETURNED_200' and
         observation['diagnostic_source_commit'] == continuation['diagnostic_source'] and
         observation['diagnostic_run_id'] == continuation['diagnostic_run'] and
         observation['diagnostic_job_id'] == continuation['diagnostic_job'] and
         observation['original_failed_run_id'] == continuation['original_preflight_run'] and
         observation['original_failure_sha256'] == continuation['original_failure_sha256'] and
         observation['historical_http_status'] is None and observation['historical_failed_role'] is None and
         observation['historical_failure_cause'] == 'UNDETERMINED' and
         observation['original_workflow_rerun'] is False,
         'New HTTP observations do not infer the historical failure cause')
    need([row['role'] for row in observation['observations']] ==
         ['original_source_commit', 'original_run', 'original_source_run_listing'] and
         all(type(row['http_status']) is int and row['http_status'] == 200 and
             type(row['get_attempts']) is int and row['get_attempts'] == 1 and
             all(type(row[key]) is int and row[key] == 0 for key in
                 ('automatic_retries', 'response_body_read_calls', 'redirects_followed'))
             for row in observation['observations']) and
         type(observation['actual_get_attempts']) is int and observation['actual_get_attempts'] == 3 and
         all(type(observation[key]) is int and observation[key] == 0 for key in
             ('response_body_read_calls', 'automatic_retries', 'proof_calls', 'compiler_calls',
              'checker_calls', 'artifact_calls', 'target_source_compilations',
              'metadata_freezer_invocations', 'official_wrapper_invocations')),
         'Exactly three separate metadata-only observations')
    checked(package / 'history/metadata_preflight_0001/http_observation/original_job.log',
            continuation['diagnostic_log_sha256'])
    checked(package / 'history/metadata_preflight_0001/http_observation/original_records.jsonl',
            continuation['diagnostic_records_sha256'])
    current_runtime = D / 'hosted_official_runtime'
    need(plan['repair']['new_runtime_directory'] == str(current_runtime),
         'Exact separate fresh runtime directory')
    requirements = load_json(package / 'requirements.json', plan['requirements_sha256'])
    need(all(not Path(row['path']).is_relative_to(current_runtime) for row in requirements['destinations']),
         'Fresh runtime writes cannot replace any original protected input')
    parent_inventory = load_json(package / 'history/parent_source_inventory.json',
                                 plan['parent_source_inventory_sha256'])
    need(parent_inventory['commit'] == plan['compile_preparation_commit'] and
         parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 128,
         'Original 128 prepared source files')
    for row in parent_inventory['files']:
        checked(workspace / plan['parent_source_prefix'] / safe_relative(row['path']),
                row['sha256'], row['bytes'])
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    state['metadata_request_role'] = 'source_commit'
    commit = api('git/commits/' + head, token)
    need(commit['sha'] == head and [row['sha'] for row in commit['parents']] == [dispatch['expected_parent']],
         'Actual source has exactly the reviewed parent')
    state['metadata_request_role'] = 'current_run'
    run = api('actions/runs/' + run_text, token)
    need(run['id'] == int(run_text) and run['run_attempt'] == 1 and run['head_sha'] == head and
         run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path'] and
         run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY,
         'Actual original run identity')
    state['metadata_request_role'] = 'source_run_listing'
    listing = api('actions/runs?head_sha=' + head + '&per_page=100', token)
    need(listing['total_count'] < 100, 'Complete bounded source-run listing')
    matching = [row for row in listing['workflow_runs']
                if row['head_sha'] == head and row['path'] == plan['workflow_path']]
    need(len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching),
         'No other original run for the same source and workflow')
    state.pop('metadata_request_role', None)
    observed = {'status': 'EXACT_REVIEWED_FIRST_HOSTED_CONTEXT', 'source_commit': commit,
                'original_run': run, 'source_run_listing': listing, 'dispatch': dispatch,
                'independent_review_sha256': digest(review_path), 'bindings': bindings,
                'compiler_helper_invocations': 0, 'official_replays': 0}
    dump(evidence / 'context.json', observed)
    return workspace, parent_inventory, observed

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

def validate_official_result(plan, inputs, old, closure, evidence, provenance):
    gate = D / 'official_gate'
    row = load_json(gate / 'plan.json', plan['official_plan_sha256'])['modules'][0]
    invocation_path = gate / 'invocations/ProfileStrengthenedWitness.json'
    official_path = gate / 'transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/receipt.json'
    invocation = load_json(invocation_path)
    official = load_json(official_path)
    need(invocation['status'] == 'PASS' and invocation['module'] == MODULE and
         invocation['plan_sha256'] == plan['official_plan_sha256'] and
         invocation['wrapper_sha256'] == plan['wrapper_sha256'] and
         invocation['helper_sha256'] == plan['helper_sha256'] and
         invocation['expected_closure'] == closure and
         invocation['protected_before'] == invocation['protected_after'] and
         invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and
         invocation['official_replays'] == 1 and invocation['fresh_endpoint_audits'] == 1,
         'Actual complete first official invocation')
    need(invocation['official_receipt'] == str(official_path.relative_to(ROOT)) and
         invocation['official_receipt_sha256'] == digest(official_path),
         'Invocation binds the genuine official receipt')
    need(official['status'] == 'PASS' and official['module'] == MODULE and
         official['before'] == official['after'] == closure and
         official['source_recompile'] is False and
         official['address_space_limit_bytes'] == 8589934592 and
         official['timeout_per_step'] == 1200 and official['endpoints'] == plan['endpoints'],
         'Exact same-object closure and original resource limits')
    need([step['stage'] for step in official['steps']] ==
         ['official_kernel_replay', 'imported_axiom_audit'] and
         all(type(step['returncode']) is int and step['returncode'] == 0 for step in official['steps']),
         'Both new official stages actually completed')
    for step in official['steps']:
        checked(official_path.parent / (step['stage'] + '.log'), step['log_sha256'])
    need((official_path.parent / 'official_kernel_replay.log').read_text().strip() ==
         'replaying ' + MODULE, 'Only the new target was replayed')
    audit_source = 'import ' + MODULE + '\n' + '\n'.join('#print axioms ' + name for name in plan['endpoints']) + '\n'
    need((official_path.parent / 'AxiomAudit.lean').read_text() == audit_source,
         'Exact fresh imported endpoint-audit source')
    audits = invocation['ordered_axiom_audit']
    need(list(audits) == plan['endpoints'] and
         all(isinstance(values, list) and len(values) == len(set(values)) and
             set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in audits.values()),
         'The one fresh ordered audit have only the original allowed axioms')
    frozen = load_json(gate / 'plan.json', plan['official_plan_sha256'])
    for path, pin in frozen['files'].items():
        checked(ROOT / safe_relative(path), pin['sha256'], pin['bytes'])
        need(invocation['protected_before'].get(path) == pin['sha256'],
             'Every frozen protection was present in the actual invocation')
    need(old_snapshot(inputs) == old, 'All original1253 protected bytes remain unchanged')
    requirements = load_json(Path(plan['_package']) / 'requirements.json', plan['requirements_sha256'])
    for entry in requirements['destinations']:
        checked(Path(entry['path']), entry['sha256'], entry['bytes'])
    checked(TARGET, plan['source_sha256'])
    checked(TARGET.with_suffix('.olean'), plan['object_sha256'], plan['object_bytes'])
    report = {
        'schema': 'p196-profile-strengthened-witness-hosted-first-official-result-v1',
        'status': 'FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT',
        'source_commit': provenance['original_run']['head_sha'],
        'run_id': provenance['original_run']['id'], 'run_attempt': 1,
        'module': MODULE, 'module_count': 1, 'endpoint_count': 1,
        'source_sha256': plan['source_sha256'], 'object_sha256': plan['object_sha256'],
        'object_bytes': plan['object_bytes'],
        'original_compile_receipt_sha256': plan['compile_receipt_sha256'],
        'original_compiled_report_sha256': plan['compiled_report_sha256'],
        'original_compile_source': plan['original_compile_source'],
        'original_compile_run': plan['original_compile_run'],
        'original_compile_artifact': plan['original_compile_artifact'],
        'hosted_plan_sha256': PLAN_SHA, 'official_plan_sha256': plan['official_plan_sha256'],
        'wrapper_sha256': plan['wrapper_sha256'], 'helper_sha256': plan['helper_sha256'],
        'official_receipt': str(official_path.relative_to(ROOT)),
        'official_receipt_sha256': digest(official_path),
        'invocation_receipt': str(invocation_path.relative_to(ROOT)),
        'invocation_sha256': digest(invocation_path),
        'accepted_dependencies': 82, 'target_closure': 83, 'complete_closure': closure,
        'original_protected_paths': 1253, 'original_compile_protection_entries': 1254,
        'official_plan_files': len(frozen['files']),
        'actual_official_protection_entries': len(invocation['protected_before']),
        'all_restored_bytes_unchanged': True, 'same_object_replays': 1,
        'fresh_ordered_audits': audits, 'source_recompiles': 0,
        'old_import_compiles': 0, 'old_proof_replays': 0,
        'original_source_boundary': 'SOURCE_ONLY_UNBOUND_HISTORY_PRESERVED',
        'P196': 'UNRESOLVED'}
    dump(STATE / 'official_execution_report.json', report)
    dump(evidence / 'completion.json', {'status': report['status'],
         'official_execution_report_sha256': digest(STATE / 'official_execution_report.json'),
         'official_receipt_sha256': report['official_receipt_sha256'],
         'invocation_sha256': report['invocation_sha256'], 'source_recompiles': 0,
         'old_proof_replays': 0})
    print(json.dumps({'status': report['status'], 'module': MODULE,
          'object_sha256': plan['object_sha256'],
          'official_receipt_sha256': report['official_receipt_sha256'],
          'invocation_sha256': report['invocation_sha256'],
          'report_sha256': digest(STATE / 'official_execution_report.json')}, sort_keys=True))

def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    workspace, parent_inventory, provenance = context(package, plan, evidence, state)
    need(not ROOT.exists(), 'A fresh isolated workspace is required')
    ROOT.mkdir()
    STATE.mkdir(parents=True)
    dump(STATE / 'started.json', {
        'status': 'FIRST_HOSTED_OFFICIAL_RESTORATION_RUNNING',
        'hosted_plan_sha256': PLAN_SHA, 'source_commit': provenance['original_run']['head_sha'],
        'run_id': provenance['original_run']['id'], 'target_source_compilations': 0,
        'old_proof_replays': 0, 'official_wrapper_invocations': 0})
    state['phase'] = 'EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION'
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, dict(os.environ))
    restored = load_json(STATE / 'restored_inputs.json')
    need(restored['status'] == 'EXACT_1556_SOURCE_BOUND_INPUTS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         restored['original_protected_paths'] == 1253 and restored['actual_compile_protected_paths'] == 1254 and
         restored['compiled_target_restored_without_recompile'] is True,
         'Actual byte restoration completed without any source compilation or proof')
    requirements = load_json(package / 'requirements.json', plan['requirements_sha256'])
    need(restored['restored_files'] ==
         {entry['path']: entry['sha256'] for entry in requirements['destinations']},
         'All1556 restored paths match the complete reviewed manifest')
    inputs = load_json(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    old = old_snapshot(inputs)
    inventory = load_json(D / 'harness/import_inventory.json', plan['inventory_sha256'])
    closure = installed_closure(inventory, TARGET, old)
    checked(TARGET, plan['source_sha256'])
    checked(TARGET.with_suffix('.olean'), plan['object_sha256'], plan['object_bytes'])
    closure[MODULE] = {'source': plan['source_sha256'], 'object': plan['object_sha256']}
    original = load_json(D / 'hosted_first_compile/compiled_only_report.json', plan['compiled_report_sha256'])
    need(original['complete_closure'] == closure and len(closure) == 83 and
         original['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         original['object_sha256'] == plan['object_sha256'] and original['object_bytes'] == plan['object_bytes'],
         'The genuine original object and complete closure are unchanged')
    gate = D / 'official_gate'
    need(not (gate / 'plan.json').exists() and not (gate / 'run_first_replay.py').exists() and
         not (gate / 'invocations').exists() and not (gate / 'transport_kernel_verification').exists(),
         'No prior official attempt or hidden prepared output')
    checked(gate / 'freeze_actual_compile.py', plan['freezer_sha256'])
    state['phase'] = 'ACTUAL_METADATA_ONLY_FREEZE'
    state['metadata_freezer_invocations'] = 1
    child([sys.executable, '-B', '-E', str(gate / 'freeze_actual_compile.py')],
          STATE / 'actual_plan_freeze.log', 180, sanitized_environment())
    need((gate / 'plan.json').read_bytes() == (package / 'expected/plan.json').read_bytes() and
         (gate / 'run_first_replay.py').read_bytes() == (package / 'expected/run_first_replay.py').read_bytes(),
         'Runtime-derived plan and wrapper exactly equal the independently reviewed expected bytes')
    checked(gate / 'plan.json', plan['official_plan_sha256'])
    checked(gate / 'run_first_replay.py', plan['wrapper_sha256'])
    checked(gate / 'replay_owned_module.py', plan['helper_sha256'])
    freeze = load_json(gate / 'freeze_receipt.json')
    need(freeze['status'] == 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF' and
         freeze['plan_sha256'] == plan['official_plan_sha256'] and
         freeze['wrapper_sha256'] == plan['wrapper_sha256'] and
         freeze['object_sha256'] == plan['object_sha256'] and
         freeze['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         freeze['compiler_calls'] == freeze['checker_calls'] == freeze['old_proof_replays'] == 0,
         'Only metadata was frozen from the actual compiled object')
    review = package / 'independent_hosted_review.json'
    copy_exact(review, gate / 'independent_replay_review.json', digest(review), review.stat().st_size)
    need(old_snapshot(inputs) == old, 'Metadata preparation preserved all original inputs')
    state['phase'] = 'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_AND_ONE_IMPORTED_AUDIT'
    state['official_wrapper_invocations'] = 1
    dump(STATE / 'official_invocation_started.json', {
        'status': 'OFFICIAL_WRAPPER_STARTED', 'hosted_plan_sha256': PLAN_SHA,
        'official_plan_sha256': plan['official_plan_sha256'], 'wrapper_sha256': plan['wrapper_sha256'],
        'source_commit': provenance['original_run']['head_sha'], 'run_id': provenance['original_run']['id'],
        'source_recompiles': 0, 'old_import_compiles': 0, 'old_proof_replays': 0,
        'object_sha256': plan['object_sha256'], 'compile_receipt_sha256': plan['compile_receipt_sha256']})
    child([sys.executable, '-B', '-E', str(gate / 'run_first_replay.py'), GROUP],
          STATE / 'official_wrapper.log', 2460, sanitized_environment())
    state['phase'] = 'ACTUAL_OFFICIAL_RECEIPT_READBACK'
    plan['_package'] = str(package)
    validate_official_result(plan, inputs, old, closure, evidence, provenance)
    state['phase'] = 'FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT'

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'Never repeat the original hosted official execution')
    evidence.mkdir()
    state = {'phase': 'SOURCE_AND_DISPATCH_PREFLIGHT', 'target_source_compilations': 0,
             'metadata_freezer_invocations': 0, 'official_wrapper_invocations': 0}
    try:
        execute(package, evidence, state)
    except BaseException as error:
        http_metadata = safe_metadata_http_failure(error, state)
        if http_metadata is not None:
            state['metadata_http_failure'] = http_metadata
        dump(evidence / 'failure.json', {
            'status': 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW', **state,
            'error_class': type(error).__name__, 'old_import_compiles': 0,
            'old_proof_replays': 0, 'no_automatic_retry': True,
            'actual_proof_stage_status_must_be_read_from_retained_original_receipts': True})
        raise RuntimeError('Hosted first official attempt incomplete; actual stages retained without retry') from None

if __name__ == '__main__':
    main()
