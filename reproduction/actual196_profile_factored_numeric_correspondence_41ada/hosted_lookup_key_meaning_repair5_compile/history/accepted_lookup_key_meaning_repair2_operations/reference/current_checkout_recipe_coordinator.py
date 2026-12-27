#!/usr/bin/env python3
"""One reviewed hosted first compile; official verification remains a separate task."""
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
D = ROOT / 'native_edge_admission_bridge/first_compile'
STATE = D / 'hosted_first_compile'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
STAGING = Path('/tmp/p196_native_edge_admission_bridge_first_compile_staging')
PLAN_SHA = '96d1ad9483cf86d6f982621c456121ad3d54e0f1730551786483b2bbc514e991'
PROTECTED_COUNT = int('93')
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge'
GROUP = 'NativeEdgeAdmissionBridge'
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
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as response:
            raw = response.read((8 << 20) + 1)
    except urllib.error.HTTPError as error:
        selected_headers = {}
        for name in ('X-RateLimit-Limit', 'X-RateLimit-Remaining', 'X-RateLimit-Used',
                     'X-RateLimit-Reset', 'Retry-After'):
            value = error.headers.get(name) if error.headers is not None else None
            selected_headers[name] = (int(value) if type(value) is str and
                                      re.fullmatch('[0-9]{1,20}', value) is not None else None)
        metadata = {
            'relative_endpoint': relative,
            'http_status': error.code,
            'selected_numeric_headers': selected_headers,
            'error_json_read_limit_bytes': 4096,
            'error_json_bytes_read': None,
            'provider_message': None,
            'provider_message_truncated': False,
            'error_json_read_or_parse_error_class': None,
        }
        try:
            error_raw = error.read(4096)
            metadata['error_json_bytes_read'] = len(error_raw)
            error_json = json.loads(error_raw.decode('utf-8'))
            message = error_json.get('message') if type(error_json) is dict else None
            if type(message) is str:
                message = message.replace(token, '<redacted>') if token else message
                message = re.sub(r'(?i)\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+)\b',
                                 '<redacted>', message)
                message = re.sub(r'(?i)\b(?:bearer|authorization|token)\s*[:=]?\s*[^\s,;]+',
                                 '<redacted>', message)
                message = re.sub(r'(?i)https?://[^\s<>"]+', '<url omitted>', message)
                message = ''.join(c if c.isprintable() else ' ' for c in message)
                metadata['provider_message_truncated'] = len(message) > 500
                metadata['provider_message'] = message[:500]
        except Exception as read_error:
            metadata['error_json_read_or_parse_error_class'] = type(read_error).__name__
        error.p196_http_metadata = metadata
        raise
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
    need(len(rows) == len({row['path'] for row in rows}) == PROTECTED_COUNT, 'Original complete protected entries')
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
    need(len(rows) == len(by_name) == inventory['required_dependency_modules'] == 33 and
         inventory['accepted_dependency_modules'] == 33 and inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 34 and inventory['module'] == MODULE,
         'Actual 33-pair inventory with genuine Prefix, Native and Edge FULL gates')
    direct = imported(source.read_text())
    need(direct == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation',
          'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization'], 'Exact new direct imports')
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
    need(dispatch['schema'] == plan['dispatch_schema'] and dispatch['mode'] == 'FIRST_NEW_TARGET_COMPILE_ONLY' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None, 'Exact reviewed single-parent dispatch')
    need(review['status'] == plan['required_review_status'] and review['module'] == MODULE and
         type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 33 and
         type(review['protected_paths']) is int and review['protected_paths'] == PROTECTED_COUNT and
         type(review['module_count']) is int and review['module_count'] == 1 and
         type(review['endpoint_count']) is int and review['endpoint_count'] == 3 and review['endpoints'] == plan['endpoints'] and
         review['target_closure'] == 34 and review['required_dependencies'] == 33 and review['source_sha256'] == plan['source_sha256'] and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Independent hosted operations scope')
    bindings = {'plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
                'source_manifest_sha256': digest(package / 'source_manifest.json'),
                'restorer_sha256': plan['restorer_sha256'], 'installer_sha256': plan['installer_sha256'],
                'requirements_sha256': plan['requirements_sha256'], 'harness_sha256': plan['harness_sha256'],
                'execution_inputs_sha256': plan['execution_inputs_sha256'],
                'workflow_sha256': plan['workflow_sha256'],
                'dependency_guard_sha256': plan['dependency_guard_sha256'],
                'dependency_binding_sha256': plan['dependency_binding_sha256'],
                'compile_contract_sha256': plan['compile_contract_sha256'],
                'acceptance_contracts_sha256': plan['acceptance_contracts_sha256'],
                'source_api_review_sha256': plan['source_api_review_sha256'],
                'endpoint_plan_sha256': plan['endpoint_plan_sha256'],
                'inventory_sha256': plan['inventory_sha256'],
                'accepted_import_receipt_sha256': plan['accepted_import_receipt_sha256'],
                'checkout_payload_index_sha256': plan['checkout_payload_index_sha256'],
                'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],
                'prefix_full_gate_sha256': plan['prefix_full_gate_sha256'],
                'additional_full_gates_sha256': plan['additional_full_gates_sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-hosted-native-edge-admission-bridge-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    parent_inventory = load_json(package / 'history/parent_source_inventory.json',
                                 plan['parent_source_inventory_sha256'])
    need(parent_inventory['commit'] == plan['compile_preparation_commit'] and
         parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 28,
         'All twenty-eight reviewed Bridge source-preparation files and retained history')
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
         'Original full protected map and new source preserved in actual compile')
    need(old_snapshot(inputs) == old, 'Original protections after compile')
    source_snapshot = checked(stage / 'source.lean.snapshot', plan['source_sha256'], 6224)
    checked(TARGET, plan['source_sha256'], 6224)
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
    need(len(new_closure) == 34, 'Genuine additive target closure')
    report = {
        'schema': 'p196-native-edge-admission-bridge-hosted-compiled-only-v1',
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
        'accepted_dependencies': 33, 'complete_closure': new_closure,
        'original_protected_paths': PROTECTED_COUNT, 'actual_compile_protection_entries': len(cr['protected_inputs_before']),
        'old_inputs_unchanged': True, 'old_import_compiles': 0, 'old_proof_replays': 0,
        'official_replays': 0, 'fresh_imported_axiom_audits': 0, 'full_kernel_acceptance': False,
        'planned_official_endpoints': plan['endpoints'],
        'original_source_boundary': 'SOURCE_ONLY_PREPARATION_HISTORY_PRESERVED',
        'required_next_stage': 'Independent review of a same-object official replay and four fresh imported endpoint audits.',
        'P196': 'UNRESOLVED'}
    dump(STATE / 'compiled_only_report.json', report)
    dump(evidence / 'completion.json', {
        'status': report['status'], 'report_sha256': digest(STATE / 'compiled_only_report.json'),
        'actual_compile_receipt_sha256': report['compile_receipt_sha256'],
        'official_replays': 0, 'old_import_compiles': 0, 'old_proof_replays': 0})
    print(json.dumps({'status': report['status'], 'module': MODULE,
                      'object_sha256': cr['object_sha256'], 'report_sha256': digest(STATE / 'compiled_only_report.json')}))

def require_prefix_full(package, plan):
    need(plan['prefix_full_acceptance_pending'] is False,
         'Genuine Prefix FULL acceptance is still unbound; no provider or restoration call is allowed')
    gate = load_json(package / 'prefix_full_gate.json', plan['prefix_full_gate_sha256'])
    need(gate['schema'] == 'p196-native-edge-prefix-full-activation-gate-v1' and
         gate['status'] == 'BOUND_GENUINE_PREFIX_FULL_ACCEPTANCE' and
         gate['full_acceptance_pending'] is False,
         'Exact actual Prefix FULL activation gate')
    known = gate['known_strict']
    need(known == {"module":"P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation","source_sha256":"a21897e7e0d3da0afb4bd96c712fcceaab21c18f3b41ec2c575cbf80085537ba","source_bytes":17533,"object_sha256":"674d2e99171821fc20501480760414cf398854d6a1185ec8ffcf8367918ab81c","object_bytes":920064,"compile_receipt_sha256":"9d51395e2a4de5f06f710863ce898119173f76dcbba6d53023ec35cbf799cad7","accepted_dependency_modules":30,"target_closure":31},
         'The same original successful Prefix source, object and strict receipt')
    required_full = gate['required_full_scope']
    need(required_full == {"official_replay_count":1,"endpoint_count":4,"endpoints":["Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation.prefix_delta_relabel","Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation.acceptance_delta_relabel","Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation.prefix_delta_same_assignment","Agent104.DFASafety.NativeCNF.PrefixAcceptanceContinuation.acceptance_delta_preserves_same_assignment"]},
         'Exactly one Prefix replay and four original imported endpoint audits')
    strict = load_json(package / 'reference/prefix_strict/root_strict_adoption.json',
                       gate['strict_acceptance_sha256'])
    receipt = load_json(package / 'reference/prefix_strict/compile_receipt.json',
                        known['compile_receipt_sha256'])
    need(strict['schema'] == 'p196-root-prefix-boolean-repair1-original-strict-adoption-v1' and
         strict['status'] == 'ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING' and
         strict['original_intake_closed'] is True and strict['official_replays'] == 0 and
         strict['full_kernel_acceptance'] is False and strict['accepted_imports'] == 30 and
         strict['closure'] == 31 and strict['protections'] == 72,
         'Original accepted strict-only boundary remains unchanged')
    for key in ('module', 'source_sha256', 'source_bytes', 'object_sha256',
                'object_bytes', 'compile_receipt_sha256'):
        need(strict[key] == known[key], 'Original strict selector: ' + key)
    need(receipt['status'] == 'COMPILER_SUCCESS' and receipt['returncode'] == 0 and
         receipt['source_sha256'] == known['source_sha256'] and
         receipt['object_sha256'] == known['object_sha256'] and
         receipt['object_bytes'] == known['object_bytes'] and
         receipt['protected_inputs_before'] == receipt['protected_inputs_after'] and
         len(receipt['protected_inputs_before']) == 72 and receipt['protected_inputs_unchanged'] is True,
         'Genuine same-object successful compile receipt')
    roles = ('root_full_acceptance', 'primary', 'official_receipt', 'invocation_receipt', 'official_report')
    need(type(gate['actual']) is dict and set(gate['actual']) == set(roles) and
         type(gate['actual_schemas']) is dict and set(gate['actual_schemas']) == set(roles) and
         type(gate['actual_statuses']) is dict and set(gate['actual_statuses']) == set(roles),
         'All five genuine FULL evidence roles and actual schemas must be bound')

    def selected(document, path):
        need(type(path) is list and 1 <= len(path) <= 8 and
             all(type(key) is str and 1 <= len(key) <= 128 for key in path),
             'Bounded exact actual-evidence field selector')
        value = document
        for key in path:
            need(type(value) is dict and key in value, 'Actual evidence field is present')
            value = value[key]
        return value

    documents, pins = {}, {}
    for role in roles:
        row = gate['actual'][role]
        need(type(row) is dict and set(row) == {'path', 'sha256', 'bytes'} and
             row['path'] == 'reference/prefix_full/' + role + '.json' and
             type(row['bytes']) is int and 0 < row['bytes'] <= (4 << 20) and
             type(row['sha256']) is str and re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None,
             'Exact required Prefix FULL evidence descriptor: ' + role)
        document = load_json(checked(package / safe_relative(row['path']), row['sha256'], row['bytes']))
        need(type(document) is dict and document.get('schema') == gate['actual_schemas'][role] and
             gate['actual_schemas'][role] is not None, 'Exact genuine schema: ' + role)
        status = gate['actual_statuses'][role]
        need(type(status) is dict and set(status) == {'selector', 'value'} and
             type(status['value']) is str and 1 <= len(status['value']) <= 256 and
             selected(document, status['selector']) == status['value'], 'Exact actual status: ' + role)
        documents[role], pins[role] = document, row['sha256']
    expected_root = {
        'module': known['module'], 'source_sha256': known['source_sha256'],
        'object_sha256': known['object_sha256'], 'object_bytes': known['object_bytes'],
        'compile_receipt_sha256': known['compile_receipt_sha256'],
        'primary_sha256': pins['primary'], 'official_receipt_sha256': pins['official_receipt'],
        'invocation_receipt_sha256': pins['invocation_receipt'],
        'official_report_sha256': pins['official_report'], 'full_kernel_acceptance': True,
        'official_replay_count': 1, 'endpoints': required_full['endpoints'],
    }
    expected_primary = {key: expected_root[key] for key in
                        ('module', 'source_sha256', 'object_sha256', 'object_bytes',
                         'compile_receipt_sha256')}
    expected_primary['all_checks_pass'] = True
    for role, field_name, expected in [
            ('root_full_acceptance', 'actual_root_fields', expected_root),
            ('primary', 'actual_primary_fields', expected_primary)]:
        fields = gate[field_name]
        need(type(fields) is dict and set(fields) == set(expected), 'Complete same-object FULL field map')
        for key, value in expected.items():
            observed = selected(documents[role], fields[key])
            need(type(observed) is type(value) and observed == value,
                 'Same-object genuine FULL selector: ' + role + '/' + key)
    need(type(gate['actual_full_acceptance_commit']) is str and
         re.fullmatch('[0-9a-f]{40}', gate['actual_full_acceptance_commit']) is not None and
         type(gate['actual_official_source_commit']) is str and
         re.fullmatch('[0-9a-f]{40}', gate['actual_official_source_commit']) is not None and
         type(gate['actual_official_run_id']) is int and gate['actual_official_run_id'] > 0 and
         type(gate['actual_official_job_id']) is int and gate['actual_official_job_id'] > 0 and
         gate['actual_official_run_attempt'] == 1,
         'Actual accepted Prefix official provenance must be bound')
    return {'status': 'PASS_GENUINE_PREFIX_FULL_SAME_OBJECT_GATE',
            'module': known['module'], 'source_sha256': known['source_sha256'],
            'object_sha256': known['object_sha256'], 'object_bytes': known['object_bytes'],
            'compile_receipt_sha256': known['compile_receipt_sha256'],
            'actual_evidence_sha256': pins, 'old_import_compiles': 0, 'old_proof_replays': 0}

def require_additional_full_dependencies(package, plan):
    need(plan['additional_full_acceptance_pending'] is False,
         'Native and Edge FULL bindings must be genuine before provider or restoration calls')
    gate = load_json(package / 'additional_full_gates.json', plan['additional_full_gates_sha256'])
    modules = [
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation',
    ]
    need(gate['schema'] == 'p196-native-edge-admission-bridge-additional-full-dependency-gates-v1' and
         gate['status'] == 'BOUND_GENUINE_NATIVE_AND_EDGE_FULL_ACCEPTANCE' and
         gate['module'] == MODULE and gate['full_acceptance_pending'] is False and
         gate['required_modules'] == modules and len(gate['gates']) == 2 and
         [row['module'] for row in gate['gates']] == modules,
         'Exactly the two additional actual dependency gates')
    scopes = [
        ('d3152b390823732daa0df3232eaea02072d2ce31205e9f79b8aa0ab6a7865c77', 14005, 13, 14, [
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.valid_fold_ready',
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.successor_fold_eq_stepWord',
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.native_edge_admitted']),
        ('e1aee1a846b632797a150ec52a7b2bfb8c79fbd5ad8e2c9cf1e89e14c3a2f362', 14846, 31, 32, [
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.acceptance_cache_reuse',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.edge_delta_relabel',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.checked_edge_preserves_same_assignment',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.checked_edge_trace_preserves_same_assignment']),
    ]

    def selected(document, path):
        need(type(path) is list and 1 <= len(path) <= 8 and
             all(type(key) is str and 1 <= len(key) <= 128 for key in path),
             'Bounded actual dependency field selector')
        value = document
        for key in path:
            need(type(value) is dict and key in value, 'Actual dependency field is present')
            value = value[key]
        return value

    output = {}
    roles = ('root_full_acceptance', 'primary', 'official_receipt',
             'invocation_receipt', 'official_report')
    for number, row in enumerate(gate['gates']):
        source_sha, source_bytes, dependencies, closure, endpoints = scopes[number]
        need(row['full_acceptance_pending'] is False and row['source_sha256'] == source_sha and
             row['source_bytes'] == source_bytes and row['accepted_dependencies'] == dependencies and
             row['target_closure'] == closure and row['endpoint_count'] == len(endpoints) and
             row['endpoints'] == endpoints and
             type(row['object_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', row['object_sha256']) is not None and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64 and
             type(row['compile_receipt_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', row['compile_receipt_sha256']) is not None,
             'Exact source, actual object and accepted scope')
        need(type(row['actual_full_acceptance_commit']) is str and
             re.fullmatch('[0-9a-f]{40}', row['actual_full_acceptance_commit']) is not None and
             type(row['actual_official_source_commit']) is str and
             re.fullmatch('[0-9a-f]{40}', row['actual_official_source_commit']) is not None and
             type(row['actual_run_id']) is int and row['actual_run_id'] > 0 and
             type(row['actual_job_id']) is int and row['actual_job_id'] > 0 and
             type(row['actual_attempt']) is int and row['actual_attempt'] == 1 and
             row['old_import_compiles'] == row['old_proof_replays'] == 0,
             'Genuine original acceptance and source/run/job binding')
        need(set(row['actual']) == set(row['schemas']) == set(row['statuses']) == set(roles),
             'Complete five-role actual dependency evidence')
        documents, pins = {}, {}
        directory = 'reference/' + ('native_full' if number == 0 else 'edge_full') + '/'
        for role in roles:
            item = row['actual'][role]
            need(type(item) is dict and set(item) == {'path', 'sha256', 'bytes'} and
                 item['path'] == directory + role + '.json' and
                 type(item['bytes']) is int and 0 < item['bytes'] <= (4 << 20) and
                 type(item['sha256']) is str and
                 re.fullmatch('[0-9a-f]{64}', item['sha256']) is not None,
                 'Exact regular original dependency evidence descriptor')
            document = load_json(checked(package / safe_relative(item['path']),
                                         item['sha256'], item['bytes']))
            need(type(document) is dict and type(row['schemas'][role]) is str and
                 document.get('schema') == row['schemas'][role] and
                 type(row['statuses'][role]) is str and
                 document.get('status') == row['statuses'][role],
                 'Exact original schema and actual status')
            documents[role], pins[role] = document, item['sha256']
        expected_root = {
            'module': row['module'], 'source_sha256': source_sha,
            'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes'],
            'compile_receipt_sha256': row['compile_receipt_sha256'],
            'primary_sha256': pins['primary'], 'official_receipt_sha256': pins['official_receipt'],
            'invocation_receipt_sha256': pins['invocation_receipt'],
            'official_report_sha256': pins['official_report'],
            'full_kernel_acceptance': True, 'official_replay_count': 1,
            'endpoints': endpoints, 'accepted_dependencies': dependencies, 'target_closure': closure,
        }
        expected_primary = {key: expected_root[key] for key in
                            ('module', 'source_sha256', 'object_sha256', 'object_bytes')}
        if number == 0:
            expected_primary['compile_receipt_sha256'] = row['compile_receipt_sha256']
            expected_primary['all_checks_pass'] = True
        else:
            expected_primary.update({
                'checks_total': 52, 'checks_pass': 52,
                'official_receipt_sha256': pins['official_receipt'],
                'official_report_sha256': pins['official_report'],
                'invocation_receipt_sha256': pins['invocation_receipt'],
            })
        for role, field, expected in (
                ('root_full_acceptance', 'root_selectors', expected_root),
                ('primary', 'primary_selectors', expected_primary)):
            need(type(row[field]) is dict and set(row[field]) == set(expected),
                 'Every required same-object FULL selector is explicit')
            for key, value in expected.items():
                actual = selected(documents[role], row[field][key])
                need(type(actual) is type(value) and actual == value,
                     'Exact same-object actual FULL selector')
        for role in ('root_full_acceptance', 'primary'):
            document = documents[role]
            need(document['source_commit'] == row['actual_official_source_commit'] and
                 document['run_id'] == row['actual_run_id'] and document['job_id'] == row['actual_job_id'] and
                 document['attempt'] == row['actual_attempt'],
                 'Same original source run job and attempt in each actual acceptance record')
        report = documents['official_report']
        need(report['source_commit'] == row['actual_official_source_commit'] and
             report['run_id'] == row['actual_run_id'] and report['run_attempt'] == row['actual_attempt'],
             'Same original source run and attempt in the completed dependency report')
        need(report['module'] == row['module'] and report['source_sha256'] == source_sha and
             report['object_sha256'] == row['object_sha256'] and
             report['object_bytes'] == row['object_bytes'] and
             report['original_compile_receipt_sha256'] == row['compile_receipt_sha256'] and
             report['source_recompiles'] == report['old_import_compiles'] == report['old_proof_replays'] == 0 and
             report['same_object_replays'] == 1 and
             type(report['complete_closure']) is dict and len(report['complete_closure']) == closure,
             'Original completed dependency report and exact closure')
        for module, pair in report['complete_closure'].items():
            need(type(module) is str and module.startswith('P196.') and
                 type(pair) is dict and set(pair) == {'source', 'object'} and
                 all(type(pin) is str and re.fullmatch('[0-9a-f]{64}', pin) is not None
                     for pin in pair.values()), 'Exact dependency source/object pair')
        need(report['complete_closure'][row['module']] ==
             {'source': source_sha, 'object': row['object_sha256']},
             'Same actual new dependency pair')
        output[row['module']] = {
            'source_sha256': source_sha, 'object_sha256': row['object_sha256'],
            'object_bytes': row['object_bytes'], 'complete_closure': report['complete_closure'],
            'actual_evidence_sha256': pins, 'old_import_compiles': 0, 'old_proof_replays': 0,
        }
    return {'status': 'PASS_GENUINE_NATIVE_AND_EDGE_FULL_SAME_OBJECT_GATES',
            'modules': output, 'old_import_compiles': 0, 'old_proof_replays': 0}

def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(plan['status'] == 'BOUND_ALL_FULL_FIRST_COMPILE_PENDING_ACTIVATION' and
         plan['module'] == MODULE and plan['module_count'] == 1 and plan['endpoint_count'] == 3 and
         plan['endpoints'] == ['Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge.request_native_word','Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge.native_edge_admission','Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge.checked_native_trace_preserves_same_assignment'] and
         plan['accepted_dependencies'] == 33 and
         plan['protected_paths'] == PROTECTED_COUNT and plan['required_dependencies'] == 33 and plan['target_closure'] == 34 and
         plan['hosted_target_compile_limit'] == 1 and plan['official_replays'] == 0 and
         plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592,
         'Frozen first-compile-only scope')
    need(plan['source_api_review_pending'] is False and
         type(plan['source_api_review_sha256']) is str and
         re.fullmatch('[0-9a-f]{64}', plan['source_api_review_sha256']) is not None,
         'Genuine Root source/API review must be bound before provider context')
    additional_full = require_additional_full_dependencies(package, plan)
    dump(evidence / 'additional_full_readback.json', additional_full)
    prefix_full = require_prefix_full(package, plan)
    dump(evidence / 'prefix_full_readback.json', prefix_full)
    workspace, parent_inventory, provenance = context(package, plan, evidence)
    checked(package / 'compile_source/independent_source_API_review.json', plan['source_preparation_review_sha256'])
    guard_source = checked(package / 'require_actual_dependencies.py', plan['dependency_guard_sha256'])
    spec = importlib.util.spec_from_file_location('p196_edge_acceptance_continuation_accepted_closure_guard', guard_source)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    dependency_readback = guard.require_dependencies(package, plan)
    need(dependency_readback['status'] == 'PASS_EXACT_ACCEPTED_BASE_PREFIX_NATIVE_EDGE_FULL_IMPORT_BINDING' and
         dependency_readback['accepted_dependency_modules'] == 33 and
         dependency_readback['complete_target_closure'] == 34 and
         dependency_readback['protected_paths'] == PROTECTED_COUNT and
         dependency_readback['compiler_calls'] == dependency_readback['checker_calls'] ==
         dependency_readback['old_proof_replays'] == 0, 'Actual accepted dependencies bound before restoration')
    dump(evidence / 'actual_dependencies.json', dependency_readback)
    need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists(),
         'Fresh hosted roots; no second attempt')
    need(shutil.disk_usage(ROOT.parent).free >= 8 * 1024**3, 'Eight GiB reserved for exact hosted restoration')
    ROOT.mkdir()
    STATE.mkdir(parents=True)
    dump(STATE / 'started.json', {
        'status': 'FIRST_HOSTED_EXECUTION_RUNNING', 'hosted_plan_sha256': PLAN_SHA,
        'source_commit': provenance['original_run']['head_sha'], 'run_id': provenance['original_run']['id'],
        'original_local_installation_status': 'NOT_REQUESTED', 'original_local_compiler_commands_dispatched': 0,
        'compile_helper_invocations': 0, 'official_replays': 0})
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    state['phase'] = 'EXACT_INPUT_RESTORATION'
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, dict(os.environ))
    restored = load_json(STATE / 'restored_inputs.json')
    need(restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['p196_compilations'] == restored['p196_replays'] == 0,
         'Actual byte restoration completed without P196 proof')
    state['phase'] = 'NEW_SOURCE_MATERIALIZATION'
    for row in parent_inventory['files']:
        copy_exact(workspace / plan['parent_source_prefix'] / row['path'], D / 'prepared_source' / row['path'],
                   row['sha256'], row['bytes'])
    files = plan['compile_source_files']
    required = {'NativeEdgeAdmissionBridge.lean.txt', 'independent_source_API_review.json',
                'first_compile_contract.json', 'harness/compile_new_module.py',
                'harness/execution_inputs.json', 'harness/import_inventory.json', 'harness/endpoint_plan.json'}
    need(len(files) == len({row['path'] for row in files}) == 7 and
         {row['path'] for row in files} == required, 'Exactly the new reviewed compile source files')
    for row in files:
        name = safe_relative(row['path'])
        copy_exact(package / 'compile_source' / name, D / 'compile_preparation' / name,
                   row['sha256'], row['bytes'])
    checked(D / 'compile_preparation/first_compile_contract.json', plan['compile_contract_sha256'])
    inputs = load_json(D / 'compile_preparation/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    old = old_snapshot(inputs)
    need(restored['restored_files'] == old, 'Restoration equals the complete original protected map exactly')
    inventory = load_json(D / 'compile_preparation/harness/import_inventory.json', plan['inventory_sha256'])
    closure = installed_closure(inventory, D / 'compile_preparation/NativeEdgeAdmissionBridge.lean.txt', old)
    need(closure == dependency_readback['accepted_module_pins'], 'Installed pairs equal all actual accepted reports')
    checked(package / 'install_new_source.py', plan['installer_sha256'])
    state['phase'] = 'NEW_SOURCE_INSTALLATION'
    child([sys.executable, '-B', '-E', str(package / 'install_new_source.py')],
          STATE / 'new_source_installation.log', 180, sanitized_environment())
    installation = load_json(D / 'first_compile_installation.json')
    need(installation['status'] == 'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL' and
         installation['compiler_calls'] == installation['checker_calls'] == 0 and
         installation['old_protected_inputs_unchanged'] is True and installation['old_protected_rows'] == PROTECTED_COUNT and
         installation['source_sha256'] == plan['source_sha256'] and installation['harness_sha256'] == plan['harness_sha256'] and
         installation['compile_contract_sha256'] == plan['compile_contract_sha256'],
         'Actual new installation without compiler')
    checked(D / 'harness/compile_new_module.py', plan['harness_sha256'])
    checked(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    need(old_snapshot(inputs) == old and not TARGET.with_suffix('.olean').exists() and
         not (D / 'compile_history').exists() and not STAGING.exists(), 'First compile remains fresh')
    need(plan['compiler_command'] == [
        'python3', '-B', 'native_edge_admission_bridge/first_compile/harness/compile_new_module.py', MODULE,
        '--group', GROUP, '--seconds', '60', '--stack-kib', '262144'], 'Unchanged reviewed compiler-helper command')
    state['phase'] = 'FIRST_NEW_TARGET_COMPILE'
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
            'provider_http_failure': getattr(error, 'p196_http_metadata', None),
            'old_import_compiles': 0, 'old_proof_replays': 0,
            'no_automatic_retry': True,
            'actual_compile_status_must_be_read_from_retained_original_stage': True})
        raise RuntimeError('Hosted first compile incomplete; original evidence is retained without retry') from None

if __name__ == '__main__':
    main()
