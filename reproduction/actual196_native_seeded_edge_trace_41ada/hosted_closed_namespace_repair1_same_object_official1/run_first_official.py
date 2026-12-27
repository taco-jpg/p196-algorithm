#!/usr/bin/env python3
"""Restore one accepted compiled object and perform only same-object kernel and fresh imported audit stages."""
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
D = ROOT / 'native_seeded_edge_trace/closed_namespace_repair1_compile'
OLDSTATE = D / 'hosted_first_compile'
OD = ROOT / 'native_seeded_edge_trace/closed_namespace_repair1_same_object_official1'
STATE = OD / 'hosted_official'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
STAGING = Path('/tmp/p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging')
PLAN_SHA = 'dc965fca4d550c94eb44c709ef5d185e4553e80a9a9bbbba7f8883148a4d9021'
PROTECTED_COUNT = int('123')
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace'
GROUP = 'NativeSeededEdgeTrace'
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
    need(len(rows) == len(by_name) == inventory['required_dependency_modules'] == 40 and
         inventory['accepted_dependency_modules'] == 40 and inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 41 and inventory['module'] == MODULE,
         'Actual 40-pair inventory with genuine Constructor and FiniteTrace FULL records')
    direct = imported(source.read_text())
    need(direct == inventory['direct_p196_imports'] ==
         ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"], 'Exact new direct imports')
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
    stage = STAGING / GROUP / 'attempt_0001'
    need(target.parent == stage and target.name in
         {'compiler.log', 'started.json', 'receipt.json', 'mirrors.json', 'module.olean', 'source.lean.snapshot'} and
         source.parent == D / 'saved_compile_stage' and source.name == target.name,
         'Only the six exact saved original stage destinations may be materialized')
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.parent.resolve() == stage and source.parent.resolve().is_relative_to(ROOT),
         'Saved stage and owned byte source have exact non-symlink parents')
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
    need(dispatch['schema'] == plan['dispatch_schema'] and dispatch['mode'] == 'SAME_OBJECT_OFFICIAL_ONLY' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None, 'Exact reviewed single-parent dispatch')
    need(review['status'] == plan['required_review_status'] and review['module'] == MODULE and
         type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 40 and
         type(review['protected_paths']) is int and review['protected_paths'] == PROTECTED_COUNT and
         type(review['module_count']) is int and review['module_count'] == 1 and
         type(review['endpoint_count']) is int and review['endpoint_count'] == 2 and review['endpoints'] == plan['endpoints'] and
         review['target_closure'] == 41 and review['required_dependencies'] == 40 and review['source_sha256'] == plan['source_sha256'] and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Independent hosted operations scope')
    need(type(review['planned_new_target_compiles']) is int and review['planned_new_target_compiles'] == 0 and
         review['planned_same_object_kernel_replays'] == 1 and
         review['planned_fresh_imported_axiom_audits'] == 1 and
         review['target_source_modified_for_audit'] is False,
         'Independent review covers only the two new official stages')
    need(review['decoder_source_reviewed'] is True and
         review['decoder_status'] == plan['required_decoder_status'] and
         review['diagnostic_role_count'] == 29 and review['decoder_evaluation_calls'] == 0,
         'The new 29-role decoder must have separate source acceptance before activation')
    bindings = {
        'plan_sha256': PLAN_SHA,
        'coordinator_sha256': digest(Path(__file__)),
        'source_manifest_sha256': digest(package / 'source_manifest.json'),
        'restorer_sha256': plan['restorer_sha256'],
        'requirements_sha256': plan['requirements_sha256'],
        'actual_compile_binding_sha256': plan['actual_compile_binding_sha256'],
        'original_compile_Root_acceptance_sha256': plan['original_compile_Root_acceptance_sha256'],
        'original_compile_peer_sha256': plan['original_compile_peer_sha256'],
        'original_stage_materialization_sha256': plan['original_stage_materialization_sha256'],
        'execution_inputs_sha256': plan['execution_inputs_sha256'],
        'workflow_sha256': plan['workflow_sha256'],
        'compile_contract_sha256': plan['compile_contract_sha256'],
        'source_api_review_sha256': plan['source_api_review_sha256'],
        'endpoint_plan_sha256': plan['endpoint_plan_sha256'],
        'inventory_sha256': plan['inventory_sha256'],
        'accepted_import_receipt_sha256': plan['accepted_import_receipt_sha256'],
        'checkout_payload_index_sha256': plan['checkout_payload_index_sha256'],
        'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],
        'source_Root_API_adoption_sha256': plan['source_Root_API_adoption_sha256'],
        'constructor_full_acceptance_sha256': plan['constructor_full_acceptance_sha256'],
        'finite_trace_full_acceptance_sha256': plan['finite_trace_full_acceptance_sha256'],
        'official_wrapper_sha256': plan['official_wrapper_sha256'],
        'official_helper_sha256': plan['official_helper_sha256'],
        'stdout_producer_sha256': plan['stdout_producer_sha256'],
        'owned_decoder_source_sha256': plan['owned_decoder_source_sha256'],
        'owned_decoder_contract_sha256': plan['owned_decoder_contract_sha256'],
        'expected_official_protection_shape_sha256': plan['expected_official_protection_shape_sha256'],
        'original_compile_plan_sha256': plan['original_compile_plan_sha256'],
        'restoration_additions_sha256': plan['restoration_additions_sha256'],
    }
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-hosted-native-seeded-edge-trace-same-object-official-only-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    parent_inventory = load_json(package / 'history/parent_source_inventory.json',
                                 plan['parent_source_inventory_sha256'])
    need(parent_inventory['commit'] == plan['compile_preparation_commit'] and
         parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 8,
         'All eight exact Root namespace-repair source and reference paths')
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
    listing = api('actions/runs?head_sha=' + head + '&event=push&per_page=100', token)
    need(type(listing['total_count']) is int and listing['total_count'] == len(listing['workflow_runs']) == 1,
         'One complete unfiltered source push-run collection')
    need(all(row['id'] == int(run_text) and row['head_sha'] == head and
             row['path'] == plan['workflow_path'] and row['event'] == 'push'
             for row in listing['workflow_runs']), 'No other run shares this official source')
    jobs = api('actions/runs/' + run_text + '/jobs?filter=all&per_page=100', token)
    need(type(jobs['total_count']) is int and jobs['total_count'] == len(jobs['jobs']) == 1,
         'One complete current official job collection')
    job = jobs['jobs'][0]
    need(type(job['id']) is int and job['id'] > 0 and job['run_id'] == int(run_text) and
         job['name'] == env.get('GITHUB_JOB') == plan['job_name'], 'Exact current official-only job')
    official_tuple = {'source_commit': head, 'source_tree': commit['tree']['sha'],
                      'operations_parent': dispatch['expected_parent'], 'run_id': int(run_text),
                      'job_id': job['id'], 'run_attempt': 1, 'event': 'push',
                      'branch': plan['branch'], 'workflow_path': plan['workflow_path']}
    need(head != plan['original_compile_tuple']['source_commit'] and
         int(run_text) != plan['original_compile_tuple']['run_id'], 'A distinct official-only execution')
    observed = {'status': 'EXACT_REVIEWED_SAME_OBJECT_OFFICIAL_ONLY_CONTEXT', 'source_commit': commit,
                'original_run': run, 'source_run_listing': listing, 'jobs': jobs, 'dispatch': dispatch,
                'independent_review_sha256': digest(review_path), 'bindings': bindings,
                'original_compile_tuple': plan['original_compile_tuple'], 'official_tuple': official_tuple,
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
def bind_original_compile(package, plan, evidence):
    binding = load_json(package / 'actual_compile_binding.json', plan['actual_compile_binding_sha256'])
    root = load_json(package / 'original_compile_acceptance/Root_strict_acceptance.json',
                     plan['original_compile_Root_acceptance_sha256'])
    peer = load_json(package / 'original_compile_acceptance/independent_review.json',
                     plan['original_compile_peer_sha256'])
    expected_root = {"status": "PASS_ROOT_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_STRICT_COMPILE", "actual": {"source_commit": "f730928bbec6205e6a793250647e95a30679e5ce", "source_tree": "80e5bc269b7d7730247cabb2ac4980fc65725543", "operations_parent": "ad9c178009c56681e859d20f72f28a5e5c5141dc", "run_id": 52051090231, "job_id": 160942058639, "run_attempt": 1, "event": "push", "branch": "research/41ada-native-seeded-edge-trace-closed-namespace-repair1-compile", "workflow_path": ".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile.yml", "conclusion": "failure"}, "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "source": {"bytes": 7569, "sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049"}, "object": {"bytes": 132912, "sha256": "07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26", "git_blob": "b5e739155d9f77e4d0353ac473d5f9007f773880"}, "accepted_imports": 40, "total_closure": 41, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"], "endpoint_count": 2, "compiler_status": "COMPILER_SUCCESS", "returncode": 0, "prior_protections": 123, "compile_protections": 124, "all_protected_inputs_unchanged": True, "source_compiler_calls": 1, "official_wrapper_launches": 1, "actual_kernel_calls": 0, "actual_fresh_axiom_audits": 0, "independent_actual_review_pending": False, "root_strict_acceptance": True, "strict_compilation_acceptance": True, "full_kernel_acceptance": False, "source_recompile_permitted_by_this_record": False, "original_and_decoder_closed": True, "complete_custody": "984510254767c1350d7878b9277bf22eee70ede3", "independent_review_commit": "d75b2d57aae5d0e0a89800eb0f117d51ee6e0847", "independent_current_failures": 0, "actual_axiom_lists": None}
    expected_peer = {"status": "PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_ORIGINAL_STRICT_COMPILE", "compile_status": "ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING", "official_status": "VERIFIED_ACTUAL_PRE_HELPER_WRAPPER_STATUS_SELECTOR_FAILURE", "reviewed_custody_commit": "984510254767c1350d7878b9277bf22eee70ede3", "reviewed_custody_tree": "72b2b4053745ce568aceef062f550e537b806868", "source_commit": "f730928bbec6205e6a793250647e95a30679e5ce", "source_tree": "80e5bc269b7d7730247cabb2ac4980fc65725543", "operations_parent": "ad9c178009c56681e859d20f72f28a5e5c5141dc", "run_id": 52051090231, "job_id": 160942058639, "attempt": 1, "event": "push", "branch": "research/41ada-native-seeded-edge-trace-closed-namespace-repair1-compile", "workflow_path": ".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile.yml", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "module_count": 1, "endpoint_count": 2, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"], "source_sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "source_git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049", "source_bytes": 7569, "object_sha256": "07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26", "object_git_blob": "b5e739155d9f77e4d0353ac473d5f9007f773880", "object_bytes": 132912, "compile_receipt_sha256": "72121ddcd5a0af1b359513c9a8c6efa18e4e177e1ce5f5381a86e43f72577fe1", "compile_report_sha256": "926b5b8cc6c0fd65b6eb1201bc0c365ea3058a601331924bf44835ac15693d27", "compiler_status": "COMPILER_SUCCESS", "compiler_returncode": 0, "first_timeout_seconds": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True, "accepted_dependencies": 40, "required_dependencies": 40, "complete_target_closure": 41, "physical_import_paths": 80, "original_protected_inputs": 123, "actual_compile_protection_entries": 124, "protected_inputs_unchanged": True, "current_source_target_compilations": 1, "compiler_helper_invocations": 1, "official_wrapper_attempts": 1, "official_helper_main_calls": 0, "official_replays": 0, "fresh_imported_axiom_audits": 0, "target_axiom_print_commands": 0, "target_source_modified_for_audit": False, "old_import_compiles": 0, "old_proof_replays": 0, "full_kernel_acceptance": False, "original_intake_closed": True, "original_log_requests": 1, "decoder_invocations": 1, "original_artifact_reads": 0, "current_object_must_be_preserved_without_recompile": True}
    for label, record, fields in [('Root', root, expected_root), ('independent', peer, expected_peer)]:
        for key, wanted in fields.items():
            observed = record[key]
            need(type(observed) is type(wanted) and observed == wanted,
                 'Exact current strict compile acceptance consumer: ' + label + '/' + key)
    need(binding['status'] == 'BOUND_ACCEPTED_ORIGINAL_COMPILE_TO_DISTINCT_SAME_OBJECT_OFFICIAL_ONLY' and
         binding['actual_compile_acceptance_pending'] is False and
         binding['original_compile_tuple'] == plan['original_compile_tuple'] and
         binding['current_Root_compile_acceptance']['sha256'] == plan['original_compile_Root_acceptance_sha256'] and
         binding['current_compile_peer']['sha256'] == plan['original_compile_peer_sha256'] and
         binding['current_Root_compile_acceptance']['commit'] == plan['original_compile_Root_acceptance_commit'] and
         binding['current_compile_peer']['commit'] == plan['original_compile_peer_commit'] and
         root['independent_review']['sha256'] == plan['original_compile_peer_sha256'] and
         root['compile_receipt']['sha256'] == peer['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         root['compiled_only_report']['sha256'] == peer['compile_report_sha256'] == plan['compiled_report_sha256'],
         'Genuine current Root and independent strict acceptance bind the original receipt and report')
    need(binding['source']['sha256'] == root['source']['sha256'] == plan['source_sha256'] and
         binding['source']['bytes'] == root['source']['bytes'] == plan['source_bytes'] and
         binding['source']['git_blob'] == root['source']['git_blob'] == plan['source_git_blob'] and
         binding['object']['sha256'] == root['object']['sha256'] == plan['object_sha256'] and
         binding['object']['bytes'] == root['object']['bytes'] == plan['object_bytes'] and
         binding['object']['git_blob'] == root['object']['git_blob'] == plan['object_git_blob'] and
         binding['planned_new_target_compiles'] == 0 and binding['full_kernel_acceptance'] is False,
         'The exact saved object is only strictly compiled; no existing FULL or permission to recompile')
    checked(package / 'original_compile_evidence/raw_exports/compiler_stage_receipt.raw',
            plan['compile_receipt_sha256'], root['compile_receipt']['bytes'])
    checked(package / 'original_compile_evidence/raw_exports/compiled_only_report.raw',
            plan['compiled_report_sha256'], root['compiled_only_report']['bytes'])
    observed = {
        'status': 'PASS_BOUND_ACCEPTED_ORIGINAL_COMPILE_FOR_OFFICIAL_ONLY',
        'module': MODULE, 'original_compile_tuple': binding['original_compile_tuple'],
        'source': root['source'], 'object': root['object'],
        'Root_strict_acceptance_sha256': plan['original_compile_Root_acceptance_sha256'],
        'independent_strict_acceptance_sha256': plan['original_compile_peer_sha256'],
        'compile_receipt_sha256': plan['compile_receipt_sha256'],
        'compile_report_sha256': plan['compiled_report_sha256'],
        'original_protected_paths': 123, 'actual_compile_protections': 124,
        'accepted_dependencies': 40, 'complete_target_closure': 41,
        'original_compiler_invocations': 1, 'original_wrapper_invocations': 1,
        'original_kernel_replays': 0, 'original_imported_axiom_audits': 0,
        'compiler_calls': 0, 'checker_calls': 0, 'old_validators_replayed': 0,
        'full_kernel_acceptance': False}
    dump(evidence / 'actual_compile_acceptance.json', observed)
    return binding

def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(plan['status'] == 'BOUND_ACCEPTED_STRICT_OBJECT_SAME_OBJECT_OFFICIAL_ONLY_PENDING_ACTIVATION' and
         plan['module'] == MODULE and plan['module_count'] == 1 and plan['endpoint_count'] == 2 and
         plan['endpoints'] == ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"] and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 40 and plan['target_closure'] == 41 and
         plan['protected_paths'] == PROTECTED_COUNT and plan['original_compile_protection_entries'] == 124 and
         plan['restored_paths'] == 142 and
         plan['hosted_target_compile_limit'] == plan['planned_new_target_compiles'] == 0 and
         plan['planned_same_object_kernel_replays'] == plan['planned_fresh_imported_axiom_audits'] == 1 and
         plan['official_timeout_per_step'] == 60 and plan['address_space_limit_bytes'] == 8589934592 and
         plan['lean_threads'] == 1 and plan['stack_kib'] == 262144 and plan['warning_as_error'] is True and
         plan['target_source_modified_for_audit'] is False and plan['actual_compile_acceptance_pending'] is False and
         plan['source_sha256'] == '4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00' and plan['source_bytes'] == 7569 and
         plan['object_sha256'] == '07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26' and plan['object_bytes'] == 132912 and
         plan['old_import_compiles'] == plan['old_proof_replays'] == 0,
         'One saved object, zero target compilations, one kernel replay and one fresh two-endpoint audit')
    original_binding = bind_original_compile(package, plan, evidence)
    workspace, parent_inventory, provenance = context(package, plan, evidence)
    need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists(),
         'Fresh hosted restoration; the closed original execution is never reopened')
    need(shutil.disk_usage(ROOT.parent).free >= 8 * 1024**3, 'Eight GiB reserved for exact restoration')
    ROOT.mkdir()
    STATE.mkdir(parents=True)
    dump(STATE / 'started.json', {
        'status': 'SAME_OBJECT_OFFICIAL_ONLY_RUNNING', 'hosted_plan_sha256': PLAN_SHA,
        'official_tuple': provenance['official_tuple'], 'original_compile_tuple': plan['original_compile_tuple'],
        'compile_helper_invocations': 0, 'official_helper_invocations': 0,
        'old_import_compiles': 0, 'old_proof_replays': 0})
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    state['phase'] = 'EXACT_SAVED_OBJECT_AND_PRIOR_INPUT_RESTORATION'
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, dict(os.environ))
    restored = load_json(STATE / 'restored_inputs.json')
    requirements = load_json(package / 'official_restoration_requirements.json', plan['requirements_sha256'])
    need(restored['status'] == 'EXACT_ORIGINAL_COMPILED_OBJECT_AND_PRIOR_PATHS_RESTORED' and
         restored['requirements_sha256'] == plan['requirements_sha256'] and
         restored['source_object_import_pairs'] == 40 and restored['original_protected_paths'] == 123 and
         restored['actual_compile_protected_paths'] == 124 and
         restored['compiled_target_restored_without_recompile'] is True and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         len(requirements['destinations']) == requirements['required_paths'] == 142 and
         restored['restored_files'] == {row['path']: row['sha256'] for row in requirements['destinations']},
         'All current restoration paths are exact saved bytes with no target compilation')
    materialization = load_json(package / 'original_stage_materialization.json',
                                plan['original_stage_materialization_sha256'])
    need(materialization['original_tuple'] == plan['original_compile_tuple'] and
         materialization['source_custody_commit'] == plan['original_custody_commit'] and
         materialization['stage'] == str(STAGING / GROUP / 'attempt_0001') and
         len(materialization['files']) == 6 and materialization['new_compiler_calls'] == 0,
         'Exactly the six saved original stage files; no stage reconstruction')
    for row in materialization['files']:
        source, destination = Path(row['source']), Path(row['destination'])
        need(source.is_relative_to(D / 'saved_compile_stage') and
             destination.parent == STAGING / GROUP / 'attempt_0001' and
             source.name == destination.name, 'Exact old stage destination and saved-byte source')
        copy_exact(source, destination, row['sha256'], row['bytes'])
    dump(STATE / 'stage_materialization.json', {
        'status': 'EXACT_ORIGINAL_STAGE_BYTES_MATERIALIZED_WITHOUT_EXECUTION',
        'original_compile_tuple': plan['original_compile_tuple'], 'files': materialization['files'],
        'compiler_calls': 0, 'checker_calls': 0, 'original_intake_calls': 0})
    inputs = load_json(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    old = old_snapshot(inputs)
    inventory = load_json(D / 'harness/import_inventory.json', plan['inventory_sha256'])
    closure = installed_closure(inventory, TARGET, old)
    checked(TARGET, plan['source_sha256'], plan['source_bytes'])
    checked(TARGET.with_suffix('.olean'), plan['object_sha256'], plan['object_bytes'])
    report = load_json(OLDSTATE / 'compiled_only_report.json', plan['compiled_report_sha256'])
    closure[MODULE] = {'source': plan['source_sha256'], 'object': plan['object_sha256']}
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         report['complete_closure'] == closure and len(closure) == 41 and
         report['source_commit'] == plan['original_compile_tuple']['source_commit'] and
         report['run_id'] == plan['original_compile_tuple']['run_id'] and report['run_attempt'] == 1 and
         report['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         report['object_sha256'] == plan['object_sha256'] and report['object_bytes'] == plan['object_bytes'] and
         report['official_replays'] == report['fresh_imported_axiom_audits'] == 0 and
         report['full_kernel_acceptance'] is False,
         'The accepted saved compiler tuple and complete 41-module closure remain unchanged')
    checked(package / 'official/run_same_object.py', plan['official_wrapper_sha256'])
    checked(package / 'official/replay_owned_module.py', plan['official_helper_sha256'])
    need(not (OD / 'official_gate').exists(), 'No prior new official attempt or hidden prepared result')
    state['phase'] = 'SAME_OBJECT_KERNEL_AND_FRESH_IMPORTED_AXIOM_AUDIT'
    state['official_helper_invocations'] = 1
    command = [sys.executable, '-B', '-E', str(package / 'official/run_same_object.py'),
               '--package', str(package), '--compile-report-sha256', plan['compiled_report_sha256']]
    child(command, STATE / 'official_wrapper.log', 180, sanitized_environment())
    official = load_json(STATE / 'official_report.json')
    need(official['status'] == 'PASS_ACTUAL_SAME_OBJECT_OFFICIAL_ONLY_REVIEW_PENDING' and
         official['module'] == MODULE and official['source_sha256'] == plan['source_sha256'] and
         official['source_bytes'] == plan['source_bytes'] and
         official['object_sha256'] == plan['object_sha256'] and official['object_bytes'] == plan['object_bytes'] and
         official['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         official['compile_report_sha256'] == plan['compiled_report_sha256'] and
         official['original_compile_tuple'] == plan['original_compile_tuple'] and
         official['official_tuple'] == provenance['official_tuple'] and
         official['source_commit'] == provenance['official_tuple']['source_commit'] and
         official['run_id'] == provenance['official_tuple']['run_id'] and
         official['job_id'] == provenance['official_tuple']['job_id'] and official['run_attempt'] == 1 and
         official['new_target_compilations'] == 0 and official['historical_target_compilations'] == 1 and
         official['official_replays'] == official['fresh_imported_axiom_audits'] == 1 and
         official['fresh_endpoint_audits'] == 2 and official['endpoints'] == plan['endpoints'] and
         official['complete_closure'] == closure and
         official['protected_inputs_unchanged'] is True and
         official['protected_before'] == official['protected_after'] and
         len(official['protected_before']) == plan['prospective_official_protection_entries'] == 158 and
         official['source_recompile'] is False and
         official['accepted_import_compiles'] == official['accepted_import_replays'] == 0 and
         official['independent_actual_acceptance_pending'] is True and official['root_full_acceptance'] is False,
         'Only the new official stages completed; independent actual acceptance remains required')
    need(set(official['separate_stage_receipts']) == {'official_kernel_replay', 'imported_axiom_audit'},
         'Separate kernel and imported-axiom receipts are mandatory')
    for row in official['separate_stage_receipts'].values():
        checked(Path(row['path']), row['sha256'], row['bytes'])
    need(old_snapshot(inputs) == old and digest(OLDSTATE / 'compiled_only_report.json') == plan['compiled_report_sha256'],
         'Every original input and original compile report remains exact')
    dump(evidence / 'completion.json', {
        'status': 'ACTUAL_SAME_OBJECT_OFFICIAL_ONLY_COMPLETE_REVIEW_PENDING',
        'module': MODULE, 'official_tuple': provenance['official_tuple'],
        'original_compile_tuple': plan['original_compile_tuple'],
        'source_sha256': plan['source_sha256'], 'object_sha256': plan['object_sha256'],
        'compile_receipt_sha256': plan['compile_receipt_sha256'],
        'official_report_sha256': digest(STATE / 'official_report.json'),
        'compile_helper_invocations': 0, 'new_target_compilations': 0,
        'historical_target_compilations': 1, 'official_helper_invocations': 1,
        'official_replays': 1, 'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 2,
        'old_import_compiles': 0, 'old_proof_replays': 0, 'root_full_acceptance': False})
    state['phase'] = 'COMPLETE_PENDING_INDEPENDENT_ORIGINAL_ACCEPTANCE'

def bounded_failure_locations(error, package):
    allowed = {str((package / name).resolve()): name for name in
               ('run_first_official.py', 'restore_inputs.py',
                'official/run_same_object.py', 'official/replay_owned_module.py')}
    records = []
    trace = error.__traceback__
    walked = 0
    while trace is not None and walked < 64 and len(records) < 8:
        code = trace.tb_frame.f_code
        filename = str(Path(code.co_filename).resolve())
        if filename in allowed:
            records.append({'source': allowed[filename], 'line': trace.tb_lineno,
                            'function': code.co_name[:128]})
        trace = trace.tb_next
        walked += 1
    return {'locations': records, 'walked_frames': walked,
            'maximum_walked_frames': 64, 'maximum_records': 8,
            'locals_captured': False, 'exception_message_captured': False}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'Never repeat the original hosted execution')
    evidence.mkdir()
    state = {'phase': 'SOURCE_AND_DISPATCH_PREFLIGHT',
             'compile_helper_invocations': 0, 'official_helper_invocations': 0}
    try:
        execute(package, evidence, state)
    except BaseException as error:
        dump(evidence / 'failure.json', {
            'status': 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW', **state,
            'error_class': type(error).__name__,
            'source_locations': bounded_failure_locations(error, package),
            'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,
            'provider_http_failure': getattr(error, 'p196_http_metadata', None),
            'old_import_compiles': 0, 'old_proof_replays': 0,
            'no_automatic_retry': True,
            'actual_stage_counts_must_be_read_from_original_receipts': True,
            'actual_compile_status_must_be_read_from_retained_original_stage': True})
        raise RuntimeError('Hosted same-object official-only verification incomplete; original stages are retained without retry') from None

if __name__ == '__main__':
    main()
