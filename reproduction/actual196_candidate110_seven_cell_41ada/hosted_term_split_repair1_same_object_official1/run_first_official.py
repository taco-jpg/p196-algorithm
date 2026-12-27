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
D = ROOT / 'candidate110_seven_cell/term_split_repair1_compile'
OLDSTATE = D / 'hosted_first_compile'
OD = ROOT / 'candidate110_seven_cell/term_split_repair1_same_object_official1'
STATE = OD / 'hosted_official'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
STAGING = Path('/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging')
PLAN_SHA = '00baf9416bf22161091f775aabd42a9128d6344833ca2e14a4ebd74a7634d2fa'
PROTECTED_COUNT = int('44')
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Candidate110SevenCellObstruction'
GROUP = 'Candidate110SevenCellObstruction'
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
    need(len(rows) == len(by_name) == inventory['accepted_dependency_modules'] == 13 and
         inventory['source_path_aliases'] == [] and
         inventory['prospective_total_module_closure'] == 14 and inventory['module'] == MODULE,
         'Actual 13-pair inventory accepted by the genuine recovered strict review')
    direct = imported(source.read_text())
    need(direct == inventory['direct_p196_imports'] ==
         ["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"], 'Exact new direct imports')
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
         type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 13 and
         type(review['protected_paths']) is int and review['protected_paths'] == PROTECTED_COUNT and
         type(review['module_count']) is int and review['module_count'] == 1 and
         type(review['endpoint_count']) is int and review['endpoint_count'] == 3 and review['endpoints'] == plan['endpoints'] and
         review['target_closure'] == 14 and review['required_dependencies'] == 13 and review['source_sha256'] == plan['source_sha256'] and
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
        'original_custody_manifest_sha256': plan['original_custody_manifest_sha256'],
        'original_decoder_invocation_sha256': plan['original_decoder_invocation_sha256'],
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
    need(manifest['schema'] == 'p196-hosted-candidate110-seven-cell-term-split-repair1-same-object-official-only-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    parent_inventory = load_json(package / 'history/parent_source_inventory.json',
                                 plan['parent_source_inventory_sha256'])
    need(parent_inventory['commit'] == plan['compile_preparation_commit'] and
         parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 5,
         'All five exact accepted term-split repair source and reference paths')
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
    expected_root = {"schema": "p196.root.seven_cell.repair1.strict_compile_acceptance.v1", "status": "COMPILED_ONLY_OFFICIAL_PENDING", "module": "P196.FoldedDFAMonitor.NativeRefinements.Candidate110SevenCellObstruction", "actual": {"source_commit": "1b7860d9cb8d51e401aa6a62383a4a9bc28c5718", "source_tree": "e4eddf78426686f7ac733600c397353b7d798659", "operations_parent": "f7e3bbacca0b758b8a70f76acc3e8b87d81dc9ee", "run_id": 52087045341, "job_id": 161056794512, "attempt": 1, "event": "push", "branch": "research/41ada-candidate110-seven-cell-term-split-repair1-compile", "workflow_path": ".github/workflows/research-41ada-candidate110-seven-cell-term-split-repair1-compile.yml", "provider_conclusion": "success"}, "source": {"role": "compiler_stage_source_snapshot", "original_path": "/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging/Candidate110SevenCellObstruction/attempt_0001/source.lean.snapshot", "path": "raw_exports/compiler_stage_source_snapshot.raw", "bytes": 4184, "sha256": "db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455", "git_blob": "c77c0fef23358f6de2da52652c42a6b2d054756b", "encoding": "utf-8"}, "object": {"role": "compiler_stage_object", "original_path": "/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging/Candidate110SevenCellObstruction/attempt_0001/module.olean", "path": "raw_exports/compiler_stage_object.raw", "bytes": 93040, "sha256": "a6f1ca255af020b34bc98add5a35c0c5f27b923af45e3fda7802be35bbd66527", "git_blob": "8a4d9b42f8607e3806d6579ba14599690260e116", "encoding": "base64"}, "compile_receipt": {"role": "compiler_stage_receipt", "original_path": "/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging/Candidate110SevenCellObstruction/attempt_0001/receipt.json", "path": "raw_exports/compiler_stage_receipt.raw", "bytes": 20301, "sha256": "59ec3f23899df28ab4534fd2f8019cbffc0ed428ef8738d14479fd60dbdac0d7", "git_blob": "d065282c3085557b171b5509315100757550f3b5", "encoding": "utf-8"}, "compiler_log": {"role": "compiler_stage_log", "original_path": "/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging/Candidate110SevenCellObstruction/attempt_0001/compiler.log", "path": "raw_exports/compiler_stage_log.raw", "bytes": 377, "sha256": "e39c5edcb0935c30214744f80c9c58ffed84c8ae8f0f3361e240d515eb7a5d45", "git_blob": "b068f3bb188e6284770f20ec4cd7fdcf90d47bee", "encoding": "utf-8"}, "compiled_only_report": {"role": "compiled_only_report", "original_path": "/workspace/scratch/41adaf5a294f/candidate110_seven_cell/term_split_repair1_compile/hosted_first_compile/compiled_only_report.json", "path": "raw_exports/compiled_only_report.raw", "bytes": 5369, "sha256": "c79ec5fc60de1f666f954cab89cef5b64bad7c58d80b9d59e27e8afff892daf4", "git_blob": "51d0f363cecbc827ff2a85d21d8a248a460261e1", "encoding": "utf-8"}, "source_ops": "f7e3bbacca0b758b8a70f76acc3e8b87d81dc9ee", "independent": {"commit": "b3a60c82b9cf1ba095635f4da810bb72889733ae", "record": {"bytes": 9825, "sha256": "4a315fd381886fce1f95c5b17e089e599ae11707966d859f41b1234adb53123e", "git_blob": "35d337d32875f5c2db4500ece99cf3672447901a"}, "checks": 418, "exact_paths": 45}, "accepted_dependencies": 13, "complete_closure": 14, "protected_inputs": 45, "compiler_status": "COMPILER_SUCCESS", "compiler_returncode": 0, "compile_axioms": [[], ["propext"], ["propext"]], "endpoints": ["Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.word_checks", "Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.no_invariant_preserving_seven_cells", "Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.seven_cell_repair_clause"], "source_recompile_permitted": False, "accepted_import_recompile_permitted": False, "official_kernel_calls": 0, "fresh_axiom_audit_calls": 0, "full_kernel_acceptance": False, "original_requests": 1, "decoder_invocations": 1, "original_and_decoder_closed": True, "P196": "UNRESOLVED"}
    expected_peer = {"status": "PASS_SEVEN_CELL_TERM_SPLIT_REPAIR1_ACTUAL_STRICT_COMPILE", "module": "P196.FoldedDFAMonitor.NativeRefinements.Candidate110SevenCellObstruction", "actual_source_commit": "1b7860d9cb8d51e401aa6a62383a4a9bc28c5718", "actual_run_id": 52087045341, "actual_job_id": 161056794512, "actual_attempt": 1, "source_sha256": "db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455", "source_bytes": 4184, "object_sha256": "a6f1ca255af020b34bc98add5a35c0c5f27b923af45e3fda7802be35bbd66527", "object_bytes": 93040, "object_git_blob": "8a4d9b42f8607e3806d6579ba14599690260e116", "compiler_status": "COMPILER_SUCCESS", "compiler_returncode": 0, "accepted_dependencies": 13, "complete_closure": 14, "protected_inputs": 45, "old_import_compiles": 0, "new_target_compilations": 1, "official_kernel_calls": 0, "fresh_imported_axiom_audits": 0, "compile_axioms": [[], ["propext"], ["propext"]], "full_kernel_acceptance": False, "original_and_decoder_closed": True, "strict_compile_accepted": True, "actual_source_tree": "e4eddf78426686f7ac733600c397353b7d798659", "actual_operations_parent": "f7e3bbacca0b758b8a70f76acc3e8b87d81dc9ee", "actual_branch": "research/41ada-candidate110-seven-cell-term-split-repair1-compile", "actual_workflow_path": ".github/workflows/research-41ada-candidate110-seven-cell-term-split-repair1-compile.yml", "actual_event": "push", "actual_source": {"bytes": 4184, "sha256": "db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455", "git_blob": "c77c0fef23358f6de2da52652c42a6b2d054756b"}, "actual_object": {"bytes": 93040, "sha256": "a6f1ca255af020b34bc98add5a35c0c5f27b923af45e3fda7802be35bbd66527", "git_blob": "8a4d9b42f8607e3806d6579ba14599690260e116"}, "actual_compile_receipt": {"bytes": 20301, "sha256": "59ec3f23899df28ab4534fd2f8019cbffc0ed428ef8738d14479fd60dbdac0d7", "git_blob": "d065282c3085557b171b5509315100757550f3b5"}, "actual_compiled_only_report": {"bytes": 5369, "sha256": "c79ec5fc60de1f666f954cab89cef5b64bad7c58d80b9d59e27e8afff892daf4", "git_blob": "51d0f363cecbc827ff2a85d21d8a248a460261e1"}, "ordered_endpoints": ["Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.word_checks", "Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.no_invariant_preserving_seven_cells", "Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.seven_cell_repair_clause"], "ordered_axioms": [[], ["propext"], ["propext"]], "only_allowed_axioms": True, "original_protected_paths": 44, "protected_inputs_unchanged": True, "timeout_seconds": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warnings_fatal": True, "prior_failed_source_and_closed_original_preserved": True, "runtime_catalogue_failure_preserved": True, "P196": "UNRESOLVED"}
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
         root['independent']['record']['sha256'] == plan['original_compile_peer_sha256'] and
         root['compile_receipt']['sha256'] == peer['actual_compile_receipt']['sha256'] == plan['compile_receipt_sha256'] and
         binding['compiled_only_report']['sha256'] == peer['actual_compiled_only_report']['sha256'] == plan['compiled_report_sha256'],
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
            plan['compiled_report_sha256'], peer['actual_compiled_only_report']['bytes'])
    observed = {
        'status': 'PASS_BOUND_ACCEPTED_ORIGINAL_COMPILE_FOR_OFFICIAL_ONLY',
        'module': MODULE, 'original_compile_tuple': binding['original_compile_tuple'],
        'source': root['source'], 'object': root['object'],
        'Root_strict_acceptance_sha256': plan['original_compile_Root_acceptance_sha256'],
        'independent_strict_acceptance_sha256': plan['original_compile_peer_sha256'],
        'compile_receipt_sha256': plan['compile_receipt_sha256'],
        'compile_report_sha256': plan['compiled_report_sha256'],
        'original_protected_paths': 44, 'actual_compile_protections': 45,
        'accepted_dependencies': 13, 'complete_target_closure': 14,
        'original_compiler_invocations': 1, 'original_wrapper_invocations': 0,
        'original_kernel_replays': 0, 'original_imported_axiom_audits': 0,
        'compiler_calls': 0, 'checker_calls': 0, 'old_validators_replayed': 0,
        'full_kernel_acceptance': False}
    dump(evidence / 'actual_compile_acceptance.json', observed)
    return binding

def execute(package, evidence, state):
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(plan['status'] == 'BOUND_ACCEPTED_STRICT_OBJECT_SAME_OBJECT_OFFICIAL_ONLY_PENDING_ACTIVATION' and
         plan['module'] == MODULE and plan['module_count'] == 1 and plan['endpoint_count'] == 3 and
         plan['endpoints'] == ["Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.word_checks","Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.no_invariant_preserving_seven_cells","Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction.seven_cell_repair_clause"] and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 13 and plan['target_closure'] == 14 and
         plan['protected_paths'] == PROTECTED_COUNT and plan['original_compile_protection_entries'] == 45 and
         plan['restored_paths'] == 63 and
         plan['hosted_target_compile_limit'] == plan['planned_new_target_compiles'] == 0 and
         plan['planned_same_object_kernel_replays'] == plan['planned_fresh_imported_axiom_audits'] == 1 and
         plan['official_timeout_per_step'] == 60 and plan['address_space_limit_bytes'] == 8589934592 and
         plan['lean_threads'] == 1 and plan['stack_kib'] == 262144 and plan['warning_as_error'] is True and
         plan['target_source_modified_for_audit'] is False and plan['actual_compile_acceptance_pending'] is False and
         plan['source_sha256'] == 'db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455' and plan['source_bytes'] == 4184 and
         plan['object_sha256'] == 'a6f1ca255af020b34bc98add5a35c0c5f27b923af45e3fda7802be35bbd66527' and plan['object_bytes'] == 93040 and
         plan['old_import_compiles'] == plan['old_proof_replays'] == 0,
         'One saved object, zero target compilations, one kernel replay and one fresh three-endpoint audit')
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
         restored['source_object_import_pairs'] == 13 and restored['original_protected_paths'] == 44 and
         restored['actual_compile_protected_paths'] == 45 and
         restored['compiled_target_restored_without_recompile'] is True and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         len(requirements['destinations']) == requirements['required_paths'] == 63 and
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
         report['complete_closure'] == closure and len(closure) == 14 and
         report['source_commit'] == plan['original_compile_tuple']['source_commit'] and
         report['run_id'] == plan['original_compile_tuple']['run_id'] and report['run_attempt'] == 1 and
         report['compile_receipt_sha256'] == plan['compile_receipt_sha256'] and
         report['object_sha256'] == plan['object_sha256'] and report['object_bytes'] == plan['object_bytes'] and
         report['official_replays'] == report['fresh_imported_axiom_audits'] == 0 and
         report['full_kernel_acceptance'] is False,
         'The accepted saved compiler tuple and complete 14-module closure remain unchanged')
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
         official['fresh_endpoint_audits'] == 3 and official['endpoints'] == plan['endpoints'] and
         official['complete_closure'] == closure and
         official['protected_inputs_unchanged'] is True and
         official['protected_before'] == official['protected_after'] and
         len(official['protected_before']) == plan['prospective_official_protection_entries'] == 79 and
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
        'official_replays': 1, 'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 3,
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
