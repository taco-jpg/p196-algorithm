#!/usr/bin/env python3
"""Exactly two new original numeric-certificate stages, with strict verification between stages."""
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
D = ROOT / 'profile_numeric_certificate_chain/linter_repair_0001'
STATE = D / 'hosted_fixed_batch'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
LEAN = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = 'f044a3be923270436a70eed346f6e321ab4765cf68d6604314cfb28a12892be3'
REPOSITORY = 'taco-jpg/p196-algorithm'
NAMES = ('ProfileCompactCertificateCompleteness', 'ProfileCheckedNumericCharacterization')
COUNTS = (3, 1)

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
         'Only the first original hosted push attempt')
    need(env.get('GITHUB_REF') == 'refs/heads/' + plan['branch'], 'Owned temporary branch')
    need(env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +
         '@refs/heads/' + plan['branch'], 'Exact fixed-batch workflow')
    need(plan['schema'] == 'p196-fixed-numeric-certificate-chain-linter-repair1-plan-v1' and
         plan['status'] == 'BOUND_NUMERIC_BASE_CHANGED_SOURCE_PENDING_ROOT_ACTIVATION',
         'Actual NumericClause acceptance must be bound before execution')
    need(plan['module_count'] == 2 and plan['endpoint_count'] == 4 and
         [s['name'] for s in plan['stages']] == list(NAMES) and
         [s['endpoint_count'] for s in plan['stages']] == list(COUNTS),
         'Only the reviewed two-module four-endpoint chain')
    head = env.get('GITHUB_SHA', '')
    run_text = env.get('GITHUB_RUN_ID', '')
    need(re.fullmatch('[0-9a-f]{40}', head) is not None and run_text.isdigit(), 'Actual source and run identifiers')
    token = env.get('GH_TOKEN', '')
    need(token, 'Read-only owning repository token')
    workspace = Path(env['GITHUB_WORKSPACE']).resolve()
    need(package == workspace / plan['package'] and not package.is_relative_to(ROOT),
         'Separate immutable checkout and restoration roots')
    dispatch = load_json(package / 'dispatch.json')
    review_path = package / 'execution_review.json'
    checked(review_path, dispatch['independent_review_sha256'])
    review = load_json(review_path)
    need(dispatch['schema'] == 'p196-fixed-numeric-certificate-chain-linter-repair1-dispatch-v1' and
         dispatch['mode'] == 'CHANGED_SOURCE_FIXED_TWO_STAGE_STRICT_BATCH' and
         dispatch['expected_parent'] == review['reviewed_commit'] and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None,
         'Exact reviewed single-parent dispatch')
    need(review['status'] == 'PASS_FIXED_NUMERIC_CERTIFICATE_CHAIN_LINTER_REPAIR_SOURCE_AND_EXECUTION_BOUNDARY' and
         review['runtime_actual_binding_authorized'] is True and
         review['fixed_modules'] == list(NAMES) and review['endpoint_counts'] == list(COUNTS) and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Independent execution review explicitly authorizes actual runtime receipt binding')
    bindings = {
        'plan_sha256': PLAN_SHA, 'coordinator_sha256': digest(Path(__file__)),
        'source_manifest_sha256': digest(package / 'source_manifest.json'),
        'requirements_sha256': plan['requirements_sha256'],
        'restorer_sha256': plan['restorer_sha256'],
        'binding_guard_sha256': plan['binding_guard_sha256'],
        'base_binding_sha256': plan['actual_numeric_acceptance']['binding_sha256'],
        'base_execution_inputs_sha256': plan['base_execution_inputs_sha256'],
        'base_inventory_sha256': plan['base_inventory_sha256'],
        'workflow_sha256': plan['workflow_sha256'],
        'helper_sha256': plan['helper_sha256'],
        'prior_failure_contract_sha256': plan['prior_failure_contract_sha256'],
        'diagnostic_contract_sha256': plan['diagnostic_contract_sha256'],
        'source_repair_review_sha256': plan['stages'][0]['source_review']['sha256']}
    for key, value in bindings.items():
        need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)
    manifest = load_json(package / 'source_manifest.json')
    need(manifest['schema'] == 'p196-fixed-numeric-certificate-chain-source-manifest-v1' and
         len(manifest['files']) == len({row['path'] for row in manifest['files']}), 'Exact source manifest')
    for row in manifest['files']:
        checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    commit = api('git/commits/' + head, token)
    need(commit['sha'] == head and [row['sha'] for row in commit['parents']] == [dispatch['expected_parent']],
         'Actual source has exactly the reviewed parent')
    run = api('actions/runs/' + run_text, token)
    need(run['id'] == int(run_text) and run['run_attempt'] == 1 and run['head_sha'] == head and
         run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path'] and
         run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY,
         'Actual original batch run identity')
    listing = api('actions/runs?head_sha=' + head + '&per_page=100', token)
    need(listing['total_count'] < 100, 'Complete bounded source-run listing')
    matching = [row for row in listing['workflow_runs'] if row['head_sha'] == head and row['path'] == plan['workflow_path']]
    need(len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching),
         'No other original run for this source and workflow')
    observed = {
        'status': 'EXACT_REVIEWED_FIXED_BATCH_CONTEXT', 'source_commit': head,
        'original_commit': commit, 'original_run': run, 'source_run_listing': listing,
        'dispatch': dispatch, 'execution_review_sha256': digest(review_path),
        'source_manifest_sha256': digest(package / 'source_manifest.json'), 'plan_sha256': PLAN_SHA,
        'bindings': bindings, 'compile_helper_invocations': 0, 'official_helper_invocations': 0}
    dump(evidence / 'context.json', observed)
    return manifest, observed

def load_guard(package, plan):
    path = checked(package / 'batch_binding.py', plan['binding_guard_sha256'])
    spec = importlib.util.spec_from_file_location('p196_fixed_numeric_certificate_chain_binding', path)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    return guard

def materialize_source(package, plan, manifest, observed):
    need(not D.exists(), 'Entire fixed batch directory must be fresh')
    for stage in plan['stages']:
        target = BASE.joinpath(*stage['module'].split('.')).with_suffix('.lean')
        need(not target.exists() and not target.with_suffix('.olean').exists() and
             not Path(stage['staging_directory']).exists(), 'No existing stage source, object, or history')
    D.mkdir(parents=True)
    STATE.mkdir()
    for row in manifest['files']:
        copy_exact(package / safe_relative(row['path']), D / 'prepared_source' / row['path'],
                   row['sha256'], row['bytes'])
    for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json'):
        p = package / name
        copy_exact(p, D / 'prepared_source' / name, digest(p), p.stat().st_size)
    dump(D / 'execution_context.json', observed)

def immutable_row(path):
    need(path.is_file() and not path.is_symlink(), 'Regular immutable stage input')
    return {'path': str(path), 'sha256': digest(path), 'bytes': path.stat().st_size}

def add_rows(rows, additional):
    result = {r['path']: dict(r) for r in rows}
    need(len(result) == len(rows), 'Unique original protected paths')
    for row in additional:
        old = result.get(row['path'])
        need(old is None or (old['sha256'] == row['sha256'] and old['bytes'] == row['bytes']),
             'No protection value may be reassigned')
        result[row['path']] = dict(row)
    return [result[p] for p in sorted(result)]

def existing_source_closure(inventory, module, source_path):
    by_name = {r['module']: r for r in inventory['modules']}
    observed = {}
    todo = [module]
    while todo:
        name = todo.pop()
        if name in observed:
            continue
        if name == module:
            source = source_path
        else:
            need(name in by_name, 'No new or unverified transitive P196 import')
            row = by_name[name]
            source = checked(ROOT / safe_relative(row['source']), row['source_sha256'], row['source_bytes'])
            obj = checked(ROOT / safe_relative(row['object']), row['object_sha256'], row['object_bytes'])
            with obj.open('rb') as stream:
                need(stream.read(5) == b'olean', 'Existing accepted object header')
        observed[name] = True
        for line in source.read_text().splitlines():
            if line.startswith('import '):
                todo.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    need(set(observed) == {module, *by_name}, 'Exact complete imported module set')

def prepare_stage(index, package, plan, guard, base_inventory, base_inputs, previous):
    stage = plan['stages'][index]
    sd = guard.stage_dir(index)
    need(not sd.exists(), 'No prior current-stage directory; never resume or repeat a successful stage')
    verified, _, _, _ = guard.base_dependencies()
    verified = guard.verified_predecessors(index, verified)
    rows = [dict(row) for row in base_inventory['modules']]
    for old_index in range(index):
        old = plan['stages'][old_index]
        source = guard.module_path(old['module'], '.lean')
        obj = source.with_suffix('.olean')
        rows.append({'module': old['module'], 'source': str(source.relative_to(ROOT)),
                     'source_sha256': old['source_sha256'], 'source_bytes': source.stat().st_size,
                     'object': str(obj.relative_to(ROOT)), 'object_sha256': digest(obj),
                     'object_bytes': obj.stat().st_size, 'direct_p196_imports': old['direct_p196_imports']})
    need(len(rows) == len({r['module'] for r in rows}) == stage['accepted_dependency_count'],
         'Only the accepted base and earlier completed stages')
    guard.exact({r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in rows},
                verified, 'Current inventory equals actual verified dependencies')
    inventory = {
        'schema': 'p196-fixed-numeric-certificate-chain-stage-import-inventory-v1',
        'status': 'ORIGINAL_ACCEPTED_BASE_AND_COMPLETED_SAME_BATCH_PREDECESSORS',
        'module': stage['module'], 'source_sha256': stage['source_sha256'], 'source_bytes': stage['source_bytes'],
        'direct_p196_imports': stage['direct_p196_imports'],
        'accepted_dependency_modules': stage['accepted_dependency_count'],
        'prospective_total_module_closure': stage['closure_count'],
        'modules': sorted(rows, key=lambda x: x['module']), 'old_import_compiles': 0, 'old_import_replays': 0}
    source = package / 'sources' / (stage['name'] + '.lean.txt')
    existing_source_closure(inventory, stage['module'], source)
    sd.mkdir(parents=True)
    (sd / 'harness').mkdir()
    dump(sd / 'started.json', {
        'status': 'CURRENT_STAGE_SOURCE_PREPARATION_ONLY', 'stage_index': index,
        'module': stage['module'], 'previous_completed_stages': index,
        'new_source_compile_attempt': 1, 'global_compile_ordinal': stage['global_compile_ordinal'],
        'actual_compile_receipt': None, 'actual_object': None, 'actual_official_receipt': None})
    endpoint = {
        'schema': 'p196-fixed-numeric-certificate-chain-stage-endpoint-plan-v1', 'status': 'UNCOMPILED_CURRENT_NEW_STAGE',
        'module': stage['module'], 'namespace': stage['namespace'], 'module_count': 1,
        'endpoint_count': stage['endpoint_count'], 'endpoints': stage['endpoints'],
        'source_sha256': stage['source_sha256'], 'source_bytes': stage['source_bytes'],
        'source_api_review_sha256': stage['source_review']['sha256'],
        'direct_p196_imports': stage['direct_p196_imports']}
    dump(sd / 'harness/endpoint_plan.json', endpoint)
    dump(sd / 'harness/import_inventory.json', inventory)
    target = guard.module_path(stage['module'], '.lean')
    need(not target.exists() and not target.with_suffix('.olean').exists(), 'Only an absent new target may be installed')
    before = guard.frozen_snapshot(base_inputs['protected_files'])
    copy_exact(source, target, stage['source_sha256'], stage['source_bytes'])
    protected_rows = list(base_inputs['protected_files'])
    manifest = load_json(package / 'source_manifest.json')
    extras = [immutable_row(package / r['path']) for r in manifest['files']]
    extras += [immutable_row(package / name) for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json')]
    extras += [immutable_row(D / 'execution_context.json'), immutable_row(target),
               immutable_row(sd / 'harness/endpoint_plan.json'), immutable_row(sd / 'harness/import_inventory.json')]
    for certificate in previous:
        extras += certificate['original_files']
        extras += [immutable_row(guard.stage_dir(certificate['index']) / 'stage_verified.json')]
    protected_rows = add_rows(protected_rows, extras)
    inputs = {
        'schema': 'p196-fixed-numeric-certificate-chain-stage-execution-inputs-v1', 'status': 'FROZEN_ACCEPTED_IMPORTS_ONLY',
        'module': stage['module'], 'source_sha256': stage['source_sha256'],
        'dependency_count': stage['accepted_dependency_count'], 'complete_closure_count': stage['closure_count'],
        'import_inventory_sha256': digest(sd / 'harness/import_inventory.json'),
        'protected_files': protected_rows, 'original_independent_numeric_acceptance': plan['actual_numeric_acceptance'],
        'verification_basis': 'ROOT_ACCEPTED_BASE_PLUS_GENUINE_SAME_BATCH_KERNEL_AND_AUDITS',
        'new_predecessors_external_independent_acceptance': 'PENDING',
        'same_batch_predecessors': [{'index': c['index'], 'module': c['module'],
            'certificate_sha256': digest(guard.stage_dir(c['index']) / 'stage_verified.json')} for c in previous],
        'old_import_compiles': 0, 'old_import_replays': 0}
    dump(sd / 'harness/execution_inputs.json', inputs)
    template = (package / 'templates' / stage['name'] / 'compile_new_module.py.template').read_text()
    need(template.count('__STAGE_INPUTS_SHA256__') == 1, 'One strict-helper actual-input literal')
    raw = template.replace('__STAGE_INPUTS_SHA256__', digest(sd / 'harness/execution_inputs.json'))
    with (sd / 'harness/compile_new_module.py').open('x') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    guard.exact(guard.frozen_snapshot(base_inputs['protected_files']), before,
                'Installing current source leaves every old accepted input unchanged')
    return inventory, inputs, digest(sd / 'harness/compile_new_module.py')

def compile_protections(stage, inputs):
    source = BASE.joinpath(*stage['module'].split('.')).with_suffix('.lean')
    accepted_path = ROOT / 'anchored_successor_normalization/recovery/accepted_imports_restoration.json'
    checked(accepted_path, '7cc231ad930dc1c05d5894d1b68b442938e42f770282bbf374b3fa68a161686d')
    accepted = load_json(accepted_path)
    result = {}
    for row in accepted['protected_files']:
        checked(Path(row['path']), row['sha256'])
        result[row['path']] = row['sha256']
    for namespace in ('AnchoredSuccessorOrder', 'AnchoredReachableOrder'):
        for p in (BASE / 'P196/FoldedDFAMonitor' / namespace).glob('*'):
            if p.suffix in {'.lean', '.olean'} and p != source.with_suffix('.olean'):
                result[str(p)] = digest(p)
    for row in inputs['protected_files']:
        checked(Path(row['path']), row['sha256'], row['bytes'])
        result[row['path']] = row['sha256']
    return result

def compile_stage(index, package, plan, guard, inputs, harness_sha, state):
    stage = plan['stages'][index]
    sd = guard.stage_dir(index)
    need(not (sd / 'compile_history').exists() and not Path(stage['staging_directory']).exists(),
         'Exactly the first current-stage compile')
    checked(sd / 'harness/compile_new_module.py', harness_sha)
    before = compile_protections(stage, inputs)
    command = [sys.executable, '-B', '-E', str(sd / 'harness/compile_new_module.py'),
               stage['module'], '--group', stage['name'], '--seconds', '60', '--stack-kib', '262144']
    dump(sd / 'compile_invocation.json', {
        'status': 'FIRST_CURRENT_STAGE_COMPILE_STARTING', 'index': index, 'module': stage['module'],
        'command': command, 'compile_helper_invocations': 1, 'prior_verified_stages': index,
        'new_source_compile_attempt': 1, 'global_compile_ordinal': stage['global_compile_ordinal'],
        'source_sha256': stage['source_sha256'], 'harness_sha256': harness_sha,
        'protected_before': before, 'old_import_compiles': 0, 'old_import_replays': 0,
        'official_helper_invocations': 0})
    state['phase'] = 'CURRENT_STAGE_STRICT_COMPILE'
    state['compile_helper_invocations'] += 1
    child(command, sd / 'compile_helper.log', 180, sanitized_environment())
    original = Path(stage['staging_directory']) / stage['name'] / 'attempt_0001/receipt.json'
    checked(sd / 'harness/compile_new_module.py', harness_sha)
    cr = guard.check_compile(index, original, harness_sha, before)
    dump(sd / 'compiled_only_report.json', {
        'status': 'COMPILED_ONLY_OFFICIAL_PENDING', 'index': index, 'module': stage['module'],
        'source_sha256': stage['source_sha256'], 'object_sha256': cr['object_sha256'],
        'object_bytes': cr['object_bytes'], 'compile_receipt_sha256': digest(original),
        'compile_protected_inputs': before, 'strict_compiler_invocations': 1,
        'official_helper_invocations': 0, 'old_import_compiles': 0, 'old_import_replays': 0})
    return cr, before

def freeze_official(index, package, plan, guard, inventory, inputs, cr, before, harness_sha):
    stage = plan['stages'][index]
    sd = guard.stage_dir(index)
    gate = sd / 'official_gate'
    need(not gate.exists(), 'No old plan, official attempt, or invocation may be reused')
    gate.mkdir()
    known, _, _, _ = guard.base_dependencies()
    known = guard.verified_predecessors(index, known)
    closure = dict(known)
    closure[stage['module']] = {'source': stage['source_sha256'], 'object': cr['object_sha256']}
    need(len(closure) == stage['closure_count'], 'Exactly the current original same-object closure')
    compile_root = sd / 'compile_history' / stage['name'] / 'attempt_0001'
    target = guard.module_path(stage['module'], '.lean')
    paths = {str(Path(p).relative_to(ROOT)): immutable_row(Path(p)) for p in before}
    extra = [target, target.with_suffix('.olean'), compile_root / 'receipt.json',
             compile_root / 'compiler.log', compile_root / 'source.lean.snapshot',
             compile_root / 'module.olean', compile_root / 'mirrors.json',
             sd / 'harness/compile_new_module.py', sd / 'harness/execution_inputs.json',
             sd / 'harness/import_inventory.json', sd / 'harness/endpoint_plan.json',
             sd / 'compile_invocation.json', sd / 'compiled_only_report.json']
    for p in extra:
        paths[str(p.relative_to(ROOT))] = immutable_row(p)
    files = {path: {'sha256': row['sha256'], 'bytes': row['bytes']} for path, row in sorted(paths.items())}
    context = load_json(D / 'execution_context.json')
    row = {
        'name': stage['name'], 'module': stage['module'], 'namespace': stage['namespace'],
        'endpoints': stage['endpoints'], 'source': str(target.relative_to(ROOT)),
        'object': str(target.with_suffix('.olean').relative_to(ROOT)),
        'source_sha256': stage['source_sha256'], 'object_sha256': cr['object_sha256'],
        'object_bytes': cr['object_bytes'], 'compile_harness_sha256': harness_sha,
        'compile_receipt': str((compile_root / 'receipt.json').relative_to(ROOT)),
        'compile_receipt_sha256': digest(compile_root / 'receipt.json'),
        'compile_log': str((compile_root / 'compiler.log').relative_to(ROOT)),
        'compile_log_sha256': digest(compile_root / 'compiler.log'),
        'source_snapshot': str((compile_root / 'source.lean.snapshot').relative_to(ROOT))}
    official_plan = {
        'schema': 'p196-fixed-numeric-certificate-chain-current-stage-first-official-plan-v1',
        'status': 'ACTUAL_STRICT_COMPILE_BOUND_FIRST_OFFICIAL_PENDING',
        'stage_index': index, 'module_count': 1, 'endpoint_count': stage['endpoint_count'],
        'modules': [row], 'accepted_module_pins': known, 'closures': {stage['name']: closure},
        'compiler_sha256': guard.COMPILER_SHA, 'checker_sha256': guard.CHECKER_SHA,
        'source_packet_commit': context['source_commit'], 'source_packet_subdirectory': plan['package'],
        'source_endpoint_plan_sha256': digest(sd / 'harness/endpoint_plan.json'),
        'published_endpoint_plan_sha256': digest(sd / 'harness/endpoint_plan.json'),
        'batch_plan_sha256': context['plan_sha256'], 'batch_review_sha256': context['execution_review_sha256'],
        'binding_guard_sha256': plan['binding_guard_sha256'], 'files': files,
        'future_stage_object_pins': None, 'source_recompile': False, 'old_import_replays': 0}
    dump(gate / 'plan.json', official_plan)
    template = (package / 'templates' / stage['name'] / 'run_first_replay.py.template').read_text()
    values = {
        '__ACTUAL_PLAN_SHA__': digest(gate / 'plan.json'),
        '__STAGE_SOURCE_PLAN_SHA256__': digest(sd / 'harness/endpoint_plan.json'),
        '__STAGE_INVENTORY_SHA256__': digest(sd / 'harness/import_inventory.json'),
        '__STAGE_COMPILE_HARNESS_SHA256__': harness_sha,
        '__BATCH_BINDING_GUARD_SHA256__': plan['binding_guard_sha256']}
    for token, value in values.items():
        need(template.count(token) >= 1, 'Only exact reviewed wrapper token substitutions')
        template = template.replace(token, value)
    need('__STAGE_' not in template and '__ACTUAL_PLAN_SHA__' not in template and
         '__BATCH_BINDING_GUARD_SHA256__' not in template, 'No unresolved executable wrapper fields')
    with (gate / 'run_first_replay.py').open('x') as stream:
        stream.write(template); stream.flush(); os.fsync(stream.fileno())
    helper = package / 'replay_owned_module.py'
    copy_exact(helper, gate / 'replay_owned_module.py', guard.HELPER_SHA, helper.stat().st_size)
    dump(gate / 'batch_stage_authorization.json', {
        'schema': 'p196-fixed-numeric-certificate-chain-actual-stage-authorization-v1',
        'status': 'BOUND_TO_ORIGINAL_ROOT_REVIEWED_FIXED_BATCH', 'not_an_independent_review': True,
        'stage_index': index, 'batch_plan_sha256': context['plan_sha256'],
        'batch_review_sha256': context['execution_review_sha256'],
        'stage_plan_sha256': digest(gate / 'plan.json'),
        'wrapper_sha256': digest(gate / 'run_first_replay.py'),
        'compile_receipt_sha256': row['compile_receipt_sha256'], 'helper_sha256': guard.HELPER_SHA})
    guard.require_official_authorization(index, official_plan, gate / 'run_first_replay.py')
    return official_plan

def verify_stage(index, package, plan, guard, official_plan, cr, before, harness_sha, state):
    stage = plan['stages'][index]
    sd = guard.stage_dir(index)
    gate = sd / 'official_gate'
    need(not (gate / 'invocations').exists() and not (gate / 'transport_kernel_verification').exists(),
         'No prior official helper invocation')
    dump(sd / 'official_invocation_started.json', {
        'status': 'FIRST_CURRENT_STAGE_SAME_OBJECT_OFFICIAL_STARTING',
        'module': stage['module'], 'stage_plan_sha256': digest(gate / 'plan.json'),
        'wrapper_sha256': digest(gate / 'run_first_replay.py'), 'helper_sha256': guard.HELPER_SHA,
        'object_sha256': cr['object_sha256'], 'source_recompile': False,
        'official_helper_invocations': 1, 'old_import_replays': 0})
    state['phase'] = 'CURRENT_STAGE_SAME_OBJECT_OFFICIAL_REPLAY_AND_AUDITS'
    state['official_helper_invocations'] += 1
    child([sys.executable, '-B', '-E', str(gate / 'run_first_replay.py'), stage['name']],
          sd / 'official_wrapper.log', 2600, sanitized_environment())
    rp = gate / 'transport_kernel_verification' / stage['name'] / 'attempt_0001/receipt.json'
    ip = gate / 'invocations' / (stage['name'] + '.json')
    receipt, invocation = load_json(rp), load_json(ip)
    need(invocation['official_receipt_sha256'] == digest(rp) and
         invocation['plan_sha256'] == digest(gate / 'plan.json') and
         invocation['wrapper_sha256'] == digest(gate / 'run_first_replay.py'),
         'Original official result remains bound to the generated exact plan and wrapper')
    closure = official_plan['closures'][stage['name']]
    endpoints = [stage['namespace'] + '.' + e for e in stage['endpoints']]
    observed = guard.check_official(stage['module'], closure, endpoints, receipt, invocation,
        rp.parent / 'official_kernel_replay.log', rp.parent / 'imported_axiom_audit.log', rp.parent / 'AxiomAudit.lean')
    guard.exact(guard.original_map(invocation['protected_before']),
                guard.original_map(invocation['protected_after']), 'Complete current-stage protected map unchanged')
    for path, pin in guard.original_map(invocation['protected_before']).items():
        checked(Path(path), pin)
    originals = [immutable_row(ROOT / path) for path in official_plan['files']]
    for p in sorted(sd.rglob('*')):
        if p.is_file():
            need(not p.is_symlink(), 'Only retained regular owned evidence')
            originals.append(immutable_row(p))
    original_stage = Path(stage['staging_directory']) / stage['name'] / 'attempt_0001'
    for name in ('receipt.json', 'compiler.log', 'source.lean.snapshot', 'module.olean', 'started.json', 'mirrors.json'):
        p = original_stage / name
        originals.append({'path': str(p), 'sha256': digest(p), 'bytes': p.stat().st_size})
    # Temporary original-stage files are retained separately; the dependency map uses workspace mirrors.
    stage_originals = [r for r in originals if Path(r['path']).is_relative_to(ROOT)]
    stage_originals = add_rows([], stage_originals)
    certificate = {
        'schema': 'p196-fixed-numeric-certificate-chain-original-stage-verification-v1',
        'status': 'PASS_CURRENT_STAGE_COMPILE_REPLAY_AND_AUDITS',
        'independent_acceptance': 'PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW',
        'index': index, 'module': stage['module'], 'source_sha256': stage['source_sha256'],
        'new_source_compile_attempt': 1, 'global_compile_ordinal': stage['global_compile_ordinal'],
        'object_sha256': cr['object_sha256'], 'object_bytes': cr['object_bytes'],
        'compile_receipt_sha256': digest(original_stage / 'receipt.json'),
        'compile_harness_sha256': harness_sha, 'execution_inputs_sha256': digest(sd / 'harness/execution_inputs.json'),
        'official_receipt_sha256': digest(rp), 'invocation_sha256': digest(ip),
        'batch_plan_sha256': official_plan['batch_plan_sha256'], 'batch_review_sha256': official_plan['batch_review_sha256'],
        'compile_protected_inputs': before, 'closure': closure, 'ordered_axiom_audit': observed,
        'original_files': stage_originals, 'durable_original_stage_files': [r for r in originals if not Path(r['path']).is_relative_to(ROOT)],
        'compile_helper_invocations': 1, 'official_helper_invocations': 1,
        'fresh_endpoint_audits': len(endpoints), 'old_import_compiles': 0, 'old_import_replays': 0,
        'solver_calls': 0, 'native_queries': 0}
    dump(sd / 'stage_verified.json', certificate)
    return certificate

def execute(package, evidence, state):
    checked(package / 'plan.json', PLAN_SHA)
    plan = load_json(package / 'plan.json')
    manifest, observed = context(package, plan, evidence)
    state['phase'] = 'FRESH_FIXED_BATCH_SOURCE_MATERIALIZATION'
    materialize_source(package, plan, manifest, observed)
    guard = load_guard(D / 'prepared_source', plan)
    state['phase'] = 'PRESERVED_FAILURE_AND_CHANGED_SOURCE_GATE'
    guard.require_original_failed_batch()
    checked(package / 'restore_inputs.py', plan['restorer_sha256'])
    state['phase'] = 'ONE_ORIGINAL_ACCEPTED_INPUT_RESTORATION'
    restore_env = dict(os.environ)
    restore_env.pop('PYTHONOPTIMIZE', None)
    state['restoration_helper_invocations'] = 1
    child([sys.executable, '-B', '-E', str(package / 'restore_inputs.py'), '--package', str(package)],
          STATE / 'restoration_driver.log', 1800, restore_env)
    known, inventory, inputs, binding = guard.base_dependencies()
    restored = load_json(STATE / 'restored_inputs.json')
    need(restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED' and
         restored['p196_compilations'] == restored['p196_replays'] == 0 and
         restored['source_object_import_pairs'] == 86,
         'Only exact accepted byte restoration, with no proof repetition')
    guard.exact(restored['restored_files'], guard.frozen_snapshot(inputs['protected_files']),
                'All original protection paths restored exactly')
    need(len(known) == 86, 'Actual accepted dependency base')
    previous = []
    for index in range(2):
        state['stage_index'] = index
        state['phase'] = 'CURRENT_STAGE_PREDECESSOR_AND_SOURCE_BINDING'
        current_inventory, current_inputs, harness_sha = prepare_stage(
            index, D / 'prepared_source', plan, guard, inventory, inputs, previous)
        cr, before = compile_stage(index, D / 'prepared_source', plan, guard, current_inputs, harness_sha, state)
        state['phase'] = 'CURRENT_GENUINE_OBJECT_OFFICIAL_PLAN_BINDING'
        official_plan = freeze_official(index, D / 'prepared_source', plan, guard,
            current_inventory, current_inputs, cr, before, harness_sha)
        certificate = verify_stage(index, D / 'prepared_source', plan, guard, official_plan,
                                   cr, before, harness_sha, state)
        previous.append(certificate)
        state['completed_stages'] = index + 1
    need(len(previous) == 2 and sum(c['fresh_endpoint_audits'] for c in previous) == 4 and
         state['compile_helper_invocations'] == state['official_helper_invocations'] == 2,
         'Exactly the full original two-stage execution')
    dump(D / 'batch_verified.json', {
        'schema': 'p196-fixed-numeric-certificate-chain-original-batch-verification-v1',
        'status': 'PASS_ALL_TWO_STAGES_PENDING_INDEPENDENT_ORIGINAL_EVIDENCE_REVIEW',
        'module_count': 2, 'strict_compiles': 2, 'same_object_official_replays': 2,
        'fresh_endpoint_audits': 4, 'compiler_source_replays': 0, 'old_import_compiles': 0,
        'original_failed_run_preserved': 51869621362, 'old_failed_source_retries': 0,
        'old_import_replays': 0, 'runtime_restorations': 1, 'solver_calls': 0, 'native_queries': 0,
        'stage_certificates': [immutable_row(guard.stage_dir(i) / 'stage_verified.json') for i in range(2)],
        'batch_plan_sha256': PLAN_SHA, 'independent_acceptance': None, 'P196': 'UNRESOLVED'})
    state['phase'] = 'ALL_TWO_ORIGINAL_STAGES_VERIFIED'

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    need(re.fullmatch('[0-9a-f]{64}', PLAN_SHA) is not None, 'Inert batch cannot execute before actual dependency binding')
    evidence = package / 'execution_evidence'
    need(not evidence.exists(), 'Never repeat the original fixed-batch execution')
    evidence.mkdir()
    state = {'phase': 'SOURCE_AND_DISPATCH_PREFLIGHT', 'stage_index': None,
             'completed_stages': 0, 'restoration_helper_invocations': 0,
             'compile_helper_invocations': 0, 'official_helper_invocations': 0}
    try:
        execute(package, evidence, state)
        dump(evidence / 'completion.json', {
            'status': 'FIXED_BATCH_COMPLETE_PENDING_INDEPENDENT_READBACK', **state,
            'batch_report_sha256': digest(D / 'batch_verified.json'),
            'old_import_compiles': 0, 'old_proof_replays': 0, 'native_queries': 0})
    except BaseException as error:
        dump(evidence / 'failure.json', {
            'status': 'INCOMPLETE_STOPPED_BEFORE_LATER_STAGES', **state,
            'error_class': type(error).__name__,
            'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,
            'old_import_compiles': 0, 'old_proof_replays': 0, 'native_queries': 0,
            'no_automatic_retry': True, 'successful_stages_must_never_repeat': True,
            'actual_proof_status_requires_original_retained_receipts': True})
        raise RuntimeError('Fixed batch incomplete; original stage evidence retained without retry') from None

if __name__ == '__main__':
    main()
