#!/usr/bin/env python3
"""Bindings for only the repaired Compact target over the unchanged accepted Separator closure."""
import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_compact_transition_separator/repair1_verification'
B = ROOT / 'anchored_successor_normalization/native/lean'
NAMES = ('ProfileCompactTransitionSeparator',)
COUNTS = (2,)
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
LOOP = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut'
LOOP_SOURCE_SHA = '1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f'
LOOP_ENDPOINT = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.ReachDepth.LoopCut.reachable_cut_seed_or_incoming'
BASE_MODULES = ('P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutExactness',
                'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFiniteCutClause',
                'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutSeparator')
BASE_SOURCES = ('d2f0a03fe019d77cd75ee03a3474f3b315ddf958e83ee4d7661ab632bcba357b',
                'd94d2ab781c0b5a625b386c240334f3d0b9f0cedd698da5c48e6d63d902cd742',
                '82e83389ca7d734441612d9c7e524d0edc6e11dd6fef8c630e735a173862ade2')
BASE_COUNTS = (4, 3, 4)
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False)

def exact(left, right, message):
    need(canonical(left) == canonical(right), message)

def checked(path, pin, size=None):
    need(path.is_file() and not path.is_symlink(), 'Regular pinned evidence required')
    need(re.fullmatch('[0-9a-f]{64}', pin or '') is not None, 'Actual digest required')
    need(size is None or (type(size) is int and path.stat().st_size == size), 'Exact evidence byte count')
    need(sha(path) == pin, 'Original evidence digest')
    return path

def read(path, pin=None, size=None):
    if pin is not None:
        checked(path, pin, size)
    def unique_pairs(pairs):
        out = {}
        for key, value in pairs:
            need(key not in out, 'Duplicate JSON key')
            out[key] = value
        return out
    return json.loads(path.read_bytes(), object_pairs_hook=unique_pairs)

def absolute(path):
    p = pathlib.Path(path)
    need(p.is_absolute() and p.is_relative_to(ROOT) and '..' not in p.parts, 'Owned absolute input path')
    return p

def relative(path):
    p = pathlib.Path(path)
    need(not p.is_absolute() and p.parts and '..' not in p.parts and '\\' not in path and p.as_posix() == path,
         'Canonical relative evidence path')
    return p

def stage_dir(index):
    need(type(index) is int and index == 0, 'Only the single repaired Compact stage')
    return D / 'stages' / (str(index).zfill(2) + '_' + NAMES[index])

def module_path(module, suffix):
    need(module.startswith('P196.') and all(re.fullmatch('[A-Za-z0-9_]+', x) for x in module.split('.')),
         'Pinned P196 module name')
    return B.joinpath(*module.split('.')).with_suffix(suffix)

def original_map(value):
    out = {}
    for name, pin in value.items():
        p = pathlib.Path(name)
        if not p.is_absolute():
            p = ROOT / relative(name)
        p = absolute(str(p))
        need(str(p) not in out or out[str(p)] == pin, 'No conflicting protected aliases')
        out[str(p)] = pin
    return out

def frozen_snapshot(rows):
    out = {}
    for row in rows:
        p = absolute(row['path'])
        checked(p, row['sha256'], row['bytes'])
        need(str(p) not in out, 'Unique protected destinations')
        out[str(p)] = row['sha256']
    return out

def retained_original_history(package, plan):
    binding = read(package / 'original_history_binding.json', plan['original_history_binding_sha256'])
    need(binding['status'] == 'BOUND_ACTUAL_PRIOR_SUCCESS_AND_FAILURE' and
         binding['original_run_id'] == 51828614641 and binding['original_job_id'] == 160231965402 and
         binding['original_attempt'] == 1 and
         binding['original_source_commit'] == '86c80616be24f31526e3551e3c542cfbf61dab7a',
         'Only the retained original sibling execution may authorize this repair')
    roles = binding['original_roles']
    need(len(roles) == 30 and '0_stage_verified' in roles and '1_compile_receipt' in roles and
         '1_object' not in roles and '1_official_receipt' not in roles,
         'Original success and failure remain distinct')
    for row in roles.values():
        checked(package / relative(row['path']), row['sha256'], row['bytes'])
    def role(name):
        row = roles[name]
        return read(package / relative(row['path']), row['sha256'], row['bytes'])
    primary_row = binding['primary']
    primary_path = checked(package / relative(primary_row['path']), primary_row['sha256'], primary_row['bytes'])
    primary = read(primary_path)
    acceptance = binding['root_acceptance']
    need(type(acceptance) is dict and binding['root_acceptance_commit'] is not None,
         'Actual independent acceptance of the completed sibling is required')
    root = read(package / relative(acceptance['path']), acceptance['sha256'], acceptance['bytes'])
    need(root['status'] == binding['root_acceptance_status'] and root['status'].startswith('PASS_'),
         'Exact original independent acceptance status')
    selected = root
    keys = binding['root_primary_sha256_selector']
    need(type(keys) is list and keys and all(type(k) is str for k in keys), 'Explicit original primary selector')
    for key in keys:
        need(type(selected) is dict and key in selected, 'Existing original acceptance field')
        selected = selected[key]
    need(selected == sha(primary_path), 'Independent acceptance binds the exact original primary')
    need(primary['status'] == 'PASS' and primary['module_count'] == primary['fresh_kernel_replays'] == 1 and
         primary['fresh_endpoint_audits'] == 3 and primary['incomplete_modules'] == 0 and
         primary['accepted_dependency_modules'] == 84 and primary['logical_module_count'] == 85,
         'Only original Characterization one-module three-audit acceptance')
    need(len(primary['modules']) == 1, 'No failed Compact acceptance in the prior primary')
    success = binding['original_success']
    target = primary['modules'][0]
    need(target['module'] == success['module'] ==
         'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization' and
         target['source_sha256'] == success['source_sha256'] ==
         '1ffb7379ffcf5228869eda2f685bc20916a5b04b80be3f7d221a365778b46bbe' and
         target['object_sha256'] == success['object_sha256'] ==
         'efb52cee8a1afb64515c66af640335bcce19c19c202541eaec4c18f4d3e73430' and
         target['object_bytes'] == success['object_bytes'] == 68944 and
         roles['0_object']['sha256'] == success['object_sha256'] and
         roles['0_object']['bytes'] == success['object_bytes'],
         'Same retained successful source and genuine object')
    certificate = role('0_stage_verified')
    need(certificate['status'] == 'PASS_CURRENT_STAGE_COMPILE_REPLAY_AND_AUDITS' and
         certificate['module'] == success['module'] and certificate['fresh_endpoint_audits'] == 3 and
         certificate['compile_helper_invocations'] == certificate['official_helper_invocations'] == 1 and
         certificate['compile_receipt_sha256'] == roles['0_compile_receipt']['sha256'] and
         certificate['official_receipt_sha256'] == roles['0_official_receipt']['sha256'] and
         certificate['invocation_sha256'] == roles['0_official_invocation']['sha256'],
         'Preserved original successful stage links, without any new invocation')
    failed = role('1_compile_receipt')
    need(failed['status'] == 'COMPILER_ERROR' and failed['returncode'] == 1 and
         failed['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator' and
         failed['source_sha256'] == '461bdbd24571578b17ee002f9253449fc39d7cfa569863d204445df3274747e9' and
         failed['compiler_log_sha256'] == roles['1_compiler_log']['sha256'] and
         failed.get('object_sha256') is None and failed['protected_inputs_unchanged'] is True,
         'Actual failed Compact compile, never an accepted object or replay')
    exact(failed['protected_inputs_before'], failed['protected_inputs_after'], 'Original failure preserved all inputs')
    need(binding['accepted_imports'] == 84 and binding['closure'] == 85 and
         binding['old_successful_stages_to_execute'] == [] and
         success['protected_as_evidence_only'] is True and success['installed_as_import'] is False and
         plan['stages'][0]['source_sha256'] == binding['repaired_source']['sha256'] ==
         '2be3a1042e72b0680d4ec9cafa1934b4bf70873a96dd33f4785d893bae6bea76',
         'Repaired Compact only; completed Characterization stays evidence, never a new import')
    return binding

def authority():
    package = D / 'prepared_source'
    context = read(D / 'execution_context.json')
    plan = read(package / 'plan.json', context['plan_sha256'])
    manifest = read(package / 'source_manifest.json', context['source_manifest_sha256'])
    review = read(package / 'execution_review.json', context['execution_review_sha256'])
    need(plan['schema'] == 'p196-compact-transition-separator-repair1-first-batch-plan-v1' and
         plan['status'] == 'BOUND_ACCEPTED_BASE_AND_ORIGINAL_FAILURE_PENDING_ROOT_ACTIVATION', 'Actual base acceptance, never an inert plan')
    need(review['status'] == 'PASS_COMPACT_REPAIR1_SOURCE_AND_EXECUTION_BOUNDARY' and
         review['plan_sha256'] == context['plan_sha256'] and
         review['source_manifest_sha256'] == context['source_manifest_sha256'] and
         review['coordinator_sha256'] == sha(package / 'run_fixed_batch.py') and
         review['runtime_actual_binding_authorized'] is True and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Original independent fixed-batch execution authorization')
    exact(review['fixed_modules'], list(NAMES), 'Only the independently authorized repaired Compact module')
    exact(review['endpoint_counts'], list(COUNTS), 'Exactly two fresh endpoint audits')
    need(len(plan['stages']) == 1 and len(manifest['files']) == len({r['path'] for r in manifest['files']}),
         'Fixed source manifest and stage count')
    for row in manifest['files']:
        checked(package / relative(row['path']), row['sha256'], row['bytes'])
    for i, stage in enumerate(plan['stages']):
        need(stage['index'] == i and stage['name'] == NAMES[i] and
             stage['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + NAMES[i] and
             stage['endpoint_count'] == len(stage['endpoints']) == COUNTS[i] and
             stage['accepted_dependency_count'] == 84 and stage['closure_count'] == 85,
             'Exact fixed stage identity and dependency count')
        source = checked(package / 'sources' / (NAMES[i] + '.lean.txt'), stage['source_sha256'], stage['source_bytes'])
        review_row = stage['source_review']
        need(review_row is not None, 'Actual existing source/API review')
        source_review = read(package / relative(review_row['path']), review_row['sha256'], review_row['bytes'])
        need(source_review['status'] == review_row['status'], 'Exact independently reviewed source status')
        direct = []
        for line in source.read_text().splitlines():
            if line.startswith('import '):
                direct.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
        expected = BASE_MODULES[2]
        exact(direct, [expected], 'Only the independently accepted original Separator import')
        checked(package / 'templates' / NAMES[i] / 'compile_new_module.py.template', stage['compile_template_sha256'])
        checked(package / 'templates' / NAMES[i] / 'run_first_replay.py.template', stage['official_template_sha256'])
    checked(package / 'batch_binding.py', plan['binding_guard_sha256'])
    checked(package / 'replay_owned_module.py', HELPER_SHA)
    retained_original_history(package, plan)
    return package, plan, context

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


def role_bytes(binding, role):
    row = binding['roles'][role]
    path = absolute(row['path'])
    checked(path, row['sha256'], row['bytes'])
    return path

def check_official(module, closure, endpoints, receipt, invocation, kernel, audit, query):
    need(receipt['status'] == invocation['status'] == 'PASS' and receipt['module'] == invocation['module'] == module,
         'Genuine completed official receipt and wrapper invocation')
    exact(receipt['before'], closure, 'Exact original same-object closure before')
    exact(receipt['after'], closure, 'Exact original same-object closure after')
    exact(invocation['expected_closure'], closure, 'Original invocation closure')
    exact(receipt['endpoints'], endpoints, 'Exact ordered endpoint audit scope')
    need(receipt['source_recompile'] is False and invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and invocation['official_replays'] == 1 and
         invocation['fresh_endpoint_audits'] == len(endpoints) and
         receipt['address_space_limit_bytes'] == 8 * 1024**3 and receipt['timeout_per_step'] == 1200 and
         receipt['compiler_sha256'] == COMPILER_SHA and receipt['checker_sha256'] == CHECKER_SHA,
         'Unchanged same-object scope, tools, and limits')
    exact(invocation['protected_before'], invocation['protected_after'], 'Original official protection equality')
    steps = receipt['steps']
    exact([s['stage'] for s in steps], ['official_kernel_replay', 'imported_axiom_audit'], 'Both official stages in order')
    need(len(steps) == 2 and all(type(s['returncode']) is int and s['returncode'] == 0 for s in steps),
         'Two actual successful processes')
    need(sha(kernel) == steps[0]['log_sha256'] and sha(audit) == steps[1]['log_sha256'],
         'Original replay and audit log digests')
    need(kernel.read_text().strip() == 'replaying ' + module, 'Only the declared original module replayed')
    expected_query = 'import ' + module + '\n' + '\n'.join('#print axioms ' + x for x in endpoints) + '\n'
    need(query.read_text() == expected_query, 'Exact fresh imported audit query')
    observed = _audit(audit.read_bytes(), endpoints)
    exact(invocation['ordered_axiom_audit'], observed, 'Original ordered axiom result')
    return observed

def base_dependencies():
    package, plan, context = authority()
    row = plan['actual_cut_chain_acceptance']
    need(row is not None, 'Actual independently accepted original three-stage batch is required')
    binding = read(package / 'base_binding.json', row['binding_sha256'])
    need(binding['status'] == 'BOUND_ACTUAL_ORIGINAL_CUT_CHAIN_FULL_ACCEPTANCE' and
         binding['accepted_dependency_count'] == 84, 'No pending or compiled-only base')
    known = read(package / 'reference/known_81_import_inventory.json', plan['known_81_inventory_sha256'])
    old = {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in known['modules']}
    need(len(known['modules']) == len(old) == 81 and LOOP in old, 'Exact original accepted eighty-one')
    primary_path = role_bytes(binding, 'primary')
    primary = read(primary_path)
    need(primary['status'] == 'PASS' and primary['module_count'] == primary['fresh_kernel_replays'] == 3 and
         primary['fresh_endpoint_audits'] == 11 and type(primary['incomplete_modules']) is int and primary['incomplete_modules'] == 0 and
         primary['compiler_sha256'] == COMPILER_SHA and primary['checker_sha256'] == CHECKER_SHA and
         primary['logical_module_count'] == 84, 'Actual accepted original three-module eleven-audit batch')
    exact(primary['accepted_module_pins'], old, 'Original eighty-one accepted pairs')
    need([m['module'] for m in primary['modules']] == list(BASE_MODULES) and
         [m['module'] for m in binding['modules']] == list(BASE_MODULES), 'Only the accepted original three targets')
    required_maps = [primary['protected_inputs']]
    for index, (target, bound) in enumerate(zip(primary['modules'], binding['modules'])):
        module = BASE_MODULES[index]
        source = module_path(module, '.lean')
        obj = module_path(module, '.olean')
        need(target['source_sha256'] == BASE_SOURCES[index] and bound['module'] == module and
             target['source_bytes'] == bound['source_bytes'] and target['object_bytes'] == bound['object_bytes'] and
             target['object_sha256'] == bound['object_sha256'], 'Exact original accepted target source/object')
        checked(source, target['source_sha256'], target['source_bytes'])
        checked(obj, target['object_sha256'], target['object_bytes'])
        with obj.open('rb') as stream:
            need(stream.read(5) == b'olean' and target['object_bytes'] >= 64, 'Genuine original accepted object')
        need(role_bytes(binding, bound['roles']['source']).read_bytes() == source.read_bytes() and
             sha(role_bytes(binding, bound['roles']['object'])) == target['object_sha256'], 'Exact original raw carriers')
        need(module not in old, 'No duplicate accepted base module')
        old[module] = {'source': target['source_sha256'], 'object': target['object_sha256']}
        op = role_bytes(binding, bound['roles']['official'])
        ip = role_bytes(binding, bound['roles']['invocation'])
        cp = role_bytes(binding, bound['roles']['compile'])
        official, invocation, compile_record = read(op), read(ip), read(cp)
        need(invocation['official_receipt_sha256'] == sha(op) and
             target['official_receipt_sha256'] == sha(op) and target['invocation_receipt_sha256'] == sha(ip) and
             target['compile_receipt_sha256'] == sha(cp), 'Original three raw receipt links')
        need(len(target['endpoints']) == BASE_COUNTS[index] and target['endpoints'] == bound['endpoints'],
             'Original endpoint scope remains unchanged')
        check_official(module, old, target['endpoints'], official, invocation,
            role_bytes(binding, bound['roles']['kernel_log']), role_bytes(binding, bound['roles']['audit_log']),
            role_bytes(binding, bound['roles']['audit_query']))
        need(compile_record['status'] == 'COMPILER_SUCCESS' and type(compile_record['returncode']) is int and
             compile_record['returncode'] == 0 and compile_record['module'] == module and
             compile_record['source_sha256'] == target['source_sha256'] and
             compile_record['object_sha256'] == target['object_sha256'] and compile_record['object_bytes'] == target['object_bytes'] and
             compile_record['compiler_sha256'] == COMPILER_SHA and
             compile_record['compiler_log_sha256'] == sha(role_bytes(binding, bound['roles']['compiler_log'])) and
             compile_record['protected_inputs_unchanged'] is True and compile_record['official_replay'] is False and
             compile_record['old_import_build'] is False, 'Genuine original compile, never rebuilt')
        exact(compile_record['protected_inputs_before'], compile_record['protected_inputs_after'], 'Original compile protections')
        required_maps.extend([compile_record['protected_inputs_before'], invocation['protected_before']])
    root_review = read(role_bytes(binding, 'independent_review'))
    need(root_review['status'] == 'PASS_FIXED_CUT_CHAIN_ORIGINAL_VERIFICATION_ACCEPTANCE' and
         root_review['primary_sha256'] == sha(primary_path) and root_review['module_count'] == 3 and
         root_review['fresh_endpoint_audits'] == 11 and root_review['logical_module_count'] == 84,
         'Genuine independent full acceptance of the same original batch')
    exact({key: binding['roles'][key]['sha256'] for key in ('primary', 'independent_review')},
          row['accepted_role_sha256'], 'Root-authorized actual base evidence')
    inputs = read(package / 'base_execution_inputs.json', plan['base_execution_inputs_sha256'])
    inventory = read(package / 'base_import_inventory.json', plan['base_inventory_sha256'])
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['dependency_count'] == 84 and
         inputs['complete_closure_count'] == 85 and
         inventory['accepted_dependency_modules'] == len(inventory['modules']) == 84,
         'The repaired target retains the same accepted eighty-four imports')
    inventory_pins = {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in inventory['modules']}
    exact(inventory_pins, old, 'All and only the original accepted eighty-four')
    protected = frozen_snapshot(inputs['protected_files'])
    inherited = read(package / 'reference/known_1339_execution_inputs.json', plan['known_1339_inputs_sha256'])
    need(len(inherited['protected_files']) == 1339, 'Retained original first-batch base')
    required_maps.append({r['path']: r['sha256'] for r in inherited['protected_files']})
    for required in required_maps:
        for path, pin in original_map(required).items():
            need(protected.get(path) == pin, 'No old protection omitted or reassigned')
    for r in inventory['modules']:
        for kind, suffix in (('source', '.lean'), ('object', '.olean')):
            p = module_path(r['module'], suffix)
            need(str(p) == str(ROOT / relative(r[kind])) and protected.get(str(p)) == r[kind + '_sha256'],
                 'Actual accepted pair is protected')
            checked(p, r[kind + '_sha256'], r[kind + '_bytes'])
    return old, inventory, inputs, binding

def check_compile(index, receipt_path, harness_sha, expected_before):
    package, plan, context = authority()
    stage = plan['stages'][index]
    target = module_path(stage['module'], '.lean')
    obj = target.with_suffix('.olean')
    cr = read(receipt_path)
    need(cr['status'] == 'COMPILER_SUCCESS' and type(cr['returncode']) is int and cr['returncode'] == 0,
         'Current new strict compilation actually succeeded')
    need(cr['module'] == stage['module'] and cr['source_sha256'] == stage['source_sha256'] and
         cr['harness_sha256'] == harness_sha and cr['compiler_sha256'] == COMPILER_SHA and
         cr['official_replay'] is False and cr['old_import_build'] is False and
         cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] == 60,
         'Exact reviewed source, single-target helper, strict tools and limits')
    expected_stage = pathlib.Path(stage['staging_directory']) / stage['name'] / 'attempt_0001'
    need(pathlib.Path(cr['stage_path']) == expected_stage and receipt_path == expected_stage / 'receipt.json',
         'Only the first original current-stage receipt')
    exact(cr['command'], [str(ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'),
          '-j1', '-s262144', '-DwarningAsError=true', '-o', str(expected_stage / 'module.olean'), str(target)],
          'Exact strict compiler command')
    need(cr['protected_inputs_unchanged'] is True, 'Current compile protection verdict')
    exact(cr['protected_inputs_before'], cr['protected_inputs_after'], 'Current compile protected map unchanged')
    exact(cr['protected_inputs_before'], expected_before, 'Every prepared input plus original guard rows protected')
    checked(target, stage['source_sha256'], stage['source_bytes'])
    checked(expected_stage / 'source.lean.snapshot', stage['source_sha256'], stage['source_bytes'])
    checked(expected_stage / 'compiler.log', cr['compiler_log_sha256'])
    need(type(cr['object_bytes']) is int and cr['object_bytes'] >= 64, 'Genuine new object size')
    checked(expected_stage / 'module.olean', cr['object_sha256'], cr['object_bytes'])
    checked(obj, cr['object_sha256'], cr['object_bytes'])
    with obj.open('rb') as stream:
        need(stream.read(5) == b'olean', 'Genuine new Lean object header')
    mirrors = read(expected_stage / 'mirrors.json')
    need(mirrors['receipt_sha256'] == sha(receipt_path) and
         all(v['status'] == 'MATCH' for v in mirrors['mirrors'].values()),
         'Original durable stage and workspace mirrors all complete')
    history = stage_dir(index) / 'compile_history' / stage['name']
    exact([p.name for p in sorted(history.glob('attempt_*'))], ['attempt_0001'], 'No hidden compile retry')
    checked(history / 'attempt_0001/receipt.json', sha(receipt_path))
    checked(history / 'attempt_0001/module.olean', cr['object_sha256'], cr['object_bytes'])
    return cr

def verified_predecessors(index, inherited):
    package, plan, context = authority()
    known = dict(inherited)
    need(len(known) == 84 and all(m in known for m in BASE_MODULES), 'Accepted original Separator closure is the fixed repair base')
    for i in range(index):
        stage = plan['stages'][i]
        sd = stage_dir(i)
        certificate = read(sd / 'stage_verified.json')
        need(certificate['status'] == 'PASS_CURRENT_STAGE_COMPILE_REPLAY_AND_AUDITS' and
             certificate['index'] == i and certificate['module'] == stage['module'] and
             certificate['independent_acceptance'] == 'PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW' and
             certificate['batch_plan_sha256'] == context['plan_sha256'] and
             certificate['batch_review_sha256'] == context['execution_review_sha256'],
             'Only a completed original earlier sibling may authorize the next stage')
        need(certificate['compile_helper_invocations'] == certificate['official_helper_invocations'] == 1 and
             certificate['fresh_endpoint_audits'] == COUNTS[i] and certificate['old_import_compiles'] ==
             certificate['old_import_replays'] == 0, 'Single original earlier-stage execution')
        for row in certificate['original_files']:
            checked(absolute(row['path']), row['sha256'], row['bytes'])
        inputs = read(sd / 'harness/execution_inputs.json', certificate['execution_inputs_sha256'])
        harness = checked(sd / 'harness/compile_new_module.py', certificate['compile_harness_sha256'])
        template = (package / 'templates' / stage['name'] / 'compile_new_module.py.template').read_text()
        need(template.count('__STAGE_INPUTS_SHA256__') == 1 and
             harness.read_text() == template.replace('__STAGE_INPUTS_SHA256__', sha(sd / 'harness/execution_inputs.json')),
             'Earlier strict helper is the exact reviewed template binding')
        compile_path = pathlib.Path(stage['staging_directory']) / stage['name'] / 'attempt_0001/receipt.json'
        cr = check_compile(i, compile_path, sha(harness), certificate['compile_protected_inputs'])
        closure = dict(known)
        need(stage['module'] not in closure, 'No duplicate stage import')
        closure[stage['module']] = {'source': stage['source_sha256'], 'object': cr['object_sha256']}
        official_root = sd / 'official_gate/transport_kernel_verification' / stage['name'] / 'attempt_0001'
        rp = official_root / 'receipt.json'
        ip = sd / 'official_gate/invocations' / (stage['name'] + '.json')
        official, invocation = read(rp), read(ip)
        need(sha(rp) == certificate['official_receipt_sha256'] == invocation['official_receipt_sha256'] and
             sha(ip) == certificate['invocation_sha256'] and sha(compile_path) == certificate['compile_receipt_sha256'],
             'Earlier certificate points to the actual original three receipts')
        endpoints = [stage['namespace'] + '.' + e for e in stage['endpoints']]
        check_official(stage['module'], closure, endpoints, official, invocation,
                       official_root / 'official_kernel_replay.log',
                       official_root / 'imported_axiom_audit.log', official_root / 'AxiomAudit.lean')
        exact(certificate['closure'], closure, 'Earlier complete same-object closure')
        need(len(closure) == 85, 'Each independent sibling has the same eighty-five-module closure')
        for path, pin in original_map(invocation['protected_before']).items():
            checked(pathlib.Path(path), pin)
        # Earlier sibling proof bytes stay protected; its module is not an import of the next sibling.
    return known

def extend_original_scope(inherited_eighty, index):
    accepted, inventory, inputs, binding = base_dependencies()
    exact({m:p for m,p in accepted.items() if m != LOOP and m not in BASE_MODULES}, inherited_eighty,
          'Unchanged original eighty-module scope; four later accepted modules are separately bound')
    return verified_predecessors(index, accepted)

def require_official_authorization(index, stage_plan, wrapper):
    package, batch, context = authority()
    stage = batch['stages'][index]
    sd = stage_dir(index)
    plan_path = sd / 'official_gate/plan.json'
    need(stage_plan['batch_plan_sha256'] == context['plan_sha256'] and
         stage_plan['batch_review_sha256'] == context['execution_review_sha256'] and
         stage_plan['binding_guard_sha256'] == batch['binding_guard_sha256'] and
         stage_plan['stage_index'] == index,
         'The original independent batch authorization governs this deterministic binding')
    raw = (package / 'templates' / stage['name'] / 'run_first_replay.py.template').read_text()
    values = {
        '__ACTUAL_PLAN_SHA__': sha(plan_path),
        '__STAGE_SOURCE_PLAN_SHA256__': sha(sd / 'harness/endpoint_plan.json'),
        '__STAGE_INVENTORY_SHA256__': sha(sd / 'harness/import_inventory.json'),
        '__STAGE_COMPILE_HARNESS_SHA256__': sha(sd / 'harness/compile_new_module.py'),
        '__BATCH_BINDING_GUARD_SHA256__': batch['binding_guard_sha256']}
    for token, value in values.items():
        need(raw.count(token) >= 1, 'Every reviewed official template binding has an exact role')
        raw = raw.replace(token, value)
    need(wrapper.read_text() == raw, 'Exact reviewed wrapper, no runtime-authored proof logic')
    authorization = read(sd / 'official_gate/batch_stage_authorization.json')
    exact(authorization, {
        'schema': 'p196-compact-transition-separator-repair1-actual-stage-authorization-v1',
        'status': 'BOUND_TO_ORIGINAL_ROOT_REVIEWED_FIXED_BATCH',
        'not_an_independent_review': True,
        'stage_index': index,
        'batch_plan_sha256': context['plan_sha256'],
        'batch_review_sha256': context['execution_review_sha256'],
        'stage_plan_sha256': sha(plan_path),
        'wrapper_sha256': sha(wrapper),
        'compile_receipt_sha256': stage_plan['modules'][0]['compile_receipt_sha256'],
        'helper_sha256': HELPER_SHA}, 'Truthful exact binding receipt; no fabricated reviewer verdict')
    inherited, inventory, inputs, binding = base_dependencies()
    verified = verified_predecessors(index, inherited)
    exact(stage_plan['accepted_module_pins'], verified, 'All previous stages fully verified before use')
    row = stage_plan['modules'][0]
    compile_path = ROOT / relative(row['compile_receipt'])
    need(compile_path == stage_dir(index) / 'compile_history' / stage['name'] / 'attempt_0001/receipt.json',
         'Current first compile receipt path')
    cr = read(compile_path)
    need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0 and
         cr['object_sha256'] == row['object_sha256'] and cr['source_sha256'] == stage['source_sha256'],
         'No official gate before genuine current-stage compilation')
    for path, pin in original_map(cr['protected_inputs_before']).items():
        rel = str(pathlib.Path(path).relative_to(ROOT))
        need(stage_plan['files'].get(rel, {}).get('sha256') == pin, 'No compile protection omitted from official scope')
    return True

