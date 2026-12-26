#!/usr/bin/env python3
"""Fresh stage-zero official authorization; original batch checks remain historical provenance."""
import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_numeric_certificate_chain/linter_repair_0001'
B = ROOT / 'anchored_successor_normalization/native/lean'
NAMES = ('ProfileCompactCertificateCompleteness', 'ProfileCheckedNumericCharacterization')
COUNTS = (3, 1)

RECOVERY_ROOT = ROOT / 'profile_numeric_certificate_chain/stage0_official_recovery_0001'
ORIGINAL_COMPILED_HEAD = '62b1788f2ba7f617234600f676c7a5224fb6b0a2'
ORIGINAL_SOURCE_SHA = '700247aeb98c7369fdd3a815b0ffb85e2fd7cbe6ce74bd06c671bb10ad0fc2b4'
ORIGINAL_COMPILE_SHA = '2035fe798aa9b380f49ae62f01ed259100d704e1798f924670e703c4c85e85b0'
ORIGINAL_OBJECT_SHA = '0e02486873171b820044263daef2d6aa07ae03a8c106f747bc74cf1e637ae179'
ORIGINAL_PRIMARY_SHA = 'd3e6bdcd32aebd0f9670f8f63d226f68796b4c2b973fc18eb3782051eecbaaa9'
ORIGINAL_CONTEXT_SHA = 'ee33015d66c417add335967b8504054d5aa9552d67fb6c8125dbcacdde9b0f14'
ORIGINAL_BATCH_PLAN_SHA = 'f044a3be923270436a70eed346f6e321ab4765cf68d6604314cfb28a12892be3'
ORIGINAL_BATCH_REVIEW_SHA = '8f4a5250b4c4f1139d40046c18b5c2e9cb71199f835eab8987ca575e38910b47'
ORIGINAL_OFFICIAL_PLAN_SHA = '2bbff7b3b37cc958acd638166ebb84e0cc9bd7978758cc53bfaeda30da903767'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
NUMERIC = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
NUMERIC_SOURCE_SHA = '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848'
NUMERIC_OBJECT_SHA = 'bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77'
NUMERIC_COMPILE_SHA = 'ddd04bc65345db60bb2411666c61ca28d6cf597fbfe78695d8dcd27b7f7c10d3'
NUMERIC_STRICT_ACCEPTANCE_SHA = '95b82b2dacd6123ffc77dd24f7bc4a154f7dc5936cfa39132065140390a14b93'
NUMERIC_ENDPOINTS = ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.negative_id_is_signed_negation', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.numeric_clause_length', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.numeric_clause_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.checked_certificate_unreachable', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.checked_numeric_clause_valid', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.numeric_clause_rejects_reference']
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
    need(type(index) is int and 0 <= index < 2, 'Only the two fixed stages')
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

def authority():
    package = D / 'prepared_source'
    context = read(D / 'execution_context.json')
    plan = read(package / 'plan.json', context['plan_sha256'])
    manifest = read(package / 'source_manifest.json', context['source_manifest_sha256'])
    review = read(package / 'execution_review.json', context['execution_review_sha256'])
    need(plan['schema'] == 'p196-fixed-numeric-certificate-chain-linter-repair1-plan-v1' and
         plan['status'] == 'BOUND_NUMERIC_BASE_CHANGED_SOURCE_PENDING_ROOT_ACTIVATION', 'Actual base acceptance, never an inert plan')
    need(review['status'] == 'PASS_FIXED_NUMERIC_CERTIFICATE_CHAIN_LINTER_REPAIR_SOURCE_AND_EXECUTION_BOUNDARY' and
         review['plan_sha256'] == context['plan_sha256'] and
         review['source_manifest_sha256'] == context['source_manifest_sha256'] and
         review['coordinator_sha256'] == sha(package / 'run_fixed_batch.py') and
         review['runtime_actual_binding_authorized'] is True and
         review['old_import_compiles'] == review['old_proof_replays'] == 0,
         'Original independent fixed-batch execution authorization')
    exact(review['fixed_modules'], list(NAMES), 'Only the two independently authorized new modules')
    exact(review['endpoint_counts'], list(COUNTS), 'Exactly four fresh endpoint audits')
    need(len(plan['stages']) == 2 and len(manifest['files']) == len({r['path'] for r in manifest['files']}),
         'Fixed source manifest and stage count')
    for row in manifest['files']:
        checked(package / relative(row['path']), row['sha256'], row['bytes'])
    for i, stage in enumerate(plan['stages']):
        need(stage['index'] == i and stage['name'] == NAMES[i] and
             stage['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + NAMES[i] and
             stage['endpoint_count'] == len(stage['endpoints']) == COUNTS[i] and
             stage['accepted_dependency_count'] == 86 + i and stage['closure_count'] == 87 + i,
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
        expected = NUMERIC if i == 0 else plan['stages'][i - 1]['module']
        exact(direct, [expected], 'Only the immediately preceding verified import')
        checked(package / 'templates' / NAMES[i] / 'compile_new_module.py.template', stage['compile_template_sha256'])
        checked(package / 'templates' / NAMES[i] / 'run_first_replay.py.template', stage['official_template_sha256'])
    checked(package / 'batch_binding.py', plan['binding_guard_sha256'])
    checked(package / 'replay_owned_module.py', HELPER_SHA)
    checked(package / 'changed_source_contract.json', plan['prior_failure_contract_sha256'])
    checked(package / 'diagnostic_contract.json', plan['diagnostic_contract_sha256'])
    need(review['prior_failure_contract_sha256'] == plan['prior_failure_contract_sha256'] and
         review['diagnostic_contract_sha256'] == plan['diagnostic_contract_sha256'] and
         review['source_repair_review_sha256'] == plan['stages'][0]['source_review']['sha256'],
         'Fresh Root approval binds the original failure, new source and diagnostic budget')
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

def require_original_failed_batch():
    package, plan, context = authority()
    contract = read(package / 'changed_source_contract.json', plan['prior_failure_contract_sha256'])
    need(contract['schema'] == 'p196-numeric-certificate-chain-changed-source-failure-contract-v1' and
         contract['status'] == 'SOURCE_ONLY_CHANGED_SOURCE_REQUIRES_FRESH_ROOT_EXECUTION_AUTHORITY',
         'Exact changed-source contract, never a retry of the failed source')
    expected = contract['original']
    need(expected['source_commit'] == '7b2cdcb8ac3e50567d617130e6f9402c474b8c87' and
         expected['run_id'] == 51869621362 and expected['job_id'] == 160363408832 and
         expected['attempt'] == 1 and expected['protected_input_count'] == 2445,
         'Frozen original failure identity')
    roles = contract['roles']
    paths = {name: checked(package / relative(row['path']), row['sha256'], row['bytes'])
             for name, row in roles.items()}
    manifest, verdict = read(paths['manifest']), read(paths['verification'])
    receipt, failure = read(paths['receipt']), read(paths['coordinator'])
    need(manifest['original_source_commit'] == expected['source_commit'] and
         manifest['original_run_id'] == expected['run_id'] and manifest['original_job_id'] == expected['job_id'] and
         manifest['original_attempt'] == 1 and manifest['intake_closed'] is True and
         manifest['original_log_acquisitions'] == manifest['original_decoder_invocations'] == 1 and
         manifest['original_artifact']['id'] == 17882055012 and manifest['original_artifact']['unread'] is True,
         'Original intake is closed; no archive or original log is consumed here')
    records = {row['role']: row for row in manifest['diagnostic_records']}
    need(len(records) == len(manifest['diagnostic_records']) == 42 and
         all(row['status'] == 'ABSENT_FROM_THIS_EXECUTION' for name, row in records.items()
             if name.startswith('1_')) and
         all(records[name]['status'] == 'ABSENT_FROM_THIS_EXECUTION' for name in
             ('0_object', '0_compiled_only_report', '0_official_started', '0_official_plan',
              '0_official_invocation', '0_official_receipt', '0_kernel_log', '0_audit_log',
              '0_audit_query', '0_stage_verified', 'batch_verification')),
         'No prior successful stage or official proof may be repeated')
    need(receipt['module'] == plan['stages'][0]['module'] and
         receipt['source_sha256'] == '1e34da0d6d4941aba7f5c2c5d734b95bbde108083243e577cb802586a4e5d3c8' and
         receipt['status'] == 'COMPILER_ERROR' and type(receipt['returncode']) is int and receipt['returncode'] == 1 and
         receipt['compiler_sha256'] == COMPILER_SHA and receipt['compiler_log_sha256'] == roles['log']['sha256'] and
         receipt['official_replay'] is False and receipt['old_import_build'] is False and
         receipt['protected_inputs_unchanged'] is True and receipt.get('object_sha256') is None and
         len(receipt['protected_inputs_before']) == 2445,
         'The original compiler failure, source, tool and unchanged protection map')
    exact(receipt['protected_inputs_before'], receipt['protected_inputs_after'],
          'Preserve every original failed-attempt protection entry without relabelling it')
    need(failure['status'] == 'INCOMPLETE_STOPPED_BEFORE_LATER_STAGES' and
         failure['phase'] == 'CURRENT_STAGE_STRICT_COMPILE' and failure['stage_index'] == 0 and
         failure['completed_stages'] == failure['official_helper_invocations'] == 0 and
         failure['compile_helper_invocations'] == failure['restoration_helper_invocations'] == 1 and
         failure['old_import_compiles'] == failure['old_proof_replays'] == 0,
         'Exactly one failed original compile; later stages and official helper unstarted')
    need(verdict['status'] == 'CONFIRMED_STRICT_COMPILER_ERROR_UNUSED_NESTED_PROPOSITION_BINDER' and
         verdict['original_source_commit'] == expected['source_commit'] and
         verdict['compile_receipt_sha256'] == roles['receipt']['sha256'] and
         verdict['compiler_log_sha256'] == roles['log']['sha256'] and
         verdict['completed_stages'] == verdict['official_replays'] == 0 and
         verdict['compiler_calls'] == 1 and verdict['stage1_started'] is False and verdict['object'] is None,
         'Exact published failure verification, never a proof acceptance')
    stage = plan['stages'][0]
    source = checked(package / 'sources' / (stage['name'] + '.lean.txt'), stage['source_sha256'], stage['source_bytes'])
    old_text = paths['source'].read_text()
    new_text = source.read_text()
    repair = contract['repair']
    need(repair['old'] == '(candidate_onehot : candidate.OneHot)' and
         repair['new'] == '(_candidate_onehot : candidate.OneHot)' and
         old_text.count(repair['old']) == 1 and new_text == old_text.replace(repair['old'], repair['new']) and
         stage['source_sha256'] == repair['source_sha256'] and stage['source_bytes'] == 7699 and
         stage['source_review']['sha256'] == repair['source_api_review_sha256'] and
         stage['global_compile_ordinal'] == 2 and plan['stages'][1]['global_compile_ordinal'] == 1,
         'Only the independently reviewed nested-binder repair; no proof or premise change')
    source_review = read(package / relative(stage['source_review']['path']), stage['source_review']['sha256'])
    need(source_review['status'] == 'PASS_PROFILE_COMPACT_CERTIFICATE_COMPLETENESS_NESTED_BINDER_REPAIR_SOURCE_API' and
         source_review['source_sha256'] == stage['source_sha256'] and source_review['source_bytes'] == 7699 and
         source_review['proof_body_unchanged'] is True and source_review['OneHot_requirement_preserved'] is True and
         source_review['linter_disabled'] is False,
         'Exact independent mathematical source repair approval')
    need(plan['stages'][1]['source_sha256'] ==
         'd14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2' and
         D == ROOT / 'profile_numeric_certificate_chain/linter_repair_0001',
         'Unchanged never-started second source and fresh repaired batch directory')
    return contract

def base_dependencies():
    package, plan, context = authority()
    row = plan['actual_numeric_acceptance']
    need(row is not None, 'Actual independently accepted NumericClause is required')
    binding = read(package / 'base_binding.json', row['binding_sha256'])
    need(binding['status'] == 'BOUND_ACTUAL_ORIGINAL_NUMERIC_CLAUSE_FULL_ACCEPTANCE' and
         binding['accepted_dependency_count'] == 86, 'No compiled-only or prospective dependency acceptance')
    known = read(package / 'reference/known_85_import_inventory.json', plan['known_85_inventory_sha256'])
    old = {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in known['modules']}
    need(len(known['modules']) == len(old) == 85 and NUMERIC not in old, 'Exact retained accepted eighty-five')
    primary_path = role_bytes(binding, 'primary')
    primary = read(primary_path)
    need(primary['status'] == 'PASS' and primary['module_count'] == primary['fresh_kernel_replays'] == 1 and
         primary['fresh_endpoint_audits'] == 6 and ((type(primary['incomplete_modules']) is int and primary['incomplete_modules'] == 0) or (type(primary['incomplete_modules']) is list and primary['incomplete_modules'] == [])) and
         primary['compiler_sha256'] == COMPILER_SHA and primary['checker_sha256'] == CHECKER_SHA,
         'Actual NumericClause one-module six-endpoint acceptance')
    exact(primary['accepted_module_pins'], old, 'NumericClause retains the exact accepted eighty-five')
    need(len(primary['modules']) == 1, 'Only one original NumericClause target')
    target = primary['modules'][0]
    need(target['module'] == NUMERIC and target['source_sha256'] == NUMERIC_SOURCE_SHA and
         target['object_sha256'] == NUMERIC_OBJECT_SHA and target['object_bytes'] == 391976 and
         target['compile_receipt_sha256'] == NUMERIC_COMPILE_SHA,
         'Unchanged original NumericClause source')
    checked(module_path(NUMERIC, '.lean'), NUMERIC_SOURCE_SHA, 12883)
    obj = checked(module_path(NUMERIC, '.olean'), target['object_sha256'], target['object_bytes'])
    with obj.open('rb') as stream:
        need(stream.read(5) == b'olean' and target['object_bytes'] >= 64, 'Actual accepted NumericClause object')
    need(role_bytes(binding, 'source').read_bytes() == module_path(NUMERIC, '.lean').read_bytes() and
         sha(role_bytes(binding, 'object')) == target['object_sha256'], 'Exact original source/object carriers')
    old[NUMERIC] = {'source': NUMERIC_SOURCE_SHA, 'object': target['object_sha256']}
    official_path = role_bytes(binding, 'official')
    invocation_path = role_bytes(binding, 'invocation')
    official, invocation = read(official_path), read(invocation_path)
    need(invocation['official_receipt_sha256'] == sha(official_path), 'Original NumericClause wrapper-to-receipt binding')
    check_official(NUMERIC, old, NUMERIC_ENDPOINTS, official, invocation,
                   role_bytes(binding, 'kernel_log'), role_bytes(binding, 'audit_log'), role_bytes(binding, 'audit_query'))
    need(target['compile_receipt_sha256'] == sha(role_bytes(binding, 'compile')) and
         target['official_receipt_sha256'] == sha(official_path) and
         target['invocation_receipt_sha256'] == sha(invocation_path),
         'Primary points to the same original three receipts')
    compile_record = read(role_bytes(binding, 'compile'))
    need(compile_record['status'] == 'COMPILER_SUCCESS' and type(compile_record['returncode']) is int and
         compile_record['returncode'] == 0 and compile_record['module'] == NUMERIC and
         compile_record['source_sha256'] == NUMERIC_SOURCE_SHA and
         compile_record['object_sha256'] == target['object_sha256'] and
         compile_record['object_bytes'] == target['object_bytes'] and
         compile_record['compiler_sha256'] == COMPILER_SHA and
         compile_record['compiler_log_sha256'] == sha(role_bytes(binding, 'compiler_log')) and
         compile_record['protected_inputs_unchanged'] is True and
         compile_record['official_replay'] is False and compile_record['old_import_build'] is False,
         'The genuine original strict compile, without a repeated build')
    exact(compile_record['protected_inputs_before'], compile_record['protected_inputs_after'], 'Original compile protections')
    strict_path = role_bytes(binding, 'strict_acceptance')
    need(sha(strict_path) == NUMERIC_STRICT_ACCEPTANCE_SHA, 'Exact prior original strict acceptance')
    strict = read(strict_path)
    need(strict['status'] == 'ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING' and
         strict['source']['sha256'] == NUMERIC_SOURCE_SHA and strict['source']['bytes'] == 12883 and
         strict['object']['sha256'] == NUMERIC_OBJECT_SHA and strict['object']['bytes'] == 391976 and
         strict['compile_receipt']['sha256'] == NUMERIC_COMPILE_SHA,
         'Full acceptance must retain the genuine originally compiled Numeric source and object')
    root_review_path = role_bytes(binding, 'independent_review')
    root_review = read(root_review_path)
    need(type(root_review['status']) is str and root_review['status'].startswith('PASS_'),
         'Actual original independent acceptance receipt')
    exact({key: binding['roles'][key]['sha256'] for key in ('primary', 'official', 'invocation', 'independent_review')},
          row['accepted_role_sha256'], 'Root-authorized original NumericClause role identities')
    inputs = read(package / 'base_execution_inputs.json', plan['base_execution_inputs_sha256'])
    inventory = read(package / 'base_import_inventory.json', plan['base_inventory_sha256'])
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['dependency_count'] == 86 and
         inventory['accepted_dependency_modules'] == len(inventory['modules']) == 86,
         'Actual accepted base inventory')
    inventory_pins = {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in inventory['modules']}
    exact(inventory_pins, old, 'Exactly eighty-five accepted dependencies plus NumericClause')
    protected = frozen_snapshot(inputs['protected_files'])
    inherited = read(package / 'reference/known_2340_official_execution_inputs.json', plan['known_2340_inputs_sha256'])
    need(len(inherited['protected_files']) == 2340, 'Retained original input count')
    required_maps = [
        {r['path']: r['sha256'] for r in inherited['protected_files']},
        compile_record['protected_inputs_before'], invocation['protected_before']]
    for required in required_maps:
        for path, pin in original_map(required).items():
            need(protected.get(path) == pin, 'No original protection omitted or reassigned')
    for r in inventory['modules']:
        for kind, suffix in (('source', '.lean'), ('object', '.olean')):
            p = module_path(r['module'], suffix)
            need(str(p) == str(ROOT / relative(r[kind])) and protected.get(str(p)) == r[kind + '_sha256'],
                 'Actual accepted pair belongs to full protected input map')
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
    need(len(known) == 86 and NUMERIC in known, 'Original accepted NumericClause closure is the chain base')
    for i in range(index):
        stage = plan['stages'][i]
        sd = stage_dir(i)
        certificate = read(sd / 'stage_verified.json')
        need(certificate['status'] == 'PASS_CURRENT_STAGE_COMPILE_REPLAY_AND_AUDITS' and
             certificate['index'] == i and certificate['module'] == stage['module'] and
             certificate['independent_acceptance'] == 'PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW' and
             certificate['batch_plan_sha256'] == context['plan_sha256'] and
             certificate['batch_review_sha256'] == context['execution_review_sha256'],
             'Only a completed original earlier stage may become an import')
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
        need(len(closure) == 87 + i, 'Sequential closure size')
        for path, pin in original_map(invocation['protected_before']).items():
            checked(pathlib.Path(path), pin)
        known = closure
    return known

def extend_original_scope(inherited_eighty, index):
    accepted, inventory, inputs, binding = base_dependencies()
    need(len(inherited_eighty) == 80 and set(inherited_eighty) <= set(accepted),
         'Unchanged original eighty-module source-scope derivation')
    for module, pins in inherited_eighty.items():
        exact(accepted[module], pins, 'Every ancestral source/object identity remains exact')
    expected_additions = {'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + name for name in
        ('ProfileReachLoopCut', 'ProfileCutExactness', 'ProfileFiniteCutClause',
         'ProfileCutSeparator', 'ProfileCompactTransitionSeparator', 'ProfileCompactNumericClause')}
    exact(sorted(set(accepted) - set(inherited_eighty)), sorted(expected_additions),
          'Exactly the six original accepted extensions beyond the ancestral eighty')
    return verified_predecessors(index, accepted)

def recovery_authority():
    package = RECOVERY_ROOT / 'prepared_source'
    context = read(RECOVERY_ROOT / 'execution_context.json')
    need(context['status'] == 'EXACT_REVIEWED_STAGE0_OFFICIAL_RECOVERY_CONTEXT',
         'Fresh separately reviewed recovery context')
    plan = read(package / 'plan.json', context['plan_sha256'])
    manifest = read(package / 'source_manifest.json', context['source_manifest_sha256'])
    review = read(package / 'execution_review.json', context['execution_review_sha256'])
    need(plan['schema'] == 'p196-certificate-stage0-official-recovery-hosted-plan-v1' and
         plan['status'] == 'BOUND_ORIGINAL_STAGE0_OBJECT_PENDING_ROOT_ACTIVATION',
         'Bound original compiled object, never a new compile')
    need(review['status'] == 'PASS_NUMERIC_CERTIFICATE_STAGE0_OFFICIAL_RECOVERY_SOURCE_AND_EXECUTION_BOUNDARY' and
         review['runtime_actual_binding_authorized'] is True and
         type(review['maximum_new_target_compilations']) is int and review['maximum_new_target_compilations'] == 0 and
         type(review['maximum_new_same_object_replays']) is int and review['maximum_new_same_object_replays'] == 1 and
         type(review['maximum_new_endpoint_audits']) is int and review['maximum_new_endpoint_audits'] == 3 and
         review['stage1_execution_authorized'] is False,
         'Only the uncompleted first stage-zero official proof is authorized')
    for key in ('plan_sha256', 'source_manifest_sha256', 'coordinator_sha256',
                'requirements_sha256', 'restorer_sha256', 'binding_guard_sha256',
                'official_plan_sha256', 'official_wrapper_sha256', 'helper_sha256',
                'original_context_sha256', 'strict_acceptance_sha256'):
        need(review[key] == context['bindings'][key], 'Exact fresh Root binding: ' + key)
    need(context['plan_sha256'] == review['plan_sha256'] and
         context['source_manifest_sha256'] == review['source_manifest_sha256'],
         'Fresh actual source and manifest hashes')
    need(len(manifest['files']) == len({row['path'] for row in manifest['files']}),
         'Unique immutable recovery source paths')
    for row in manifest['files']:
        checked(package / relative(row['path']), row['sha256'], row['bytes'])
    need(plan['original_source_commit'] == ORIGINAL_COMPILED_HEAD and plan['original_run_id'] == 51876317247 and
         plan['original_job_id'] == 160384986987 and plan['original_attempt'] == 1 and
         plan['original_compile_receipt_sha256'] == ORIGINAL_COMPILE_SHA and
         plan['original_object_sha256'] == ORIGINAL_OBJECT_SHA,
         'Recovery belongs to the exact original compiled stage')
    primary = read(package / 'original_evidence/strict_failure_primary.json', ORIGINAL_PRIMARY_SHA, 31510)
    need(primary['status'] == 'PASS_ROOT_STRICT_STAGE0_COMPILE_WITH_OFFICIAL_PREFLIGHT_FAILURE' and
         primary['compiler_returncode'] == 0 and primary['actual_new_target_compilations'] == 1 and
         primary['compile_protection_entries'] == 2513 and primary['official_plan_files'] == 2523 and
         primary['official_wrapper_attempts'] == 1 and primary['actual_official_helper_calls'] == 0 and
         primary['official_kernel_replays'] == primary['fresh_imported_endpoint_audits'] == 0 and
         primary['stage1_started'] is False and primary['full_kernel_acceptance'] is False,
         'Original wrapper failed before helper dispatch; no completed proof may repeat')
    actual = plan['actual_strict_acceptance']
    need(actual is not None and actual['sha256'] == plan['strict_acceptance_sha256'] ==
         '20ea3da1ed459747974d81664499a6a58a1f5368cd0419e058d312b4625c36d5',
         'Genuine Root adoption of the independently accepted original strict result')
    accepted = read(package / relative(actual['path']), actual['sha256'], actual['bytes'])
    need(accepted['schema'] == 'p196-numeric-certificate-stage0-strict-root-acceptance-v1' and
         accepted['status'] == 'STRICT_COMPILED_SAME_OBJECT_OFFICIAL_RECOVERY_PENDING' and
         accepted['source_commit'] == ORIGINAL_COMPILED_HEAD and
         accepted['run_id'] == 51876317247 and accepted['job_id'] == 160384986987 and accepted['attempt'] == 1 and
         accepted['source']['sha256'] == ORIGINAL_SOURCE_SHA and accepted['source']['bytes'] == 7699 and
         accepted['object']['sha256'] == ORIGINAL_OBJECT_SHA and accepted['object']['bytes'] == 128520 and
         accepted['accepted_import_modules'] == 86 and accepted['complete_target_closure'] == 87 and
         accepted['compile_protection_entries'] == 2513 and accepted['source_recompile_authorized'] is False and
         accepted['root_primary']['sha256'] == ORIGINAL_PRIMARY_SHA and
         accepted['independent_peer']['sha256'] == 'c2872e2f78a60352e15742014049210cfd3836dce0a84833e12b406ad4eb1df8' and
         accepted['official_wrapper_starts'] == 1 and accepted['actual_official_helper_calls'] ==
         accepted['official_kernel_replays'] == accepted['fresh_imported_endpoint_audits'] == 0 and
         accepted['stage1_started'] is False and accepted['full_kernel_acceptance'] is False,
         'Root adoption preserves the same strict object and zero completed official stages')
    peer = read(package / 'original_evidence/independent_strict_review.json',
                accepted['independent_peer']['sha256'], 15271)
    need(peer['status'] == 'PASS_NUMERIC_CERTIFICATE_CHAIN_STAGE0_ORIGINAL_STRICT_WITH_PREFLIGHT_FAILURE' and
         peer['strict_compile_accepted'] is True and peer['source_recompile_authorized'] is False and
         peer['successful_compilation_must_not_repeat'] is True and peer['source_commit'] == ORIGINAL_COMPILED_HEAD and
         peer['object']['sha256'] == ORIGINAL_OBJECT_SHA and peer['compile_receipt']['sha256'] == ORIGINAL_COMPILE_SHA and
         peer['complete_compile_protections'] == 2513 and peer['actual_official_helper_calls'] ==
         peer['official_kernel_replays'] == peer['fresh_imported_endpoint_audits'] == 0,
         'Exact original independent strict review')
    intake = plan['actual_original_context_intake']
    need(intake is not None, 'Selected original context custody must already be published')
    receipt = read(package / relative(intake['path']), intake['sha256'], intake['bytes'])
    need(receipt['schema'] == 'p196-original-stage0-context-selected-intake-v1' and
         receipt['status'] == 'PASS_EXACT_ORIGINAL_CONTEXT_ONLY_NO_PROOF_ACCEPTANCE' and
         receipt['source_commit'] == ORIGINAL_COMPILED_HEAD and receipt['run_id'] == 51876317247 and
         receipt['job_id'] == 160384986987 and receipt['attempt'] == 1 and receipt['artifact_id'] == 17884387028 and
         receipt['whole_archive_preservations'] == receipt['zip_directory_attempts'] == receipt['selected_body_openings'] == 1 and
         receipt['other_archive_body_reads'] == receipt['subject_calls'] == receipt['compiler_calls'] ==
         receipt['checker_calls'] == receipt['proof_calls'] == 0 and
         receipt['selected']['sha256'] == ORIGINAL_CONTEXT_SHA and receipt['selected']['bytes'] == 35021 and
         receipt['archive']['bytes'] == 9414092 and
         receipt['archive']['sha256'] == 'f5e27b2bfd727ee4f266b67759de1dfeefacb808b19db16249cd027e779e5ade' and
         receipt['native_or_proof_acceptance'] is False,
         'Genuine one-member original context custody; no new proof claim')
    context_peer = read(package / 'original_evidence/context_independent_review.json',
                        '3dd0c4e54f89915ddd7c58a2b3607b7ba27b56ccaeb11b663fa004434e0b29c8', 7200)
    need(context_peer['status'] == 'PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_SELECTED_CONTEXT_CUSTODY',
         'Exact independent original selected-context custody verdict')
    checked(D / 'execution_context.json', ORIGINAL_CONTEXT_SHA, 35021)
    return package, plan, context

def recovery_protection_snapshot():
    package, plan, context = recovery_authority()
    manifest = read(package / 'source_manifest.json', context['source_manifest_sha256'])
    rows = [package / relative(row['path']) for row in manifest['files']]
    rows += [package / name for name in ('source_manifest.json', 'execution_review.json', 'dispatch.json')]
    rows += [RECOVERY_ROOT / 'execution_context.json', RECOVERY_ROOT / 'active_workflow.yml']
    rows += [RECOVERY_ROOT / 'official_gate' / name for name in
             ('plan.json', 'run_first_replay.py', 'replay_owned_module.py', 'metadata_binding.json')]
    result = {}
    for path in rows:
        need(path.is_file() and not path.is_symlink(), 'Regular immutable recovery evidence')
        key = str(path.relative_to(ROOT))
        need(key not in result, 'Unique additional recovery protection')
        result[key] = sha(path)
    need(sha(RECOVERY_ROOT / 'active_workflow.yml') == plan['workflow_sha256'],
         'Actual reviewed recovery workflow retained')
    return result

def require_official_authorization(index, stage_plan, wrapper):
    current_package, current, current_context = recovery_authority()
    need(index == 0, 'Stage one is not authorized by this recovery')
    package, batch, original_context = authority()
    need(original_context['source_commit'] == ORIGINAL_COMPILED_HEAD and
         original_context['plan_sha256'] == ORIGINAL_BATCH_PLAN_SHA and
         original_context['execution_review_sha256'] == ORIGINAL_BATCH_REVIEW_SHA,
         'Old review and dispatch are immutable historical provenance only')
    original_plan = read(D / 'stages/00_ProfileCompactCertificateCompleteness/official_gate/plan.json',
                         ORIGINAL_OFFICIAL_PLAN_SHA)
    need(stage_plan['stage_index'] == 0 and stage_plan['module_count'] == 1 and
         stage_plan['endpoint_count'] == 3 and len(stage_plan['modules']) == 1,
         'One same-object stage and three fresh endpoint audits only')
    need(stage_plan['source_packet_commit'] == ORIGINAL_COMPILED_HEAD and
         stage_plan['source_packet_subdirectory'] == batch['package'] and
         stage_plan['batch_plan_sha256'] == ORIGINAL_BATCH_PLAN_SHA and
         stage_plan['batch_review_sha256'] == ORIGINAL_BATCH_REVIEW_SHA and
         stage_plan['binding_guard_sha256'] == current['binding_guard_sha256'],
         'Original mathematical-source provenance and separately reviewed recovery guard')
    for field in ('modules', 'accepted_module_pins', 'closures', 'compiler_sha256',
                  'checker_sha256', 'source_endpoint_plan_sha256', 'published_endpoint_plan_sha256'):
        exact(stage_plan[field], original_plan[field], 'Original compiled scope remains exact: ' + field)
    for path, pin in original_plan['files'].items():
        exact(stage_plan['files'].get(path), pin, 'No original official protection omitted or reassigned')
    gate = RECOVERY_ROOT / 'official_gate'
    checked(gate / 'plan.json', current['official_plan_sha256'])
    checked(wrapper, current['official_wrapper_sha256'])
    checked(gate / 'replay_owned_module.py', HELPER_SHA)
    raw = (current_package / 'run_first_replay.py.template').read_text()
    stage = batch['stages'][0]
    sd = stage_dir(0)
    values = {
        '__ACTUAL_PLAN_SHA__': sha(gate / 'plan.json'),
        '__STAGE_SOURCE_PLAN_SHA256__': sha(sd / 'harness/endpoint_plan.json'),
        '__STAGE_INVENTORY_SHA256__': sha(sd / 'harness/import_inventory.json'),
        '__STAGE_COMPILE_HARNESS_SHA256__': sha(sd / 'harness/compile_new_module.py'),
        '__BATCH_BINDING_GUARD_SHA256__': current['binding_guard_sha256']}
    for token, value in values.items():
        need(raw.count(token) >= 1, 'Exact current wrapper token role')
        raw = raw.replace(token, value)
    need(wrapper.read_text() == raw, 'Only the reviewed wrapper correction and exact metadata binding')
    inherited, inventory, inputs, binding = base_dependencies()
    exact(stage_plan['accepted_module_pins'], inherited, 'Unchanged accepted86 dependency closure')
    row = stage_plan['modules'][0]
    compile_path = ROOT / relative(row['compile_receipt'])
    need(compile_path == sd / 'compile_history' / stage['name'] / 'attempt_0001/receipt.json',
         'Original successful compile receipt remains at its historical path')
    cr = read(compile_path, ORIGINAL_COMPILE_SHA, 1111241)
    need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0 and
         cr['object_sha256'] == row['object_sha256'] == ORIGINAL_OBJECT_SHA and
         cr['source_sha256'] == stage['source_sha256'] == ORIGINAL_SOURCE_SHA and cr['object_bytes'] == 128520,
         'The genuine original object is never rebuilt')
    exact(cr['protected_inputs_before'], cr['protected_inputs_after'], 'Original2513 protections unchanged')
    need(len(cr['protected_inputs_before']) == 2513, 'Full original strict protection map')
    for path, pin in original_map(cr['protected_inputs_before']).items():
        rel = str(pathlib.Path(path).relative_to(ROOT))
        need(stage_plan['files'].get(rel, {}).get('sha256') == pin, 'Every original strict protection retained')
    return True

