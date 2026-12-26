#!/usr/bin/env python3
"""Replay one newly compiled anchored-reachable module exactly once, then audit it."""
import argparse, hashlib, importlib.util, json, os, pathlib, re, sys
ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_compact_native_witness/compile_repair_0001'
A = ROOT / 'anchored_successor_normalization'
G = D / 'official_gate'
B = A / 'native/lean'
T = A / 'toolchain/lean-4.19.0-linux'
C = A / 'toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = 'db59e4b851b78e6c82568d8ba592274430797a0b246ea227e590cc2e48ddca22'
SOURCE_PLAN_SHA = '763448b646e657c41a57c6f9484752864c03e03e9c0ec6de3864def582226ccd'
INVENTORY_SHA = '9df58ba89ab1acebc3c1ff68bde5739ea4dab6772479948c6624ef10703fe2ce'
ACCEPTED_REPORT_SHA = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
COMPILE_HARNESS_SHA = 'b232e7901565da91186f8f43494a391703ebbcd9c377d79d9ad4ffa73e5f8781'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
def need(value, message):
    if not value: raise RuntimeError(message)
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def write(p, value):
    p.parent.mkdir(parents=True, exist_ok=True)
    temp = p.with_name(p.name + '.tmp')
    with temp.open('w') as f:
        json.dump(value, f, indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
    os.replace(temp, p)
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

def accepted_primary_view(group, original, acceptance, contract):
    """Normalize only the two pinned original report schemas without rewriting them."""
    need(original['schema'] == contract['primary_schema'] and
         original['status'] == contract['primary_status'] and
         type(original['modules']) is list and len(original['modules']) == 1,
         'Exact accepted primary schema and original target')
    primary = dict(original)
    row = dict(original['modules'][0])
    if group == 'image':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE' and
             original['plan_sha256'] == acceptance['official_plan_sha256'] and
             original['wrapper_sha256'] == acceptance['wrapper_sha256'],
             'Genuine Image full acceptance with its original top-level plan and wrapper')
    else:
        need(group == 'compact' and original['status'] == row['status'] == 'FULL_KERNEL_PASS' and
             original['full_kernel_acceptance'] is True and original['source_recompile'] is False and
             original['incomplete_official_modules'] == [] and
             acceptance['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Compact full acceptance after its preserved wrapper-only failure')
        need(type(original['complete_recovery_protected_key_count']) is int and
             original['complete_recovery_protected_key_count'] ==
             len(original['complete_recovery_protected_inputs']) == acceptance['recovery_protected_paths'] and
             original['original_official_protected_key_count'] ==
             len(original['protected_inputs']) == acceptance['original_official_protection_entries'],
             'Complete original Compact recovery and official protection maps')
        primary.update(status='PASS',
                       accepted_dependency_modules=original['accepted_import_module_count'],
                       accepted_dependency_compiles=original['old_import_compiles'],
                       accepted_dependency_replays=original['old_proof_replays'],
                       source_recompiles_during_official_gate=0, incomplete_modules=0,
                       protected_file_count=original['original_official_protected_key_count'],
                       plan_sha256=acceptance['original_plan_sha256'],
                       wrapper_sha256=acceptance['recovery_wrapper_sha256'],
                       additional_protected_inputs=original['complete_recovery_protected_inputs'])
        row['endpoints'] = [row['namespace'] + '.' + name for name in row['endpoints']]
        row['invocation_receipt_sha256'] = row['official_invocation_sha256']
    primary['modules'] = [row]
    return primary

def source_scope(plan):
    pp = D / 'harness/endpoint_plan.json'
    ip = D / 'harness/import_inventory.json'
    old = ROOT / 'anchored_reachable_normalization/verification.json'
    anchored = A / 'verification.json'
    bridge = ROOT / 'anchored_reachable_constructor/verification.json'
    tail = ROOT / 'inactive_tail_canonicalization/verification.json'
    restoration = ROOT / 'inactive_tail_canonicalization/native_witness/import_recovery/accepted_imports_restoration.json'
    native_report = ROOT / 'inactive_tail_canonicalization/native_witness/verification.json'
    additional_restoration = ROOT / 'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json'
    profile_report = ROOT / 'inactive_tail_concrete_witness/verification.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(old) == ACCEPTED_REPORT_SHA and
         sha(anchored) == 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa' and
         sha(bridge) == 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713' and
         sha(tail) == 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0' and
         sha(restoration) == '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b' and
         sha(native_report) == '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38' and
         sha(additional_restoration) == '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677' and
         sha(profile_report) == 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee',
         'Exact new plan and separate accepted3/7,4/16,1/3,1/14 reports')
    source, inventory = json.loads(pp.read_bytes()), json.loads(ip.read_bytes())
    accepted, prior = json.loads(old.read_bytes()), json.loads(anchored.read_bytes())
    joint = json.loads(bridge.read_bytes())
    inactive, recovery = json.loads(tail.read_bytes()), json.loads(restoration.read_bytes())
    native, extra = json.loads(native_report.read_bytes()), json.loads(additional_restoration.read_bytes())
    profile = json.loads(profile_report.read_bytes())
    need(profile['status'] == 'PASS' and profile['module_count'] == profile['fresh_kernel_replays'] == 1
         and profile['fresh_endpoint_audits'] == 9 and profile['incomplete_modules'] == 0,
         'Prior ProfileWitness1/9 acceptance')
    need(accepted['status'] == 'PASS' and accepted['module_count'] ==
         accepted['fresh_kernel_replays'] == 3 and accepted['fresh_endpoint_audits'] == 7 and
         accepted['incomplete_modules'] == 0, 'Prior reachable3/7 acceptance')
    need(prior['status'] == 'PASS' and prior['module_count'] ==
         prior['fresh_kernel_replays'] == 4 and prior['fresh_endpoint_audits'] == 16 and
         prior['incomplete_modules'] == 0, 'Prior anchored4/16 acceptance')
    need(joint['status'] == 'PASS' and joint['module_count'] ==
         joint['fresh_kernel_replays'] == 1 and joint['fresh_endpoint_audits'] == 3 and
         joint['incomplete_modules'] == 0, 'Prior joint Bridge1/3 acceptance')
    need(inactive['status'] == 'PASS' and inactive['module_count'] ==
         inactive['fresh_kernel_replays'] == 1 and inactive['fresh_endpoint_audits'] == 14 and
         inactive['incomplete_modules'] == 0, 'Prior InactiveTail1/14 acceptance')
    need(native['status'] == 'PASS' and native['module_count'] == native['fresh_kernel_replays'] == 1
         and native['fresh_endpoint_audits'] == 5 and native['incomplete_modules'] == 0,
         'Prior NativeWitness1/5 acceptance')
    need(plan['source_packet_commit'] == 'd01cb3cc30b27664bd79c54db104a5d210cd3f5c' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_compact_native_witness_41ada/hosted_compile_repair_0001' and
         plan['source_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['published_endpoint_plan_sha256'] == '763448b646e657c41a57c6f9484752864c03e03e9c0ec6de3864def582226ccd' and
         sha(pp) == plan['published_endpoint_plan_sha256'] and
         plan['module_count'] == 1 and plan['endpoint_count'] == 1 and
         len(plan['modules']) == 1, 'Sole new ProfileCompactNativeWitness scope')
    row = plan['modules'][0]
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness'
    need(row['name'] == 'ProfileCompactNativeWitness' and row['module'] == module and
         source['module'] == module and source['module_count'] == 1 and
         source['endpoint_count'] == 1 and
         row['namespace'] == source['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness' and
         row['endpoints'] == source['endpoints'] and
         row['source_sha256'] == source['source_sha256'] ==
         '23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA, 'Exact new ProfileCompactNativeWitness source')
    need(inventory['schema'] == 'p196-profile-compact-native-witness-accepted-import-inventory-v1' and
         inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['prospective_total_module_closure'] == 91 and inventory['accepted_dependency_modules'] == 90 and
         inventory['direct_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Source inventory scope')
    inherited = dict(accepted['accepted_module_pins'])
    for record in accepted['modules'] + prior['modules']:
        identity = {'source': record['source_sha256'], 'object': record['object_sha256']}
        need(record['module'] not in inherited or inherited[record['module']] == identity,
             'Conflicting accepted source/object')
        inherited[record['module']] = identity
    need(len(inherited) == 49 and inherited == joint['accepted_module_pins'],
         'Exact inherited49 matching accepted Bridge report')
    for record in joint['modules']:
        need(record['module'] not in inherited, 'Bridge is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 50 and inherited == inactive['accepted_module_pins'],
         'Exact prior50 matching accepted InactiveTail report')
    for record in inactive['modules']:
        need(record['module'] not in inherited, 'InactiveTail is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 51, 'Existing accepted51 before exact import restoration')
    need(recovery['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         recovery['module_count'] == len(set(recovery['modules'])) == 15 and
         recovery['source_compilations'] == recovery['official_replays'] ==
         recovery['accepted_proof_replays'] == recovery['ledger_writes'] == 0 and
         recovery['prior_protected_inputs_before'] == recovery['prior_protected_inputs_after'] and
         recovery['prior_protected_inputs_unchanged'] is True and
         recovery['historical_traces_or_acceptance_keys_reassigned'] is False,
         'Genuine prior imported objects without new acceptance or replay')
    restored = {}
    need(len(recovery['protected_files']) == 30, 'Exactly fifteen original source/object pairs')
    for entry in recovery['protected_files']:
        need(entry['module'] in recovery['modules'] and entry['kind'] in {'source','object'},
             'Restored input scope')
        identity = restored.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate restored input')
        identity[entry['kind']] = entry['sha256']
    need(set(restored) == set(recovery['modules']), 'Complete restored set')
    for module_name, identity in restored.items():
        need(set(identity) == {'source','object'} and module_name not in inherited,
             'Exact disjoint restored pair')
        inherited[module_name] = identity
    need(len(inherited) == 66 and inherited == native['accepted_module_pins'],
         'Exact accepted66 before the NativeWitness target')
    for record in native['modules']:
        need(record['module'] not in inherited, 'NativeWitness is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 67, 'Exact accepted67 before nine restored imports')
    need(extra['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         extra['module_count'] == len(set(extra['modules'])) == 9 and
         extra['complete_dependency_count'] == 76 and extra['complete_closure_count'] == 77 and
         extra['source_compilations'] == extra['official_replays'] == extra['finite_table_rechecks'] ==
         extra['solver_queries'] == extra['ledger_writes'] == 0 and
         extra['prior_protected_inputs_before'] == extra['prior_protected_inputs_after'] and
         extra['prior_protected_inputs_unchanged'] is True and
         len(extra['prior_protected_inputs_before']) == 182 and
         extra['historical_keys_or_traces_reassigned'] is False,
         'Exact nine accepted imports with original182 expectations preserved')
    newly_restored = {}
    need(len(extra['protected_files']) == 18, 'Exactly nine additional pairs')
    for entry in extra['protected_files']:
        need(entry['module'] in extra['modules'] and entry['kind'] in {'source','object'},
             'Additional restored input scope')
        identity = newly_restored.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate additional input')
        identity[entry['kind']] = entry['sha256']
    need(set(newly_restored) == set(extra['modules']), 'Complete additional set')
    for module_name, identity in newly_restored.items():
        need(set(identity) == {'source','object'} and module_name not in inherited,
             'Exact disjoint additional pair')
        inherited[module_name] = identity
    need(len(inherited) == 76 and inherited == extra['accepted_dependency_identities'] ==
         profile['accepted_module_pins'], 'Exact accepted76 before ProfileWitness')
    for record in profile['modules']:
        need(record['module'] not in inherited, 'ProfileWitness is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    reverse_report = ROOT / 'collector_reverse_correspondence/verification.json'
    need(sha(reverse_report) == '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b',
         'Exact accepted Reverse1/4 primary report')
    reverse = json.loads(reverse_report.read_bytes())
    need(reverse['status'] == 'PASS' and reverse['module_count'] == reverse['fresh_kernel_replays'] == 1
         and reverse['fresh_endpoint_audits'] == 4 and reverse['incomplete_modules'] == 0
         and reverse['compiler_sha256'] == plan['compiler_sha256']
         and reverse['checker_sha256'] == plan['checker_sha256'], 'Actual separate Reverse1/4 acceptance')
    need(len(inherited) == 77 and inherited == reverse['accepted_module_pins'],
         'Exact accepted77 preserved by Reverse1/4')
    for record in reverse['modules']:
        need(record['module'] not in inherited, 'Reverse target is a separate accepted dependency')
        inherited[record['module']] = {'source':record['source_sha256'],'object':record['object_sha256']}
    rc_report = ROOT / 'profile_rc_least_witness/verification.json'
    need(sha(rc_report) == '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e',
         'Exact accepted RcLeastWitness1/8 primary report')
    rc = json.loads(rc_report.read_bytes())
    need(rc['status'] == 'PASS' and rc['module_count'] == rc['fresh_kernel_replays'] == 1
         and rc['fresh_endpoint_audits'] == 8 and rc['incomplete_modules'] == 0
         and rc['compiler_sha256'] == plan['compiler_sha256']
         and rc['checker_sha256'] == plan['checker_sha256'], 'Actual separate RcLeastWitness1/8 acceptance')
    need(len(inherited) == 78 and inherited == rc['accepted_module_pins'],
         'Exact accepted78 preserved by RcLeastWitness1/8')
    for record in rc['modules']:
        need(record['module'] not in inherited, 'RcLeastWitness is a separate accepted dependency')
        inherited[record['module']] = {'source':record['source_sha256'],'object':record['object_sha256']}
    need(len(inherited) == 79, 'Exact accepted79 ancestor identities remain unchanged')
    ancestor_pairs = dict(inherited)
    contracts_path = G / 'accepted_dependency_contracts.json'
    need(sha(contracts_path) == '2fdc646e09e73ebc13b5e9c39189ddd2e1cffe246d15ee7184e0eda9803033c3',
         'Exact Image and Compact original acceptance contracts')
    contracts = json.loads(contracts_path.read_bytes())
    need(contracts['status'] == 'BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE' and
         contracts['module'] == module and contracts['source_sha256'] == row['source_sha256'] and
         contracts['dependency_count'] == 90 and contracts['target_closure'] == 91 and
         set(contracts['groups']) == {'image', 'compact'},
         'Only the two genuinely accepted direct parents')
    closures = {}
    for group in ('image', 'compact'):
        contract = contracts['groups'][group]
        primary_path = D / 'actual_dependency_evidence' / group / 'primary.json'
        review_path = D / 'actual_dependency_evidence' / group / 'independent_review.json'
        need(sha(primary_path) == contract['primary_sha256'] and
             sha(review_path) == contract['independent_review_sha256'],
             'Exact original parent primary and independent full acceptance')
        original = json.loads(primary_path.read_bytes())
        acceptance = json.loads(review_path.read_bytes())
        report = accepted_primary_view(group, original, acceptance, contract)
        need(report['status'] == 'PASS' and
             report['module_count'] == report['fresh_kernel_replays'] == 1 and
             report['fresh_endpoint_audits'] == len(contract['endpoints']) and
             report['incomplete_modules'] == report['accepted_dependency_compiles'] ==
             report['accepted_dependency_replays'] == report['source_recompiles_during_official_gate'] == 0 and
             report['compiler_sha256'] == plan['compiler_sha256'] and
             report['checker_sha256'] == plan['checker_sha256'] and
             report['plan_sha256'] == contract['plan_sha256'] and
             report['wrapper_sha256'] == contract['wrapper_sha256'] and
             len(report['accepted_module_pins']) == contract['accepted_dependencies'] ==
             (83 if group == 'image' else 84) and len(report['modules']) == 1,
             'Original separate Image1/4 and Compact1/2 acceptance retains every import')
        parent_pairs = report['accepted_module_pins']
        need(all(parent_pairs.get(name) == pins for name, pins in ancestor_pairs.items()),
             'All seventy-nine historical ancestor identities are preserved')
        record = report['modules'][0]
        dependency_module = contract['module']
        need(record['module'] == dependency_module and dependency_module not in parent_pairs and
             record['endpoints'] == contract['endpoints'] and
             record['source_sha256'] == contract['source_sha256'] and
             record['object_sha256'] == contract['object_sha256'] and
             record['object_bytes'] == contract['object_bytes'] and
             record['compile_receipt_sha256'] == contract['compile_receipt_sha256'],
             'Each accepted direct parent contributes its original source/object pair')
        dependency_rows = [entry for entry in inventory['modules']
                           if entry['module'] == dependency_module]
        need(len(dependency_rows) == 1, 'Exactly one imported direct-parent inventory row')
        dependency_identity = dependency_rows[0]
        need(dependency_identity['source_sha256'] == contract['source_sha256'] and
             dependency_identity['source_bytes'] == contract['source_bytes'] and
             dependency_identity['object_sha256'] == contract['object_sha256'] and
             dependency_identity['object_bytes'] == contract['object_bytes'],
             'Original imported source and object sizes from the pinned inventory')
        if group == 'compact':
            need(record['source_bytes'] == contract['source_bytes'],
                 'Compact original primary also records its source size')
        closure = dict(parent_pairs)
        closure[dependency_module] = {
            'source': record['source_sha256'], 'object': record['object_sha256']}
        closures[group] = closure
    need(len(closures['image']) == 84 and len(closures['compact']) == 85 and
         set(closures['image']).intersection(closures['compact']) == set(ancestor_pairs),
         'Exact Image84 and Compact85 closures with the same79 ancestors')
    inherited = {}
    for closure in closures.values():
        for name, identity in closure.items():
            need(name not in inherited or inherited[name] == identity,
                 'Every shared source/object identity is identical')
            inherited[name] = identity
    need(len(inherited) == 90 and inherited == plan['accepted_module_pins'],
         'Exact accepted90 source/object union')
    original_inputs_path = D / 'harness/execution_inputs.json'
    need(sha(original_inputs_path) == '84c0fd3835ced521cd94032cf477b5bc0ec543e420c8237a6ff936016b886465',
         'Exact unchanged first-compile input boundary')
    original_inputs = json.loads(original_inputs_path.read_bytes())
    need(original_inputs['schema'] == 'p196-profile-compact-native-witness-execution-inputs-v1' and
         original_inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and
         original_inputs['module'] == module and original_inputs['source_sha256'] == row['source_sha256'] and
         original_inputs['dependency_count'] == 90 and original_inputs['complete_closure_count'] == 91 and
         original_inputs['import_inventory_sha256'] == INVENTORY_SHA and
         original_inputs['old_import_compiles'] == original_inputs['old_import_replays'] == 0 and
         original_inputs['new_target_compile_executed'] is False and
         type(original_inputs['protected_files']) is list and len(original_inputs['protected_files']) == 2849,
         'All original first-compile inputs retained without a new compiler call')
    seen_input_paths = set()
    for pin in original_inputs['protected_files']:
        path = pathlib.Path(pin['path'])
        need(path.is_absolute() and path.is_relative_to(ROOT) and
             '..' not in path.parts and str(path) not in seen_input_paths,
             'Canonical unique original protection path')
        seen_input_paths.add(str(path))
        frozen = plan['files'].get(str(path.relative_to(ROOT)))
        need(type(frozen) is dict and frozen['sha256'] == pin['sha256'] and
             frozen['bytes'] == pin['bytes'],
             'Every original compile input remains an exact strict-plan protection')
    protected_files = []
    need({entry['module'] for entry in inventory['modules']} == set(inherited),
         'All and only accepted imports in inventory')
    for entry in inventory['modules']:
        identity = {'source': entry['source_sha256'], 'object': entry['object_sha256']}
        need(inherited[entry['module']] == identity, 'Inventory accepted identity')
        protected_files += [
            {'path': str(ROOT / entry['source']), 'sha256': entry['source_sha256'], 'bytes': entry['source_bytes']},
            {'path': str(ROOT / entry['object']), 'sha256': entry['object_sha256'], 'bytes': entry['object_bytes']}]
    need(len(protected_files) == 180, 'Complete accepted input files')
    return {'protected_existing_files': protected_files}
def protected(plan):
    out = {}
    for path, pin in plan['files'].items():
        p = ROOT / path
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Evidence pin: ' + path)
        out[path] = pin['sha256']
    rest = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    need(rest['status'] == 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS' and rest['module_count'] == 42, 'Import restoration scope')
    need(rest['compile_calls'] == rest['kernel_replays'] == rest['ledger_writes'] == 0, 'Restoration must not infer new acceptance')
    for row in rest['protected_files']:
        p = pathlib.Path(row['path'])
        need(p.is_file() and sha(p) == row['sha256'] and p.stat().st_size == row['bytes'], 'Changed accepted import: ' + str(p))
        out[str(p.relative_to(ROOT))] = row['sha256']
    inventory = source_scope(plan)
    for pin in inventory['protected_existing_files']:
        p = ROOT / pin['path']
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Changed protected existing input')
        out[pin['path']] = pin['sha256']
    for row in plan['modules']:
        sp, op = ROOT / row['source'], ROOT / row['object']
        need(sha(sp) == row['source_sha256'], 'Changed owned source')
        need(op.is_file() and not op.is_symlink() and sha(op) == row['object_sha256'], 'Changed or undiscoverable owned object')
        need(op.stat().st_size == row['object_bytes'] >= 64 and op.open('rb').read(5) == b'olean', 'Invalid owned object')
        cp, log, snap = ROOT / row['compile_receipt'], ROOT / row['compile_log'], ROOT / row['source_snapshot']
        need(sha(cp) == row['compile_receipt_sha256'] and sha(log) == row['compile_log_sha256'], 'Changed original compile evidence')
        cr = json.loads(cp.read_bytes())
        need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0, 'No successful compile')
        need(cr['module'] == row['module'] and cr['source_sha256'] == row['source_sha256'] == sha(snap), 'Compile source binding')
        need(cr['object_sha256'] == row['object_sha256'] and cr['object_bytes'] == row['object_bytes'], 'Compile object binding')
        need(cr['harness_sha256'] == row['compile_harness_sha256'] and cr['compiler_sha256'] == plan['compiler_sha256'], 'Compile tool binding')
        need(cr['compiler_log_sha256'] == sha(log) and cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before'] == cr['protected_inputs_after'], 'Compile protection evidence')
        need(cr['official_replay'] is False and cr['old_import_build'] is False and cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] <= 1200, 'Compile scope/limits')
        for p in [sp, op, cp, log, snap]: out[str(p.relative_to(ROOT))] = sha(p)
    need(sha(T / 'bin/lean') == plan['compiler_sha256'] and sha(C) == plan['checker_sha256'], 'Runtime identity')
    out[str((T/'bin/lean').relative_to(ROOT))] = plan['compiler_sha256']
    out[str(C.relative_to(ROOT))] = plan['checker_sha256']
    return out

def main():
    need(re.fullmatch(r'[0-9a-f]{64}', PLAN_SHA) is not None, 'Actual successful ProfileCompactNativeWitness compile receipt must be frozen first')
    ap = argparse.ArgumentParser(); ap.add_argument('name', choices=['ProfileCompactNativeWitness']); args = ap.parse_args()
    pp = G / 'plan.json'; hp = G / 'replay_owned_module.py'
    need(sha(pp) == PLAN_SHA and sha(hp) == HELPER_SHA, 'Frozen plan/helper')
    plan = json.loads(pp.read_bytes())
    need(plan['module_count'] == 1 and plan['endpoint_count'] == 1 and len(plan['modules']) == 1, 'Owned scope')
    row = next(r for r in plan['modules'] if r['name'] == args.name)
    review = json.loads((G / 'independent_replay_review.json').read_bytes())
    need(review['status'] == 'PASS_PROFILE_COMPACT_NATIVE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256'] == PLAN_SHA and review['wrapper_sha256'] == sha(pathlib.Path(__file__)) and review['helper_sha256'] == HELPER_SHA, 'Independent execution-boundary review')
    before = protected(plan)
    history = G / 'transport_kernel_verification' / args.name
    need(not list(history.glob('attempt_*')), 'Prior attempt exists; preserve its stages and review any recovery separately')
    repair = pathlib.Path('/tmp/p196_41ada_runtime_io_repair')
    need(not repair.exists() or (repair.is_dir() and not any(repair.iterdir())), 'Unpinned shared-library repair directory')
    os.environ['LEAN_SYSROOT'] = str(T)
    spec = importlib.util.spec_from_file_location('anchored_reachable_first_official_helper', hp)
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C
    helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'
    helper.TARGETS = {args.name: ('AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness', row['endpoints'], row['source_sha256'], row['object_sha256'])}
    expected_closure = helper.closure(row['module'])
    allowed = {r['module']: {'source':r['source_sha256'],'object':r['object_sha256']} for r in plan['modules']}
    allowed.update(plan['accepted_module_pins'])
    restoration = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    for pins in restoration['modules']:
        objects = [p for p in pins['files'] if p['path'].endswith('.olean')]
        need(len(objects) == 1, 'One exact object per accepted import')
        allowed[pins['module']] = {'source':pins['source_sha256'],'object':objects[0]['sha256']}
    need(all(allowed.get(m) == pins for m,pins in expected_closure.items()), 'Exact transitive source/object closure')
    need(expected_closure == plan['closures'][args.name], 'Frozen complete target closure')
    invocation = G / 'invocations' / (args.name + '.json')
    need(not invocation.exists(), 'Prior wrapper invocation exists')
    base = {'schema':'p196-profile-compact-native-witness-first-replay-invocation-v1','status':'RUNNING','module':row['module'],'plan_sha256':PLAN_SHA,'wrapper_sha256':sha(pathlib.Path(__file__)),'helper_sha256':HELPER_SHA,'LEAN_SYSROOT':str(T),'expected_closure':expected_closure,'protected_before':before,'source_recompile':False,'accepted_import_replays':0}
    write(invocation, base)
    sys.argv = [str(hp), args.name]
    try:
        helper.main()
        rp = history / 'attempt_0001/receipt.json'; rec = json.loads(rp.read_bytes())
        eps = [row['namespace'] + '.' + e for e in row['endpoints']]
        need(rec['status'] == 'PASS' and rec['module'] == row['module'] and rec['before'] == rec['after'] == expected_closure, 'Complete same-object replay')
        need(rec['endpoints'] == eps and rec['source_recompile'] is False and rec['address_space_limit_bytes'] == 8*1024**3 and rec['timeout_per_step'] == 1200, 'Official scope/limits')
        steps = rec['steps']; need([s['stage'] for s in steps] == ['official_kernel_replay','imported_axiom_audit'] and all(s['returncode'] == 0 for s in steps), 'Both fresh stages completed')
        for step in steps: need(sha(rp.parent / (step['stage'] + '.log')) == step['log_sha256'], 'Original stage log binding')
        need((rp.parent/'official_kernel_replay.log').read_text().strip() == 'replaying ' + row['module'], 'Exact replay target')
        audit_text = 'import ' + row['module'] + '\n' + '\n'.join('#print axioms ' + e for e in eps) + '\n'
        need((rp.parent/'AxiomAudit.lean').read_text() == audit_text, 'Fresh audit query bytes')
        axioms = _audit((rp.parent/'imported_axiom_audit.log').read_bytes(), eps)
        after = protected(plan); need(after == before, 'Protected input changed')
        base.update(status='PASS',official_receipt=str(rp.relative_to(ROOT)),official_receipt_sha256=sha(rp),ordered_axiom_audit=axioms,protected_after=after,official_replays=1,fresh_endpoint_audits=len(eps))
        write(invocation, base)
        print(json.dumps({'status':'PASS','module':row['module'],'receipt':str(invocation),'receipt_sha256':sha(invocation),'official_replays':1,'fresh_endpoint_audits':len(eps)}))
    except BaseException as exc:
        base.update(status='INCOMPLETE_OR_FAILED',error_type=type(exc).__name__,error=str(exc))
        try: base['protected_after'] = protected(plan)
        except BaseException as check_exc: base['protection_error'] = str(check_exc)
        write(invocation, base)
        raise
if __name__ == '__main__': main()
