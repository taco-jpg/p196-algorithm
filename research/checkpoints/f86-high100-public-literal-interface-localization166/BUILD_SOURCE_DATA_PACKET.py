#!/usr/bin/env python3
"""Source/data inspection only. This program never invokes Lean or a verifier."""
from pathlib import Path
from decimal import Decimal
import hashlib
import json
import re
import shutil

BASE = Path('/workspace/scratch/uniform-high100-literal-interface-localization-0001')
OUT = BASE / 'packet'
PARENT = Path('/workspace/scratch/uniform-original17-shared-types-native-preparation-0001')
FIRST = Path('/workspace/scratch/uniform-original17-high100-first-native-preparation-0001')
SECOND = Path('/workspace/scratch/uniform-high100-audit-only-continuation-0001')
SECOND_SAVED = Path('/workspace/scratch/uniform-original17-same-witness-five-rows49-source-0001/packet/history/high100_second_audit')
FACTOR = Path('/workspace/scratch/uniform-high100-literal-factoring-proposal-0001/packet')
SOURCE_PACKET = Path('/workspace/scratch/uniform-original17-same-witness-high100-source-0001/packet')
PARENT_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport'
HIGH_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support'
PUBLICATION_ROOT = 'research/checkpoints/f86-high100-public-literal-interface-localization166'
PRIOR = Decimal('1177.128410577997596')
REMAINING = Decimal('22.871589422002404')

def fp_bytes(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'mode': '100644'}

def fp(text):
    return fp_bytes(text.encode('utf-8'))

def write(name, obj):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    s = obj if isinstance(obj, str) else json.dumps(obj, ensure_ascii=False, indent=2) + '\n'
    p.write_text(s, encoding='utf-8')
    return fp(s)

checks = []
def check(name, passed, observed=None):
    checks.append({'id': name, 'pass': bool(passed), 'observed': observed})

references = {}
def copy_reference(name, source):
    p = Path(source)
    body = p.read_bytes()
    target = OUT / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(body)
    references[name] = {'local_source': str(p), 'binding': fp_bytes(body)}
    return body.decode('utf-8')

parent_core = copy_reference('reference/parent/Original17CheckedExitWitnessPorts.lean', PARENT / 'source/Original17CheckedExitWitnessPorts.lean')
parent_witness_audit = copy_reference('reference/parent/Original17CheckedExitWitnessPortsLiteralBridge.lean', PARENT / 'source/Original17CheckedExitWitnessPortsLiteralBridge.lean')
parent_consumer = copy_reference('reference/parent/UpperFourSixRowsSupport.lean', PARENT / ('source/' + PARENT_MODULE.replace('.', '/') + '.lean'))
parent_audit = copy_reference('reference/parent/FullTypeAudit.lean', PARENT / 'source/FullTypeAudit.lean')
parent_receipt = json.loads(copy_reference('reference/parent/LEAN_VERIFICATION.json', PARENT / 'LEAN_VERIFICATION.json'))
for name in ['03_core_literal_audit.log', '06_original_literal_audit.log']:
    copy_reference('reference/parent/' + name, PARENT / name)
high_source = copy_reference('reference/high100/High100Support.lean', FIRST / ('source/' + HIGH_MODULE.replace('.', '/') + '.lean'))
high_audit = copy_reference('reference/high100/FullTypeAuditOriginal.lean', FIRST / 'source/FullTypeAudit.lean')
factored = copy_reference('reference/high100/FullTypeAuditFactored.lean', FACTOR / 'FullTypeAuditFactored.lean')
copy_reference('reference/high100/AUDIT_FACTORING_DELTA.json', FACTOR / 'AUDIT_FACTORING_DELTA.json')
copy_reference('reference/high100/CURRENT_SOURCE_AUTHORITY.json', SOURCE_PACKET / 'CURRENT_SOURCE_AUTHORITY.json')
copy_reference('reference/high100/LITERAL_PARENT_REUSE.json', SOURCE_PACKET / 'LITERAL_PARENT_REUSE.json')
input_map = json.loads(copy_reference('reference/current/INPUT_BINDINGS.json', SECOND / 'INPUT_BINDINGS.json'))
first_receipt = json.loads(copy_reference('history/first/LEAN_VERIFICATION.json', FIRST / 'LEAN_VERIFICATION.json'))
copy_reference('history/first/PRIOR_ATTEMPT_HISTORY.json', FIRST / 'PRIOR_ATTEMPT_HISTORY.json')
for name in ['01_compile.log', '02_replay.log', '03_literal_audit.log']:
    copy_reference('history/first/' + name, FIRST / name)
for name in ['LEAN_VERIFICATION.json', 'ROOT_CLOSED_REVIEW.json', 'EXEC_RECEIPTS.json', 'PRIOR_ATTEMPT_HISTORY.json', 'CURRENT_GENUINE_REVIEW.json']:
    copy_reference('history/second/' + name, SECOND_SAVED / name)
copy_reference('history/second/04_factored_literal_audit.log', SECOND / '04_factored_literal_audit.log')
second_receipt = json.loads((OUT / 'history/second/LEAN_VERIFICATION.json').read_text())

expected_sources = {
    'reference/parent/Original17CheckedExitWitnessPorts.lean': (149590, 'f8253d133e2bc27152aeab868cc1514b1eda973c7acd70313172aeb447344bf5'),
    'reference/parent/Original17CheckedExitWitnessPortsLiteralBridge.lean': (150894, '3e546c0d16b897aab576654fb9b26dd7c2040e7efdfe6918bb8bb6dca58d2e98'),
    'reference/parent/UpperFourSixRowsSupport.lean': (81757, '1d08a9b8d2bd819a9acc88e58c6ccb09d32d53dbcb2d1d74b352b9e9892bf1c6'),
    'reference/parent/FullTypeAudit.lean': (189396, '43508e992b6236125e23b5c91f6de82ff26a406afd97286aaf6ad7913afdae77'),
    'reference/high100/High100Support.lean': (31574, '77f57086c1df762529e498ca1814f7516fbaaa970935ff48f48ef1ee71995c9e'),
    'reference/high100/FullTypeAuditOriginal.lean': (209100, 'f051e22ac4fb335edcfdad588bf0d5346ec2afb100d6cf4adc303a9a2cd7275c'),
    'reference/high100/FullTypeAuditFactored.lean': (210018, '67c79893e078b2b4419035f116e7d9377bb604ef27f3f0c123a321b519a73aa2'),
}
for name, (size, digest) in expected_sources.items():
    b = references[name]['binding']
    check('exact_source:' + name, b['bytes'] == size and b['sha256'] == digest, b)

decl_re = re.compile(r'^(?:(private) )?(abbrev|def|theorem|example)\b(?: ([A-Za-z0-9_]+))?', re.M)
boundary_re = re.compile(r'^(?:(?:private )?(?:abbrev|def|theorem|example)\b|#print axioms\b|end\b)', re.M)
def declarations(text):
    boundaries = list(boundary_re.finditer(text))
    result = []
    for i, m in enumerate(boundaries):
        header = decl_re.match(text, m.start())
        if not header:
            continue
        stop = boundaries[i + 1].start() if i + 1 < len(boundaries) else len(text)
        raw = text[m.start():stop]
        # Boundary separators are separately preserved in the whole source.
        body = raw.rstrip('\n')
        result.append({'private': bool(header.group(1)), 'kind': header.group(2),
                       'name': header.group(3) or '<anonymous example>',
                       'line': text.count('\n', 0, m.start()) + 1,
                       'start_character': m.start(), 'end_character': m.start() + len(body),
                       'body': body, 'binding': fp(body)})
    return result

def named(text, name):
    found = [d for d in declarations(text) if d['name'] == name]
    assert len(found) == 1, (name, len(found))
    return found[0]

def inventory(text):
    return [{k: v for k, v in d.items() if k != 'body'} for d in declarations(text)]

core_public = [d for d in declarations(parent_core) if not d['private']]
consumer_public = [d for d in declarations(parent_consumer) if not d['private']]
check('core_public_literal_bridge_absent', not any('literal' in d['name'].lower() or d['name'].endswith('_iff') for d in core_public))
check('consumer_public_literal_bridge_absent', not any('literal' in d['name'].lower() or d['name'].endswith('_iff') for d in consumer_public))
check('parent_six_stages_success', parent_receipt['status'] == 'PASS_BOTH_COMPONENTS_SIX_STAGES' and len(parent_receipt['stages']) == 6 and all(s['returncode'] == 0 for s in parent_receipt['stages']))
audit_stages = [s for s in parent_receipt['stages'] if s['stage'] == 'literal_audit']
check('both_parent_audit_commands_have_no_output_object', len(audit_stages) == 2 and all('-o' not in s['command'] for s in audit_stages), [s['command'] for s in audit_stages])
check('only_two_parent_generated_objects', set(parent_receipt['generated_objects']) == {'Original17CheckedExitWitnessPorts', PARENT_MODULE})
module_names = [r['module'] for r in input_map['objects']]
check('current_235_input_modules', len(module_names) == len(set(module_names)) == 235)
check('both_parent_objects_are_current_inputs', all(n in module_names for n in parent_receipt['generated_objects']))
missing_modules = ['Original17CheckedExitWitnessPortsLiteralBridge', 'FullTypeAudit']
check('audit_carrier_modules_absent_from_current_map', all(n not in module_names for n in missing_modules), missing_modules)

physical_objects = []
for module, expected in parent_receipt['generated_objects'].items():
    rows = [r for r in input_map['objects'] if r['module'] == module]
    assert len(rows) == 1
    row = rows[0]
    actual = fp_bytes(Path(row['path']).read_bytes())
    check('parent_object_physical_binding:' + module, actual == expected == row['binding'])
    physical_objects.append({'module': module, 'path': row['path'], 'binding': actual, 'role': 'existing checked parent object, read only'})
target = input_map['preexisting_objects'][HIGH_MODULE]
target_actual = fp_bytes(Path(target['path']).read_bytes())
check('high100_compile_replay_object_physical_binding', target_actual == target['binding'] == first_receipt['generated_objects'][HIGH_MODULE])
physical_objects.append({'module': HIGH_MODULE, 'path': target['path'], 'binding': target_actual, 'role': 'existing compile/replay object; literal audit remains incomplete'})

common = []
for i in range(1, 66):
    name = f'LiteralShare_FullAudit_{i:03d}'
    p = named(parent_audit, name)
    o = named(high_audit, name)
    f = named(factored, name)
    equal = p['body'] == o['body'] == f['body']
    check('unchanged_literal_alias:' + name, equal)
    common.append({'name': name, 'binding': p['binding'], 'exact_definition_body_equal': equal,
                   'parent_line': p['line'], 'original_high100_line': o['line'], 'factored_high100_line': f['line'],
                   'comparison_scope': 'complete declaration text excluding trailing boundary LF separators only'})

bridges = []
for source_name, text, theorem, literal_type in [
    ('reference/parent/Original17CheckedExitWitnessPortsLiteralBridge.lean', parent_witness_audit, 'packed_witness_exact_iff', 'LiteralPackedWitness'),
    ('reference/parent/Original17CheckedExitWitnessPortsLiteralBridge.lean', parent_witness_audit, 'extended_witness_exact_iff', 'LiteralExtendedWitness'),
    ('reference/parent/FullTypeAudit.lean', parent_audit, 'full_quantified_exact_iff', 'LiteralFullConclusion')]:
    d = named(text, theorem)
    type_d = named(text, literal_type)
    check('existing_audit_bridge_is_rfl:' + theorem, d['body'].endswith(':= Iff.rfl'))
    check('existing_literal_type_is_private:' + literal_type + ':' + theorem, type_d['private'])
    bridges.append({'source': source_name, 'theorem': theorem, 'complete_declaration': d['body'],
                    'binding': d['binding'], 'literal_type': literal_type, 'literal_type_private': True,
                    'serialized_object_retained': False, 'status': 'checked in the saved successful audit invocation; not an importable retained module'})

high_bridge = named(high_audit, 'full_quantified_high100_exact_iff')
factor_bridge = named(factored, 'full_quantified_high100_exact_iff')
check('high100_bridge_unchanged_Iff_rfl', high_bridge['body'] == factor_bridge['body'] and high_bridge['body'].endswith(':= Iff.rfl'))
orig_example = named(high_audit, '<anonymous example>')['body']
factor_example = named(factored, '<anonymous example>')['body']
check('complete_original17_example_unchanged', orig_example == factor_example)
arg_names = re.findall(r'\(([A-Za-z][A-Za-z0-9_]*)\s*:', orig_example.split(' :\n    columnSum d L 4 = 9', 1)[0])
check('original17_binder_names', arg_names == ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'], arg_names)
check('original14_premises_and_five_returned_guards', len(arg_names) - 3 == 14 and 'hUfour hUfive hUseven hUeight hUnine' in orig_example)
queries = re.findall(r'^#print axioms .+$', factored, re.M)
check('both_original_axiom_queries_unchanged', queries == re.findall(r'^#print axioms .+$', high_audit, re.M) and len(queries) == 2)
check('high100_same_witness_packaging', 'ExtendedWitness t d a p L V W ∧ High100GuardedPort d a p L V W' in high_source)
check('high100_entire_parent_conjunction', 'FullSixRowConclusion t d L ∧ GuardedHigh100WitnessConclusion t d L' in high_source)

# Deterministic marker-only localization. No command is executed by this builder.
marker_dir = BASE / 'markers'
marker_points = []
import_end = list(re.finditer(r'^import .+\n', factored, re.M))[-1].end()
marker_points.append((import_end, 'after_imports'))
for m in boundary_re.finditer(factored):
    line = factored[m.start():factored.find('\n', m.start())]
    if line.startswith('private abbrev '):
        label = 'before_' + line.split()[2]
    elif line.startswith('theorem '):
        label = 'before_' + line.split()[1]
    elif line == 'example':
        label = 'before_original17_literal_example'
    elif line.startswith('#print axioms '):
        label = 'before_axiom_query_' + str(sum(1 for _, s in marker_points if s.startswith('before_axiom_query_')) + 1)
    elif line.startswith('end '):
        label = 'after_all_declarations_and_queries'
    else:
        raise AssertionError(line)
    marker_points.append((m.start(), label))
marker_points.sort(key=lambda x: x[0])
edits = []
marked = factored
for ordinal, (position, label) in enumerate(marker_points):
    key = f'{ordinal:03d}_{label}'
    marker_path = str(marker_dir / (key + '.txt'))
    insertion = '\n-- HIGH100_LOCALIZATION_MARKER_BEGIN ' + key + '\n' + '#eval IO.FS.writeFile ' + json.dumps(marker_path) + ' ' + json.dumps(key + '\n') + '\n-- HIGH100_LOCALIZATION_MARKER_END ' + key + '\n'
    edits.append({'ordinal': ordinal, 'label': label, 'marker_file': marker_path,
                  'source_character_offset': position, 'source_line': factored.count('\n', 0, position) + 1,
                  'exact_insertion': insertion, 'insertion_binding': fp(insertion)})
for edit in reversed(edits):
    p = edit['source_character_offset']
    marked = marked[:p] + edit['exact_insertion'] + marked[p:]
stripped = marked
for edit in edits:
    check('unique_marker_insertion:' + str(edit['ordinal']), stripped.count(edit['exact_insertion']) == 1)
    stripped = stripped.replace(edit['exact_insertion'], '', 1)
check('whole_marker_stripping_inverse', stripped == factored)
check('no_marker_event_files_created', not marker_dir.exists())
check('marker_all_declarations_and_queries', len(edits) == len(declarations(factored)) + len(queries) + 2)
marked_binding = write('diagnostic/FullTypeAuditFactoredMarked.lean', marked)
write('diagnostic/MARKER_DELTA.json', {'schema': 1, 'status': 'SOURCE_ONLY_UNEXECUTED',
      'baseline': {'file': 'reference/high100/FullTypeAuditFactored.lean', 'binding': fp(factored)},
      'diagnostic': {'file': 'diagnostic/FullTypeAuditFactoredMarked.lean', 'binding': marked_binding},
      'operations': edits, 'exact_whole_stripping_inverse': True,
      'all_original_declarations_and_queries_retained': True,
      'marker_interpretation': 'A marker proves only that prior commands completed in this invocation. Absence cannot establish a cause, and no observed marker exists yet.',
      'native_executions': 0, 'authority': None})

check('first_audit_timeout_is_preserved', first_receipt['stages'][2]['timed_out'] is True and first_receipt['stages'][2]['log_binding']['bytes'] == 0)
check('second_audit_timeout_is_preserved', second_receipt['stages'][0]['timed_out'] is True and second_receipt['stages'][0]['log_binding']['bytes'] == 0)
check('shared_ledger_exact', Decimal(second_receipt['all_attempts_seconds']) == PRIOR and Decimal(second_receipt['remaining_seconds']) == REMAINING and PRIOR + REMAINING == Decimal('1200'))
check('compile_replay_not_repeated', second_receipt['source_compile_repeats'] == second_receipt['official_replay_repeats'] == 0)
check('old_sixty_second_retry_does_not_fit', REMAINING < Decimal('60'))

api_inventory = {'schema': 1, 'scope': 'Exact two parent output modules, their saved successful audit sources/receipts, and the current High100 235-object input map; not an exhaustive repository theorem search.',
    'parent_checked_commit': '7eeec4a0b8512b2c7d1888e82f6f869b1cc61895',
    'parent_readback_commit': '448d74b144e38349d64ecfcaee829bfd93ee853d',
    'parent_source_commit': 'd10027d6c106be2646a6a5934303f95b494e38ad',
    'public_core_declarations': [{k:v for k,v in d.items() if k != 'body'} for d in core_public],
    'public_consumer_declarations': [{k:v for k,v in d.items() if k != 'body'} for d in consumer_public],
    'checked_but_unserialized_literal_bridges': bridges,
    'successful_parent_audit_commands': [{'command': s['command'], 'returncode': s['returncode'], 'log': s['log']} for s in audit_stages],
    'parent_generated_objects': parent_receipt['generated_objects'],
    'current_input_modules': module_names, 'missing_audit_carrier_modules': missing_modules,
    'three_read_only_physical_object_bindings': physical_objects,
    'common_65_literal_declarations': common,
    'high100_existing_bridge': {'complete_declaration': high_bridge['body'], 'binding': high_bridge['binding']},
    'private_identifiers_guessed': 0, 'native_executions': 0}
write('PUBLIC_API_AND_RECEIPT_INVENTORY.json', api_inventory)

obligations = {'schema': 1, 'status': 'BLOCKED_EXISTING_IMPORTABLE_LITERAL_CARRIER_NOT_PRESENT',
    'supported_modular_candidate_produced': False,
    'reason': 'The named parent literal equivalences were checked in audit commands without -o. The retained generated objects and current 235-object map provide the computational parent predicates, but no importable literal carrier module for these equivalences. No claim is made that a theorem is missing from the mathematical parent proof.',
    'required_public_interfaces': [
        {'role': 'whole_parent_literal_type_and_pointwise_equivalence',
         'semantic_left': 'FullSixRowConclusion t d L',
         'existing_checked_audit_declaration': bridges[2],
         'complete_current_literal_parent_declaration': named(high_audit, 'LiteralPriorConclusion')['body'],
         'supporting_declarations': [x['name'] for x in common],
         'missing_delivery': 'A retained checked .olean with a stable public literal parent type and its exact equivalence. The existing private literal type is not a stable public type API.'},
        {'role': 'same_witness_literal_type_and_pointwise_equivalence',
         'semantic_left': 'ExtendedWitness t d a p L V W',
         'existing_checked_audit_declaration': bridges[1],
         'complete_current_literal_witness_declaration': named(high_audit, 'LiteralExtendedWitness')['body'],
         'supporting_declarations': [x['name'] for x in common],
         'missing_delivery': 'A retained checked .olean exposing the literal type and equivalence for these same t,d,a,p,L,V,W arguments; an existential result with replacement witnesses is insufficient.'}],
    'future_delivery_qualification': 'Creating or serializing such a carrier is new native work requiring separate current authority and existing-budget accounting. It is not supplied or accepted by this SOURCE/DATA packet.',
    'public_type_visibility': 'Supporting 65 aliases may remain internal to a future carrier, but its literal parent and pointwise witness types and equivalences must be public, with the complete expansion authenticated.',
    'retained_original17_example': orig_example,
    'retained_axiom_queries': queries,
    'all17_binders': arg_names, 'premise_count': 14, 'outer_implication_count': 5,
    'new_caller_premises': [], 'witness_substitution': False,
    'no_weakened_full_audit_claim': True, 'no_opaque_new_axiom': True}
write('MISSING_EXPORTED_TYPE_OBLIGATIONS.json', obligations)

budget_plan = {'schema': 1, 'status': 'DISABLED_SOURCE_PLAN_ONLY', 'authority': None, 'activation': False,
    'original153_ceiling_seconds': '1200', 'preserved_consumed_seconds': str(PRIOR),
    'remaining_seconds': str(REMAINING), 'budget_reset': False,
    'proposed_total_wrapper_deadline_seconds': '20',
    'unallocated_external_reserve_seconds': str(REMAINING - Decimal('20')),
    'proposed_maximum_child_wall_and_cpu_seconds': '8',
    'minimum_child_window_seconds': '2', 'cleanup_and_postcheck_reserve_inside_wrapper_seconds': '8',
    'adaptive_launch_rule': 'After full streaming precheck, compute available = min(8, time left before the 20-second complete-wrapper deadline minus 8 seconds). If available < 2 seconds, do not launch. All validation, launch, wait, termination, exact postchecks and durable closure cost count against the original ledger. A future reviewed runner must implement this rule; none is provided or executed here.',
    'resources_upper_bounds': {'cpus': 1, 'affinity': [1], 'memory_bytes': 8589934592, 'stack_bytes': 67108864, 'log_bytes': 67108864, 'cpu_seconds': 8},
    'planned_stage': 'one marker-only literal-audit diagnostic, no -o output',
    'diagnostic_file': 'diagnostic/FullTypeAuditFactoredMarked.lean', 'diagnostic_binding': marked_binding,
    'prior_selected_audit_binding': fp(factored),
    'unchanged_source_binding': fp(high_source), 'unchanged_target_object': target_actual,
    'current_input_map': {'file': 'reference/current/INPUT_BINDINGS.json', 'binding': references['reference/current/INPUT_BINDINGS.json']['binding'], 'accepted_input_objects': 235, 'preexisting_target_objects': 1, 'standard_objects': 1471, 'runtime_components': 5},
    'import_search': input_map['search_path'],
    'proposed_command': second_receipt['stages'][0]['command'][:-1] + ['FullTypeAuditFactoredMarked.lean'],
    'markers_directory': str(marker_dir),
    'fresh_execution_directory_required': True, 'do_not_modify_prior_execution_directories': [str(PARENT), str(FIRST), str(SECOND)],
    'source_compile': False, 'official_replay': False, 'accepted_parent_rerun': False,
    'new_native_processes_started': 0, 'diagnostic_acceptance_implied': False,
    'cause_or_hotspot_from_old_timeouts': 'UNESTABLISHED',
    'current_lease_or_authority_inferred': False,
    'required_before_any_launch': ['Root review of exact candidate/control implementation', 'fresh actual Root authority matching current task/fence', 'all existing source/object/runtime identities verified without substitutions', 'current complete budget accounting and durable exception cleanup']}
write('DISABLED_BOUNDED_LOCALIZATION_PLAN.json', budget_plan)

report = {'schema': 1, 'status': 'SOURCE_DATA_COMPLETE_WITH_EXACT_MISSING_PUBLIC_LITERAL_CARRIER',
    'repository': 'taco-jpg/p196-algorithm', 'packet_root': PUBLICATION_ROOT,
    'parent_commit': '5fc875a8678e2957b9f8b815eccd0bcddf29407e',
    'parent_tree': 'dc5e74db68ff63e962bd2d8bb113933ac43c4d34',
    'task': 'High100 failure-localization source/data review; Root request13938',
    'conclusion': 'The saved parent audits establish the exact literal equivalences, but the inspected retained objects do not export them as importable stable literal-type interfaces. An accepted-API-only modular replacement is therefore not supplied. The full audit is preserved in an unexecuted marker-only localization candidate.',
    'parent_checked_authority': {'commit': api_inventory['parent_checked_commit'], 'readback': api_inventory['parent_readback_commit'], 'root': 'research/checkpoints/f86-original-seventeen-shared-types-six-stage-checked'},
    'high100_source_authority': {'commit': '8b56448b42b6eeef71ac52a61311c21d59e08fdc', 'readback': '2da6000f189aa3821f8d6cfd4e59afd0a1d97820', 'root': 'research/checkpoints/f86-original-seventeen-same-witness-six-high100-source'},
    'factored_audit_authority': {'commit': '5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3', 'readback': '08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b', 'root': 'research/checkpoints/f86-original17-high100-literal-five-factor-audit-proposal165'},
    'preserved_attempts': [
        {'commit': '664b0e85c030da3ab7753b12b7e76967f3d847e4', 'root': 'research/checkpoints/f86-original-seventeen-high100-first-audit-timeout165', 'session': 62968, 'status': 'COMPILE_PASS_REPLAY_PASS_LITERAL_AUDIT_TIMEOUT', 'current_charge_seconds': first_receipt['current_charge_seconds']},
        {'commit': '5fc875a8678e2957b9f8b815eccd0bcddf29407e', 'root': 'research/checkpoints/f86-original17-high100-second-literal-audit-timeout166', 'session': 51467, 'status': 'FACTORED_LITERAL_AUDIT_TIMEOUT', 'current_charge_seconds': second_receipt['current_charge_seconds']}],
    'ledger': {'ceiling_seconds': '1200', 'consumed_seconds': str(PRIOR), 'remaining_seconds': str(REMAINING), 'reset': False, 'new_native_charge_seconds': '0'},
    'audit_status': 'INCOMPLETE', 'timeout_cause': 'UNESTABLISHED', 'exact_failure_hotspot': 'UNESTABLISHED',
    'original_boundary': {'binders': 17, 'premises': 14, 'outer_implications': 5, 'additional_premises': 0, 'same_witnesses': ['a','p','V','W'], 'entire_parent_retained': True},
    'prior_role_disclosure': ['Author of the shared-type parent and High100 source/audit proposal', 'Current source/data investigation is not an independent acceptance review'],
    'no_Lean_or_controller_execution': True, 'no_original_provider_requests': True, 'no_new_accepted_object': True,
    'P196': 'UNDECIDED'}
write('HIGH100_LITERAL_INTERFACE_REVIEW.json', report)
write('REFERENCE_BINDINGS.json', {'schema': 1, 'complete_reference_bodies': references})
write('SOURCE_DATA_CHECKS.json', {'schema': 1, 'scope': 'Current source/data joins only; no old author or native suite rerun', 'count': len(checks), 'passed': sum(c['pass'] for c in checks), 'failed': sum(not c['pass'] for c in checks), 'checks': checks})
write('README.md', '''# High100 literal-interface investigation

The retained fullsix parent result contains two checked objects. Its successful literal-audit invocations checked the named equivalences without an output-object option. The current 235-object High100 map therefore does not provide those audit modules as importable literal-type carriers. This packet records the precise whole-parent and SAME-witness export obligations; it does not substitute a smaller audit or guess private identifiers.

The original High100 source, passed compile/replay object, both complete audit sources, both empty-log timeouts and their exact receipts remain unchanged. The current audit proof is `Iff.rfl`. All 65 inherited private literal definitions are byte-identical at declaration-body level.

The marker-only diagnostic retains every declaration, the complete original17/14/five example and both axiom queries. Removing the recorded insertions recovers the exact 210,018-byte factored audit. No marker or native result exists. The disabled plan proposes at most a 20-second complete wrapper within the remaining 22.871589422002404 seconds, with an adaptive child window and explicit control/cleanup reserve. It grants no authority and supplies no executable launcher.

Start with `HIGH100_LITERAL_INTERFACE_REVIEW.json`, `MISSING_EXPORTED_TYPE_OBLIGATIONS.json`, and `DISABLED_BOUNDED_LOCALIZATION_PLAN.json`. Exact sources, reports, histories and the current input map are preserved under `reference/` and `history/`. The new builder performs source/data parsing and hashing only. P196 remains UNDECIDED.
''')
shutil.copyfile(__file__, OUT / 'BUILD_SOURCE_DATA_PACKET.py')
failed = [c['id'] for c in checks if not c['pass']]
print(json.dumps({'packet': str(OUT), 'files': len(list(OUT.rglob('*'))), 'checks': len(checks), 'failed': failed, 'marked_audit': marked_binding, 'markers': len(edits)}, indent=2))
if failed:
    raise SystemExit(1)
