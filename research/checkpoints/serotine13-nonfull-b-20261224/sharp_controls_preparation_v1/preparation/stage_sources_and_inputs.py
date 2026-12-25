"""Stage the fixed twelve-source lane using genuine existing accepted inputs only."""
from pathlib import Path
from collections import Counter
import copy, hashlib, json, re, shutil

W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_sharp_controls_v1'
G = B / 'gate'
PREVIOUS = W / 'nonfull_b_fourteenth_center_run51702638104/evidence'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
read = lambda path: json.loads(path.read_text())


def declaration_source(source):
    """Blank Lean comments while preserving line boundaries and quoted strings."""
    out, index, depth, quoted = [], 0, 0, False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair == '/-':
                depth += 1
                out.extend('  ')
                index += 2
            elif pair == '-/':
                depth -= 1
                out.extend('  ')
                index += 2
            else:
                out.append('\n' if char == '\n' else ' ')
                index += 1
        elif quoted:
            out.append(char)
            index += 1
            if char == '\\' and index < len(source):
                out.append(source[index])
                index += 1
            elif char == '"':
                quoted = False
        elif pair == '/-':
            depth = 1
            out.extend('  ')
            index += 2
        elif pair == '--':
            end = source.find('\n', index)
            end = len(source) if end < 0 else end
            out.extend(' ' * (end - index))
            index = end
        else:
            out.append(char)
            quoted = char == '"'
            index += 1
    assert depth == 0 and not quoted, 'closed source comments and strings'
    return ''.join(out)


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def put(relative, raw):
    path = G / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, relative
    else:
        path.write_bytes(raw)


inventory_path = W / 'p196_next_sharp_sources_inventory_v1/inventory.json'
catalog_path = W / 'p196_next_sharp_sources_inventory_v1/source_identity_catalog.json'
scope_path = W / 'p196_next_sharp_acceptance_handoff_v1/prospective_twelve_scope.json'
supplement_path = W / 'p196_next_sharp_acceptance_handoff_v1/saved_core_supplement.json'
handoff_path = W / 'p196_next_sharp_acceptance_handoff_v1/accepted_controls_handoff.json'
inventory, catalog, scope, supplement, handoff = map(read, [
    inventory_path, catalog_path, scope_path, supplement_path, handoff_path])
assert sha(inventory_path.read_bytes()) == '1882f2a32f1b9dd0cbd8aea30a7d4d51c666e7472b0a058e51132219a87acf82'
assert sha(handoff_path.read_bytes()) == '255db4da6632e631df62738b06d53f0ee2c7174a7c520ae02859f98a033b53fd'
assert scope['prospective_new_modules'] == 12 and scope['prospective_new_endpoints'] == 50
assert scope['exact_total_source_closure_modules'] == 195

original_pins = read(PREVIOUS / 'pins.json')
assert sha((PREVIOUS / 'pins.json').read_bytes()) == 'd7817f2b21232a80aab1d680ec357f8e3dbe96ea36aa9af328c24e25545b6856'
for relative, expected in original_pins['prepared_files'].items():
    raw = (PREVIOUS / 'frozen_packet' / relative).read_bytes()
    assert sha(raw) == expected, relative
    put(relative, raw)

rows = inventory['modules'] + [supplement]
by_name = {row['module']: row for row in rows}
assert len(by_name) == 12 and set(by_name) == set(scope['new_module_order'])
targets = []
for module in scope['new_module_order']:
    row = by_name[module]
    source = (W / row['source']['path']).read_bytes()
    audit = (W / row['audit']['path']).read_bytes()
    for name, raw in [('source', source), ('audit', audit)]:
        assert len(raw) == row[name]['bytes'] and sha(raw) == row[name]['sha256']
    namespaces = {name.rsplit('.', 1)[0] for name in row['audited_endpoints']}
    assert len(namespaces) == 1
    namespace = next(iter(namespaces))
    names = [namespace + '.' + name for name in re.findall(r'^theorem\s+([^\s:(]+)', declaration_source(source.decode()), re.M)]
    assert names == row['audited_endpoints']
    assert re.findall(r'^\s*#print\s+axioms\s+([^\s]+)\s*$', audit.decode(), re.M) == names
    assert len(re.findall(r'^\s*example\b', audit.decode(), re.M)) == len(names) == row['typed_examples']
    assert re.findall(r'^import\s+(\S+)\s*$', source.decode(), re.M) == row['imports']
    source_name = 'sources/' + module.replace('.', '/') + '.lean.txt'
    audit_name = 'audits/' + module + '.ImportedAudit.lean.txt'
    put(source_name, source)
    put(audit_name, audit)
    targets.append(dict(module=module, namespace=namespace, imports=row['imports'], source_file=source_name,
        source_bytes=len(source), source_sha256=sha(source), source_origin=row['source'], audit_file=audit_name,
        audit_bytes=len(audit), audit_sha256=sha(audit), audit_origin=row['audit'], typed_examples=len(names),
        audited_endpoints=names, compile_mode='fresh_compile', allowed_axioms=['propext', 'Classical.choice', 'Quot.sound']))
assert sum(len(row['audited_endpoints']) for row in targets) == 50

# Derive the exact mathematical closure from the independently frozen source catalog.
# Existing accepted objects are not copied, reconstructed, or executed here.
all_sources = {row['module']: row for row in catalog['modules']}
all_sources[supplement['module']] = dict(supplement, category='new_pending_12')
remaining, closure = list(scope['new_module_order']), set()
while remaining:
    module = remaining.pop()
    if module in closure:
        continue
    if module in all_sources:
        closure.add(module)
        remaining.extend(all_sources[module]['imports'])
    else:
        assert module in ['Std', 'Lean', 'Init'] or module.startswith(('Std.', 'Lean.', 'Init.')), module
assert len(closure) == 195
new_names = set(scope['new_module_order'])
external = closure - new_names
assert len(external) == 183
category_counts = Counter(all_sources[name]['category'] for name in external)
assert category_counts == {'accepted_original_93': 93, 'accepted_research_68': 67,
    'accepted_phase_7': 7, 'accepted_guard_1': 1, 'accepted_additional_controls_3': 3,
    'conditional_current_21': 12}
original_dependencies = {row['module']: row for row in original_pins['dependencies']}
assert set(original_dependencies) <= external and len(original_dependencies) == 93
for module, row in original_dependencies.items():
    prior = all_sources[module]
    assert all(row[key] == prior[key] for key in ['module', 'imports', 'accepted_kernel_key', 'evidence'])
    assert row['files'][0] == prior['source'] and row['files'][1] == prior['object']

phase_names = {row['module'] for row in original_pins['accepted_phase_modules']}
prefix_names = {row['module'] for row in original_pins['accepted_fourteenth_prefix_modules']}
guard_names = {original_pins['accepted_sharp_guard_module']['module']}
required_generic = external - set(original_dependencies) - phase_names - prefix_names - guard_names
assert len(required_generic) == 79
existing_generic = {row['module']: row for row in original_pins['accepted_research_modules']}
revived_pins = read(W / 'nonfull_b_fourteenth_remaining_run51700223923/evidence/pins.json')
revived_generic = {row['module']: row for row in revived_pins['accepted_research_modules']}
selected = [copy.deepcopy(row) for row in original_pins['accepted_research_modules']
            if row['module'] in required_generic]
for module in sorted(required_generic - set(existing_generic)):
    if module in revived_generic:
        row = copy.deepcopy(revived_generic[module])
        selected.append(row)
        for relative in [row['source_file']] + ([row['full_type_audit']['file']] if 'full_type_audit' in row else []):
            raw = (W / 'nonfull_b_fourteenth_remaining_run51700223923/evidence/frozen_packet' / relative).read_bytes()
            assert sha(raw) == revived_pins['prepared_files'][relative]
            put(relative, raw)

artifacts = copy.deepcopy(original_pins['accepted_research_artifacts'])
for hand in handoff['modules']:
    module = hand['module']
    assert module in required_generic
    label = 'accepted_nine_control' if module.endswith('.BNineClockControl') else 'accepted_thirteenth_interfaces'
    if label in artifacts:
        assert artifacts[label] == hand['artifact_pin']
    else:
        artifacts[label] = copy.deepcopy(hand['artifact_pin'])
    source = (W / hand['source']['path']).read_bytes()
    assert len(source) == hand['source']['bytes'] and sha(source) == hand['source']['sha256']
    source_name = 'accepted_research_sources/' + module.replace('.', '/') + '.lean.txt'
    put(source_name, source)
    row = dict(module=module, artifact_label=label, audited_endpoints=hand['audited_endpoints'],
        module_status=hand['module_status'], source_file=source_name,
        source_file_in_artifact=hand['source']['original_artifact_member'],
        source_bytes=len(source), source_sha256=sha(source),
        object_file_in_artifact=hand['object']['original_artifact_member'],
        object_bytes=hand['object']['bytes'], object_sha256=hand['object']['sha256'])
    if hand['audit_format'] == 'complete_typed_examples_and_print_axioms':
        audit = (W / hand['audit']['path']).read_bytes()
        assert len(audit) == hand['audit']['bytes'] and sha(audit) == hand['audit']['sha256']
        audit_name = 'accepted_research_audits/' + module + '.ImportedAudit.lean.txt'
        put(audit_name, audit)
        row['full_type_audit'] = dict(schema='original-full-type-audit-v1', file=audit_name,
            bytes=len(audit), sha256=sha(audit), typed_examples=len(row['audited_endpoints']))
    else:
        assert module.endswith('.BNineClockControl') and hand['audit_format'].startswith('LEGACY')
    selected.append(row)

report = read(PREVIOUS / 'receipt.json')
assert sha((PREVIOUS / 'receipt.json').read_bytes()) == '4fa3d1c1d00ffe770ed155d8a4d7b54a14c1c5c56ece0d2ad28c0ad3c884d3c4'
assert report['status'] == 'FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED'
assert report['all_requested_module_gates_passed'] is True
history_pin = dict(artifact_id=17815821404, run_id=51702638104, run_attempt=1,
    source_commit='876b663906f0ab14dd58dfbcb8008b61224f7669', expected_conclusion='success',
    aggregate_status=report['status'], zip_sha256='f4fd259dae152ebfa5cf19b3925d3eaed80410f74e9525456d334a19b8a2f085',
    pins_sha256=report['pins_sha256'], receipt_sha256=sha((PREVIOUS / 'receipt.json').read_bytes()),
    runner_sha256=report['runner_sha256'])
artifacts['accepted_fourteenth_history'] = history_pin
history_rows = []
for target, state in zip(original_pins['modules'], report['modules']):
    module = target['module']
    if module not in required_generic:
        continue
    assert state['module'] == module and state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    obj = (PREVIOUS / 'candidate_objects' / (module.replace('.', '/') + '.olean')).read_bytes()
    assert sha(obj) == state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == state['object_sha256_after_audit']
    source = (PREVIOUS / 'frozen_packet' / target['source_file']).read_bytes()
    audit = (PREVIOUS / 'frozen_packet' / target['audit_file']).read_bytes()
    assert len(source) == target['source_bytes'] and sha(source) == target['source_sha256']
    assert len(audit) == target['audit_bytes'] and sha(audit) == target['audit_sha256']
    source_name = 'accepted_research_sources/' + module.replace('.', '/') + '.lean.txt'
    audit_name = 'accepted_research_audits/' + module + '.ImportedAudit.lean.txt'
    put(source_name, source)
    put(audit_name, audit)
    row = dict(module=module, artifact_label='accepted_fourteenth_history',
        audited_endpoints=target['audited_endpoints'], module_status=state['status'],
        source_file=source_name, source_file_in_artifact='frozen_packet/' + target['source_file'],
        source_bytes=len(source), source_sha256=sha(source), object_bytes=len(obj), object_sha256=sha(obj),
        object_file_in_artifact='candidate_objects/' + module.replace('.', '/') + '.olean',
        full_type_audit=dict(schema='original-full-type-audit-v1', file=audit_name,
            bytes=len(audit), sha256=sha(audit), typed_examples=len(target['audited_endpoints'])))
    selected.append(row)
    history_rows.append(row)
assert len(history_rows) == 2
assert len(selected) == len({row['module'] for row in selected}) == 79
assert {row['module'] for row in selected} == required_generic

binding = dict(targets=targets, accepted_research_modules=selected, accepted_research_artifacts=artifacts,
    selected_current_history=history_rows, baseline_pins_sha256=sha((PREVIOUS / 'pins.json').read_bytes()),
    derived_closure=dict(total_with_candidates=195, external_count=183,
        categories=dict(category_counts), new_modules=scope['new_module_order'],
        external_modules=sorted(external), research_modules=sorted(required_generic),
        omitted_v6_research=sorted(set(existing_generic) - required_generic),
        revived_v5_research=sorted((set(revived_generic) - set(existing_generic)) & required_generic),
        original_source_inventory_sha256=sha(inventory_path.read_bytes()),
        original_source_catalog_sha256=sha(catalog_path.read_bytes()),
        current_history_receipt_sha256=history_pin['receipt_sha256'],
        old_native_processes_started=0, accepted_objects_materialized=0))
save(B / 'preparation/staged_input_bindings.json', binding)
save(B / 'preparation/derived_dependency_closure.json', binding['derived_closure'])
print(json.dumps(dict(status='FIXED_TWELVE_SOURCES_AND_GENUINE_INPUTS_STAGED',
    modules=len(targets), endpoints=50, closure=binding['derived_closure'],
    research_families=dict(Counter(row['artifact_label'] for row in selected))), indent=2))
