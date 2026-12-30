"""Source-only fixture adaptation and AST/full-byte comparison; no imports of the tested code."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT / 'frontier_forest7_fixture_author'
BASE = OUT / 'reference' / 'kernel_tests.py.txt'
CURRENT = OUT / 'reference' / 'controller.py.txt'
OLD_CONTROLLER = ROOT / 'runtime_kernel_hosted_validation_20261227' / 'gate' / 'controller.py'


def pin(text):
    raw = text.encode() if isinstance(text, str) else text
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def write(name, value):
    path = OUT / name
    assert not path.exists(), name
    path.parent.mkdir(parents=True, exist_ok=True)
    text = value if isinstance(value, str) else json.dumps(value, indent=2, ensure_ascii=False) + '\n'
    path.write_text(text)
    return pin(text)


def exact_blocks(source):
    lines = source.splitlines(keepends=True)
    parsed = ast.parse(source)
    records = {}
    def walk(node, scope=''):
        for item in ast.iter_child_nodes(node):
            if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                name = scope + item.name
                full = ''.join(lines[item.lineno - 1:item.end_lineno])
                records[name] = {'name': name, 'full': full, 'pin': pin(full)}
                walk(item, name + '.')
    walk(parsed)
    return parsed, records


old = BASE.read_text()
controller = CURRENT.read_text()
old_controller = OLD_CONTROLLER.read_text()
assert pin(old)['git_blob'] == '3868756d874f06d9fefe44d0880e7836148b09bc'
assert pin(controller)['git_blob'] == 'ae6cdc82e319e8295210843a08892522dff9a73b'
assert pin(old_controller)['git_blob'] == '929e82f6d1a1cc39130e77a73a6958a19324d99e'
text = old
changes = []


def change(before, after):
    global text
    assert text.count(before) == 1, before
    changes.append({'old': before, 'new': after})
    text = text.replace(before, after, 1)


change('''        with self.assertRaises(RuntimeError):
            C.graph_order(graph, ["P196.B", "P196.A"])
''', '''        with self.assertRaises(RuntimeError):
            C.graph_order(graph, ["P196.B", "P196.A"])
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        modules = [module for module, _ in C.SUBJECTS]
        self.assertEqual(len(modules), 7)
        self.assertEqual(len(C.graph_order(manifest["imports"], modules)), 33)
        passed, blocked = set(), []
        # The first selected source fails; every later subject needs its failed cone.
        for module in modules[1:]:
            prerequisites = set(modules).intersection(manifest["imports"][module])
            if not prerequisites <= passed:
                blocked.append(module)
            else:
                passed.add(module)
        self.assertEqual(blocked, modules[1:])
        self.assertEqual(len(blocked), 6)
        self.assertEqual(passed, set())
''')
change('''        self.assertEqual(len(C.validate_scope(manifest)), 24)
        self.assertEqual(len(manifest["subjects"]), 1)
        self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 23)
        self.assertEqual(len(manifest["original_objects"]), 1)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 2)
''', '''        self.assertEqual(len(C.validate_scope(manifest)), 26)
        self.assertEqual(len(manifest["subjects"]), 7)
        self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 23)
        self.assertEqual(len(manifest["original_objects"]), 3)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 23)
''')
change('''        self.assertEqual(prior, {"P196.W20ScalarT240.SavedPathLiftCertificate": "NOT_INVOKED"})
        self.assertEqual(manifest["original_objects"][0]["module"],
                         "P196.W20ScalarT240.ActualPrefixForward")
''', '''        self.assertEqual(prior, {module: "NOT_INVOKED" for module, _ in C.SUBJECTS})
        originals = {row["module"]: row for row in manifest["original_objects"]}
        self.assertEqual(len(originals), 3)
        self.assertIn("P196.W20ScalarT240.ActualPrefixForward", originals)
''')
change('''        self.assertEqual(total, 2)
        self.assertEqual(shared_namespace, 0)
        actual = manifest["subjects"][-1]
        self.assertEqual(actual["module"], "P196.W20ScalarT240.SavedPathLiftCertificate")
        self.assertEqual(actual["axiom_commands"], [
            "W20ScalarT240.SavedPathLiftCertificate.step_mem",
            "W20ScalarT240.SavedPathLiftCertificate.check_excludes"])
''', '''        self.assertEqual(total, 23)
        self.assertEqual(shared_namespace, 0)
        actual = manifest["subjects"][-1]
        self.assertEqual(actual["module"], "P196.W20ScalarT240.ActualGuardedTripleReuse")
        self.assertEqual(actual["axiom_commands"], [
            "W20ScalarT240.ActualGuardedTripleReuse.from_triple_tree_step",
            "W20ScalarT240.ActualGuardedTripleReuse.extend_forests",
            "W20ScalarT240.ActualGuardedTripleReuse.restrict_gate"])
''')
change('def test_32_only_one_new_output_in_shared_25_module_root(self):',
       'def test_32_seven_new_outputs_in_shared_33_module_root(self):')
change('''        self.assertEqual(len(restored), 24)
        self.assertEqual(len(selected), 1)
''', '''        self.assertEqual(len(restored), 26)
        self.assertEqual(len(selected), 7)
''')
change('''        self.assertEqual(receipt["original_imports"], 24)
        self.assertEqual(receipt["new_subject_destinations"], 1)
        self.assertEqual(len(receipt["links"]), 25)
''', '''        self.assertEqual(receipt["original_imports"], 26)
        self.assertEqual(receipt["new_subject_destinations"], 7)
        self.assertEqual(len(receipt["links"]), 33)
''')
change('"p196-saved-path-kernel-empty-selected-official-originals-v1"',
       '"p196-generic-forest-seven-empty-selected-official-originals-v1"')
change('"p196-saved-path-kernel-retained-text-parts-v1"',
       '"p196-generic-forest-seven-retained-text-parts-v1"')
for suffix in ('BEGIN', 'END', 'PART'):
    change('"P196_SAVED_PATH_KERNEL_RETAINED_' + suffix + '_BASE64="',
           '"P196_GENERIC_FOREST_SEVEN_RETAINED_' + suffix + '_BASE64="')
current_tree, current_blocks = exact_blocks(text)
old_tree, old_blocks = exact_blocks(old)
controller_tree, controller_blocks = exact_blocks(controller)
_, old_controller_blocks = exact_blocks(old_controller)
forward_names = ['ControllerTests.test_06_all_seven_envelope_schemas',
                 'ControllerTests.test_06_all_seven_envelope_schemas.prepared',
                 'ControllerTests.test_06_all_seven_envelope_schemas.authenticated']
for name in forward_names + ['ControllerTests.test_18_process_nonzero_is_preserved',
                             'ControllerTests.test_22_axiom_rejections']:
    assert current_blocks[name]['full'] == old_blocks[name]['full'], name
assert controller_blocks['authenticate_qualified_forward']['full'] == old_controller_blocks['authenticate_qualified_forward']['full']
assert controller_blocks['audit_axioms']['full'] == old_controller_blocks['audit_axioms']['full']
old_methods = [node for node in ast.walk(old_tree) if isinstance(node, ast.FunctionDef) and node.name.startswith('test_')]
methods = [node for node in ast.walk(current_tree) if isinstance(node, ast.FunctionDef) and node.name.startswith('test_')]
assert len(old_methods) == len(methods) == 35
assert sorted(int(re.match(r'test_(\d+)_', node.name).group(1)) for node in methods) == list(range(1, 36))
method_map = {node.name: ast.get_source_segment(text, node) for node in methods}
old_method_map = {node.name: ast.get_source_segment(old, node) for node in old_methods}
renamed = {'test_32_only_one_new_output_in_shared_25_module_root': 'test_32_seven_new_outputs_in_shared_33_module_root'}
changed_methods = []
for name, before in old_method_map.items():
    target = renamed.get(name, name)
    if before != method_map[target]:
        changed_methods.append(target)
assert sorted(int(re.match(r'test_(\d+)_', name).group(1)) for name in changed_methods) == [9, 10, 21, 32, 34, 35]
for name, record in old_blocks.items():
    if name.startswith('ControllerTests.test_') or name == 'ControllerTests':
        continue
    assert record['full'] == current_blocks[name]['full'], name
forward_case = next(node for node in methods if node.name == 'test_06_all_seven_envelope_schemas')
changes_assignment = next(node for node in forward_case.body if isinstance(node, ast.Assign) and
                          any(isinstance(target, ast.Name) and target.id == 'changes' for target in node.targets))
assert isinstance(changes_assignment.value, ast.List) and len(changes_assignment.value.elts) == 32
called_names = sorted({node.func.attr for node in ast.walk(current_tree) if isinstance(node, ast.Call) and
                       isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and
                       node.func.value.id == 'C'})
assert all(name in controller_blocks for name in called_names)
reconstructed = old
for edit in changes:
    assert reconstructed.count(edit['old']) == 1
    reconstructed = reconstructed.replace(edit['old'], edit['new'], 1)
assert reconstructed == text
restored = text
for edit in reversed(changes):
    assert restored.count(edit['new']) == 1
    restored = restored.replace(edit['new'], edit['old'], 1)
assert restored == old
subject_node = next(node for node in controller_tree.body if isinstance(node, ast.Assign) and
                    any(isinstance(target, ast.Name) and target.id == 'SUBJECTS' for target in node.targets))
subjects = ast.literal_eval(subject_node.value)
source_paths = {
    name: Path('/dev/shm/semantic_preimage171_earlier_closure/generated/reference') / (name + '.lean.txt')
    for name in ('PrefixTreeUnion', 'PrefixTreeForest', 'PrefixTreeMixedDepth', 'PrefixTreeThreeDepth')}
for name in ('ActualGuardedTripleForests', 'ActualThreeForestSequence', 'ActualGuardedTripleReuse'):
    source_paths[name] = ROOT / 'frontier_free65_edge_preparation' / 'reference' / (name + '.lean.txt')
source_headers = []
for module, git in subjects:
    path = source_paths[module.rsplit('.', 1)[1]]
    raw = path.read_bytes()
    assert pin(raw)['git_blob'] == git
    source = raw.decode()
    namespace = re.search(r'^namespace (\S+)', source, re.M).group(1)
    commands = [namespace + '.' + name for name in re.findall(r'^#print axioms (\S+)', source, re.M)]
    imports = re.findall(r'^import (\S+)', source, re.M)
    assert all(command.startswith(module.removeprefix('P196.') + '.') for command in commands)
    source_headers.append({'module': module, 'source': pin(raw), 'namespace': namespace,
                           'imports': imports, 'axiom_commands': commands})
assert sum(len(row['axiom_commands']) for row in source_headers) == 23
passed, blocked = set(), []
module_set = {row['module'] for row in source_headers}
for row in source_headers[1:]:
    prerequisites = module_set.intersection(row['imports'])
    if not prerequisites <= passed:
        blocked.append(row['module'])
    else:
        passed.add(row['module'])
assert blocked == [row['module'] for row in source_headers[1:]] and not passed
fixture_pin = write('tests.py.txt', text)
write('reference/kernel_controller.py.txt', old_controller)
inverse = {'schema': 'p196-generic-forest-seven-fixture-whole-source-inverse-v1',
           'previous': pin(old), 'current': fixture_pin, 'operations': changes,
           'whole_forward_exact': True, 'whole_inverse_exact': True,
           'source_or_fixture_invocations': 0}
write('WHOLE_SOURCE_INVERSE.json', inverse)
write('EXACT_SUBJECT_HEADERS.json', {'subjects': source_headers, 'prints': 23,
                                    'first_subject_failure_blocks': blocked,
                                    'source_status': 'NOT_INVOKED', 'proof_bodies_replayed': False})
write('COMPLETE_CALLED_API.json', {'schema': 'p196-generic-forest-seven-fixture-complete-called-api-v1',
    'controller': pin(controller), 'fixture': fixture_pin,
    'direct_called_functions': [controller_blocks[name] for name in called_names],
    'complete_main_for_exact_AST_audit_block': controller_blocks['main'],
    'fixture_declarations': list(current_blocks.values()),
    'fixture_or_controller_invocation': False})
comparison = {'schema': 'p196-generic-forest-seven-fixture-author-comparison-v1',
    'pass': True, 'previous': pin(old), 'current': fixture_pin, 'controller': pin(controller),
    'tests': 35, 'changed_case_numbers': [9, 10, 21, 32, 34, 35],
    'unchanged_case_numbers': [n for n in range(1, 36) if n not in (9, 10, 21, 32, 34, 35)],
    'unchanged_full_helpers': [name for name in old_blocks if not name.startswith('ControllerTests.test_')
                               and name != 'ControllerTests'],
    'qualified_forward_negative_cases': 32, 'full_forward_case_unchanged': True,
    'full_forward_authenticator_unchanged': True, 'full_audit_function_unchanged': True,
    'audit_chmod_interrupt_regressions_unchanged': True,
    'actual_seven_source_headers_hash_checked': True, 'exact_prints': 23,
    'first_subject_failure_blocks_all_other_six': True,
    'direct_called_api_count': len(called_names), 'full_fixture_block_count': len(current_blocks),
    'whole_inverse_operations': len(changes), 'whole_forward_inverse': True,
    'AST_parse_only': True, 'fixture_or_controller_functions_invoked': 0,
    'native_or_payload_actions': 0, 'metadata_binding': 'AWAITING_SEPARATE_FROZEN_RESTORATION_PIN'}
write('AUTHOR_COMPARISON.json', comparison)
print(json.dumps({'fixture': fixture_pin, 'changes': len(changes), 'cases': 35,
                  'direct_APIs': len(called_names), 'full_fixture_blocks': len(current_blocks),
                  'changed_cases': comparison['changed_case_numbers'],
                  'status': 'AST_ONLY_AUTHOR_COMPARISON_PASS_NOT_INVOKED'}))
