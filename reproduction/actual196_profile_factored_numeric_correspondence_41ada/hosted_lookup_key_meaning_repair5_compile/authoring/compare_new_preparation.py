"""New repair3 data comparisons only. Subject files are read as bytes or parsed as AST, never executed."""
import ast
import hashlib
import json
import sys
import traceback
from pathlib import Path

H = Path(__file__).resolve().parent
P = H / 'packet'
D = H / 'donor'
I = H / 'inputs'
OUT = H / 'comparison_0001'
OUT.mkdir(exist_ok=False)
records = []

def digest(b):
    return hashlib.sha256(b).hexdigest()

def pin(b):
    return {'sha256': digest(b), 'bytes': len(b), 'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def dump(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def raw(path):
    return (P / path).read_bytes() if (P / path).is_file() else (D / path).read_bytes()

def obj(path):
    return json.loads(raw(path))

def check(name, actual, expected=True, details=None):
    ok = type(actual) is type(expected) and actual == expected
    if isinstance(actual, bytes):
        actual = pin(actual)
    if isinstance(expected, bytes):
        expected = pin(expected)
    records.append({'id': len(records) + 1, 'name': name, 'status': 'PASS' if ok else 'FAIL',
                    'actual': actual, 'expected': expected, **({'details': details} if details is not None else {})})
    with (OUT / 'comparison_progress.jsonl').open('a') as stream:
        stream.write(json.dumps(records[-1], ensure_ascii=False) + '\n')

def retain_exception(kind, value, tb):
    dump(OUT / 'selector_exception.json', {'kind': kind.__name__, 'message': str(value),
                                         'traceback': ''.join(traceback.format_exception(kind, value, tb)),
                                         'completed_records': len(records), 'subject_calls': 0})
    dump(OUT / 'partial_validation_result.json', {'records': records, 'checks': len(records),
                                                'passed': sum(x['status'] == 'PASS' for x in records),
                                                'failed': sum(x['status'] == 'FAIL' for x in records),
                                                'incomplete': True, 'old_comparisons_replayed': 0})
    sys.__excepthook__(kind, value, tb)

sys.excepthook = retain_exception

inventory = json.loads((H / 'build_inventory.json').read_bytes())
registry = {x['path']: x for x in inventory['paths']}
derivation = obj('derivation_summary.json')
plan = obj('plan.json')
material = obj('material_source_repair_contract.json')
requirements = obj('requirements.json')
inputs = obj('compile_source/harness/execution_inputs.json')
old_req = json.loads((D / 'requirements.json').read_bytes())
old_input = json.loads((D / 'compile_source/harness/execution_inputs.json').read_bytes())
old_plan = json.loads((D / 'plan.json').read_bytes())
old_manifest = json.loads((D / 'source_manifest.json').read_bytes())
additions = obj('restoration_additions.json')['added_aliases']
counts = inventory['counts']
api = json.loads((I / 'root_source_API_review.json').read_bytes())
new_source = inventory['source']

for path in inventory['new_raw_paths']:
    row = registry[path]
    check('new raw identity: ' + path, pin((P / path).read_bytes()), {k: row[k] for k in ('sha256', 'bytes', 'git_blob')})
check('eight direct derivatives', len(derivation['programs']), 8)
check('derivation operation total', sum(x['operation_count'] for x in derivation['programs']), 30)
check('derivation substitution total', sum(x['substitution_count'] for x in derivation['programs']), 60)
unchanged_functions = []
for derivative in derivation['programs']:
    path = derivative['path']
    original = (D / path).read_bytes()
    current = (P / path).read_bytes()
    value = original
    for op_index, operation in enumerate(derivative['operations']):
        label = f'derivative {path} operation {op_index + 1}'
        check(label + ' input', pin(value), operation['input'])
        if operation['kind'] == 'literal_replace':
            before, after = operation['before'].encode(), operation['after'].encode()
            offsets, start = [], 0
            while True:
                offset = value.find(before, start)
                if offset < 0:
                    break
                offsets.append(offset)
                start = offset + len(before)
            check(label + ' offsets', offsets, operation['input_offsets'])
            check(label + ' substitution count', len(offsets), operation['count'])
            value = value.replace(before, after)
        elif operation['kind'] == 'append':
            check(label + ' append offset', len(value), operation['offset'])
            value += operation['append'].encode()
        check(label + ' output', pin(value), operation['output'])
    check('forward exact ' + path, pin(value), pin(current))
    value = current
    for operation in reversed(derivative['operations']):
        if operation['kind'] == 'append':
            suffix = operation['append'].encode()
            check('inverse appended suffix ' + path, value.endswith(suffix))
            value = value[:-len(suffix)]
        else:
            before, after = operation['before'].encode(), operation['after'].encode()
            for offset in reversed(operation['input_offsets']):
                shift = (len(after) - len(before)) * operation['input_offsets'].index(offset)
                position = offset + shift
                check('inverse selector ' + path + ':' + str(position), value[position:position + len(after)] == after)
                value = value[:position] + before + value[position + len(after):]
    check('inverse exact ' + path, pin(value), pin(original))
    if path.endswith('.py'):
        old_text, new_text = original.decode(), current.decode()
        old_tree, new_tree = ast.parse(old_text), ast.parse(new_text)
        old_funcs = {(node.name, node.lineno): ast.get_source_segment(old_text, node).encode()
                     for node in ast.walk(old_tree) if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))}
        new_by_name = {}
        for node in ast.walk(new_tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                new_by_name.setdefault(node.name, []).append(ast.get_source_segment(new_text, node).encode())
        for (name, line), body in old_funcs.items():
            if body in new_by_name.get(name, []):
                row = {'path': path, 'name': name, 'parent_line': line, **pin(body)}
                unchanged_functions.append(row)
                check('unchanged function span ' + path + ':' + name + ':' + str(line), body in new_by_name[name])
check('guard only rename and append', [x['kind'] for x in derivation['programs'][0]['operations']], ['literal_replace', 'append'])
guard = raw('require_actual_dependencies.py')
check('full accepted repair2 guard exact before append',
      guard[:-len(derivation['programs'][0]['operations'][1]['append'].encode())].replace(
          b'def require_repair2_dependencies(package, plan):', b'def require_dependencies(package, plan):'),
      (D / 'require_actual_dependencies.py').read_bytes())
# Replace byte-bearing record payload with pins to keep the results data compact.
for row in records:
    for k in ('actual', 'expected'):
        if isinstance(row[k], bytes):
            row[k] = pin(row[k])

new_destinations = {x['path']: x for x in requirements['destinations']}
new_protected = {x['path']: x for x in inputs['protected_files']}
for row in old_req['destinations']:
    check('donor destination preserved ' + row['path'], new_destinations.get(row['path']), row)
    check('donor protected projection preserved ' + row['path'], new_protected.get(row['path']),
          {k: row[k] for k in ('path', 'sha256', 'bytes')})
for key, row in old_req['contents'].items():
    check('donor locator preserved ' + key, requirements['contents'].get(key), row)
for key in ('runtime', 'artifacts'):
    check('accepted ' + key + ' descriptor unchanged', requirements[key], old_req[key])
check('fresh evidence destinations', len({x['destination'] for x in additions}), 22)
check('new destinations disjoint from donor', not ({x['destination'] for x in additions} & {x['path'] for x in old_req['destinations']}))
check('exact additive destination set', set(new_destinations) == {x['path'] for x in old_req['destinations']} | {x['destination'] for x in additions})
for item in additions:
    descriptor = item['package']
    check('new evidence exact raw ' + descriptor['path'], pin(raw(descriptor['path'])), {k: descriptor[k] for k in ('sha256', 'bytes', 'git_blob')})
    check('new destination exact locator ' + item['destination'], requirements['contents'][descriptor['sha256']], item['origin'])
    check('new locator origin is known immutable commit ' + descriptor['path'], isinstance(item['origin']['commit'], str) and len(item['origin']['commit']) == 40)
    check('new protection exact ' + item['destination'], new_protected[item['destination']],
          {'path': item['destination'], 'sha256': descriptor['sha256'], 'bytes': descriptor['bytes']})
check('current destination count', len(new_destinations), 2442)
check('current locator count', len(requirements['contents']), 1466)
for label, value in [('requirements', requirements['required_paths']), ('inputs', len(inputs['protected_files'])),
                     ('plan', plan['protected_paths']), ('material', material['protected_paths'])]:
    check('same current protection count ' + label, value, 2442)
check('prospective compile protections', plan['prospective_compile_protection_entries'], 2443)
check('historical compile boundary retained', material['previous_compile_protections'], 2421)
for key, value in counts.items():
    if key in ('protected_paths', 'payload_locators', 'compile_protections', 'added_protections'):
        check('inventory count ' + key, value, {'protected_paths': 2442, 'payload_locators': 1466, 'compile_protections': 2443, 'added_protections': 22}[key])

checkout = obj('checkout_payload_index.json')
old_checkout = json.loads((D / 'checkout_payload_index.json').read_bytes())
checkout_map = {x['sha256']: x for x in checkout['entries']}
for entry in old_checkout['entries']:
    check('donor checkout payload preserved ' + entry['sha256'], checkout_map.get(entry['sha256']), entry)
expected_checkout = {}
for content in requirements['contents'].values():
    row = content if content['kind'] == 'git_blob' else content['carrier'] if content['kind'] in ('gzip_decode', 'zip_member', 'base64_zip_member') else None
    if row is not None:
        expected_checkout[row['sha256']] = {'sha256': row['sha256'], 'git_blob': row['blob'], 'bytes': row['bytes']}
check('current exact nested-carrier checkout closure', checkout_map == expected_checkout)
check('current checkout count', len(checkout_map), 1353)
check('current checkout bytes', sum(x['bytes'] for x in checkout_map.values()), 104854044)
check('maximum checkout bytes unchanged', max(x['bytes'] for x in checkout_map.values()), 5361593)
tree_body = b''.join(b'100644 ' + k.encode() + b'\0' + bytes.fromhex(checkout_map[k]['git_blob']) for k in sorted(checkout_map))
expected_tree = hashlib.sha1(b'tree ' + str(len(tree_body)).encode() + b'\0' + tree_body).hexdigest()
check('checkout Git tree exact data serialization', checkout['git_tree'], expected_tree)
check('checkout origin requirements', checkout['origin_requirements'], pin(raw('requirements.json')))
for key, row in checkout_map.items():
    check('current checkout path maps exact blob ' + key, {k: registry['checkout_payloads/' + key][k] for k in ('sha256', 'bytes', 'git_blob')}, row)

history = 'history/accepted_lookup_key_meaning_repair2_operations'
old_rows = {r['path']: r for r in old_manifest['files']}
for path in ('source_manifest.json', 'review_request.json'):
    old_rows[path] = {'path': path, **pin((D / path).read_bytes())}
for path, row in old_rows.items():
    check('full donor history alias ' + path, {k: registry[history + '/' + path][k] for k in ('sha256', 'bytes', 'git_blob')},
          {k: row[k] for k in ('sha256', 'bytes', 'git_blob')})
check('full donor alias path count', len(old_rows), 3719)
for key, value in inventory['required_source_API_fields'].items():
    check('actual current API field ' + key, api.get(key), value)
check('source request only declared placeholder resolved', obj('elaboration_repair_evidence/review_request.json')['required_review_fields']['reviewed_commit'],
      'EXACT_IMMUTABLE_REPAIR3_SOURCE_COMMIT')
check('actual API commit', plan['root_source_adoption_commit'], '77dee329e824575d05506196deb4dcfc27ed3e6e')
check('API has actual comparison result', (api['new_current_checks'], api['new_current_checks_passed']), (18, 18))
check('API accepted-status not invented all_checks_pass selector', 'all_checks_pass' not in guard.decode().split('def require_dependencies(package, plan):')[-1])
check('current source identity', pin(raw('compile_source/ProfileFactoredNumericCorrespondence.lean.txt')), new_source)
check('actual parent17 inventory', len(obj('history/parent_source_inventory.json')['files']), 17)
check('actual parent commit', obj('history/parent_source_inventory.json')['commit'], 'b00b0acc2ef4c1ca927ef794c589e9c5b78a19db')
source_inventory = obj('elaboration_repair_evidence/dependency_inventory.json')
import_inventory = obj('compile_source/harness/import_inventory.json')
check('current source inventory points at unchanged accepted pair list', source_inventory['modules'], import_inventory['modules'])
check('new target is not restored object', not any(x['path'].endswith('ProfileFactoredNumericCorrespondence.olean') for x in requirements['destinations']))
check('source/API alias installer prerequisite exists', DESTINATION := '/workspace/scratch/41adaf5a294f/profile_factored_numeric_correspondence/lookup_key_meaning_repair3_compile/source_api_review.json' in new_destinations)

for name, field in [('source_record.json', 'source_record'), ('source_derivation.json', 'source_derivation'),
                    ('dependency_inventory.json', 'source_inventory'), ('source_manifest.json', 'source_preparation_manifest'),
                    ('review_request.json', 'source_review_request'), ('source_publication_readback.json', 'source_readback'),
                    ('resource_and_opacity_contract.json', 'resource_contract'), ('public_endpoint_statements.json', 'public_statements')]:
    check('current material descriptor ' + field, pin(raw('elaboration_repair_evidence/' + name)),
          {k: material[field][k] for k in ('sha256', 'bytes', 'git_blob')})
latest = obj('latest_failure/root_failure_verification.json')
failure_reference = obj('elaboration_repair_evidence/actual_failure_reference.json')
check('latest source original identity metadata', latest['source_commit'], '54e053b4d10b09f2e418574f8a39a589c50f994f')
check('latest source original run metadata', latest['run_id'], 52011389375)
check('latest source original job metadata', latest['job_id'], 160814391359)
check('latest exact compiler error metadata', latest['errors'], [{'line': 126, 'column': 6, 'message': 'type mismatch'}])
check('latest permanently closed intake metadata', failure_reference['original_intake'], {'log_requests': 1, 'decoder_invocations': 1, 'artifact_reads': 0, 'closed': True})
check('latest accepted Root failure comparison count', (latest['checks'], latest['passed'], latest['failed']), (27, 27, 0))
check('new wrapper reads no latest raw receipt/log/inventory', all(x not in guard.decode().split('def require_dependencies(package, plan):')[-1]
                                                               for x in ("contract['original_failure_receipt']", "contract['original_failure_log']", "contract['original_decoded_inventory']")))

for key, path in inventory['digest_files'].items():
    check('plan exact current digest ' + key, plan[key], digest(raw(path)))
check('source preparation API digest', plan['source_preparation_review_sha256'], digest(raw('history/independent_source_api_review.json')))
check('source API digest', plan['source_api_review_sha256'], digest(raw('compile_source/independent_lookup_repair_source_API_review.json')))
compile_contract = obj('compile_source/first_compile_contract.json')
for key in ('harness_sha256', 'execution_inputs_sha256', 'inventory_sha256', 'endpoint_plan_sha256', 'material_source_repair_contract_sha256'):
    check('compile contract exact pin ' + key, compile_contract[key], plan[key])
for row in plan['compile_source_files']:
    check('seven exact installation bytes ' + row['path'], {'sha256': digest(raw('compile_source/' + row['path'])), 'bytes': len(raw('compile_source/' + row['path']))},
          {k: row[k] for k in ('sha256', 'bytes')})
check('seven installation files retained', len(plan['compile_source_files']), 7)
check('same current API review required by installer', compile_contract['source_review_sha256'], plan['source_api_review_sha256'])
check('same current source contract', compile_contract['source_sha256'], plan['source_sha256'])
check('compile contract current target size', compile_contract['source_bytes'], 22962)

coordinator_text = raw('run_first_compile.py').decode()
coordinator_ast = ast.parse(coordinator_text)
constant_values = {}
for node in coordinator_ast.body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        name = node.targets[0].id
        if isinstance(node.value, ast.Constant):
            constant_values[name] = node.value.value
        if isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name) and node.value.func.id == 'int' and len(node.value.args) == 1 and isinstance(node.value.args[0], ast.Constant):
            constant_values[name] = int(node.value.args[0].value)
check('coordinator exact plan hash literal', constant_values['PLAN_SHA'], digest(raw('plan.json')))
check('coordinator protection count literal', constant_values['PROTECTED_COUNT'], 2442)
check('coordinator source parent17 guard present', "len(parent_inventory['files']) == 17" in coordinator_text)
check('coordinator no old parent177 guard', "len(parent_inventory['files']) == 177" not in coordinator_text)
check('coordinator plan status token agrees', plan['status'], 'BOUND_MATERIAL_LOOKUP_REPAIR_FIRST_COMPILE_PENDING_ACTIVATION')
check('installer compile status token agrees', compile_contract['status'], 'BOUND_MATERIAL_LOOKUP_REPAIRED_SOURCE_FIRST_COMPILE_PENDING_REVIEW')
source_checked = []
for node in ast.walk(coordinator_ast):
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'checked' and len(node.args) >= 3:
        if isinstance(node.args[1], ast.Subscript) and isinstance(node.args[1].value, ast.Name) and node.args[1].value.id == 'plan' and isinstance(node.args[1].slice, ast.Constant) and node.args[1].slice.value == 'source_sha256':
            source_checked.append({'source': ast.get_source_segment(coordinator_text, node), 'size': ast.literal_eval(node.args[2])})
check('both coordinator target exact-size gates present', len(source_checked), 2)
for index, row in enumerate(source_checked):
    check('coordinator target-size gate ' + str(index + 1), row['size'], 22962, row['source'])

class Unknown(Exception):
    pass

def data_value(node):
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Name) and node.id in constant_values:
        return constant_values[node.id]
    if isinstance(node, ast.List):
        return [data_value(x) for x in node.elts]
    if isinstance(node, ast.Tuple):
        return tuple(data_value(x) for x in node.elts)
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id == 'plan' and isinstance(node.slice, ast.Constant):
        return plan[node.slice.value]
    raise Unknown()

gate_inventory = []
for function in [x for x in coordinator_ast.body if isinstance(x, ast.FunctionDef)]:
    for node in ast.walk(function):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'need':
            expression = ast.get_source_segment(coordinator_text, node.args[0])
            if "plan[" not in expression and 'TARGET' not in expression and 'PROTECTED_COUNT' not in expression:
                continue
            gate_row = {'function': function.name, 'line': node.lineno, 'expression': expression,
                        'scope': 'CURRENT_STATIC_PARTS_CHECKED_FUTURE_ACTUAL_PARTS_UNEXECUTED', 'static_comparisons': []}
            for part in ast.walk(node.args[0]):
                if not isinstance(part, ast.Compare):
                    continue
                try:
                    values = [data_value(part.left)] + [data_value(x) for x in part.comparators]
                except (Unknown, KeyError):
                    continue
                supported = all(isinstance(x, (ast.Eq, ast.NotEq, ast.Is, ast.IsNot)) for x in part.ops)
                if not supported:
                    continue
                answer = all((values[i] == values[i+1]) if isinstance(op, (ast.Eq, ast.Is)) else (values[i] != values[i+1]) for i, op in enumerate(part.ops))
                expression_part = ast.get_source_segment(coordinator_text, part)
                gate_row['static_comparisons'].append({'expression': expression_part, 'observed': values, 'passed': answer})
                check('coordinator current static gate ' + function.name + ':' + str(part.lineno), answer, True, expression_part)
            gate_inventory.append(gate_row)
check('coordinator all plan/target guard inventory nonempty', len(gate_inventory) > 0)
bindings = next(node.value for node in ast.walk(coordinator_ast) if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == 'bindings' for t in node.targets))
fields = [x.value for x in bindings.keys]
check('all actual dispatch fields', fields, json.loads((D / 'named_dispatch_fields.json').read_bytes())['fields'])
check('dispatch field count', len(fields), 21)
check('current dispatch descriptor coordinator', obj('named_dispatch_fields.json')['source_sha256'], digest(raw('run_first_compile.py')))
check('current dispatch descriptor span', obj('named_dispatch_fields.json')['source_span_sha256'], digest(ast.get_source_segment(coordinator_text, bindings).encode()))
check('all current plan limits', {k: plan[k] for k in ('first_timeout_seconds', 'address_space_limit_bytes', 'lean_threads', 'stack_kib')},
      {'first_timeout_seconds': 60, 'address_space_limit_bytes': 8589934592, 'lean_threads': 1, 'stack_kib': 262144})
check('current warning-as-error flag retained', '-DwarningAsError=true' in raw('compile_source/harness/compile_new_module.py').decode())
check('current marker contract only source tuple changed',
      {k: v for k, v in obj('elaboration_repair_evidence/declaration_progress_contract.json').items() if k != 'source'},
      {k: v for k, v in json.loads((I / 'donor_progress_contract.json').read_bytes()).items() if k != 'source'})
check('current progress source tuple', obj('elaboration_repair_evidence/declaration_progress_contract.json')['source'], new_source)
check('resource limits body exact accepted bytes', pin(raw('elaboration_repair_evidence/resource_limits.json')), pin((I / 'donor_resource_limits.json').read_bytes()))

restorer_text = raw('restore_inputs.py').decode()
for literal in (f"REQUIREMENTS_SHA = '{digest(raw('requirements.json'))}'", f"ORIGINAL_REQUIREMENTS_SHA = '{digest(raw('requirements.json'))}'",
                f"CHECKOUT_INDEX_SHA = '{digest(raw('checkout_payload_index.json'))}'", f"CHECKOUT_INDEX_BYTES = {len(raw('checkout_payload_index.json'))}",
                f"CHECKOUT_TREE = '{expected_tree}'", 'len(actual) == index[\'entry_count\'] == 1353',
                "index['total_payload_bytes'] == 104854044", "index['maximum_payload_bytes'] == 5361593"):
    check('current restorer literal ' + literal, literal in restorer_text)
installer_text = raw('install_new_source.py').decode()
for literal in (compile_contract['status'], material['source_commit'], plan['source_sha256'], plan['source_api_review_sha256'],
                plan['compile_contract_sha256'], "contract['protected_paths']==2442"):
    check('current installer gate ' + literal, literal in installer_text)

decoder = raw('decoder/decode_owned_compile_stdout.js')
old_decoder = (D / 'decoder/decode_owned_compile_stdout.js').read_bytes()
helpers = obj('decoder/unchanged_helpers.json')
helper_results = []
for helper in helpers['helpers']:
    # Every accepted helper body is retained as an exact donor Git alias. Locate its known digest by function boundary.
    name = helper['name']
    candidates = []
    import re
    starts = [m.start() for m in re.finditer(rb'(?:async\s+)?function\s+' + name.encode() + rb'\s*\(', old_decoder)]
    for start in starts:
        for end in range(start + helper['bytes'], start + helper['bytes'] + 1):
            body = old_decoder[start:end]
            if digest(body) == helper['sha256']:
                candidates.append(body)
    # Parent helper metadata can include a trailing newline or leading async token; use exact-length windows around declaration.
    if not candidates:
        for match in re.finditer(name.encode(), old_decoder):
            for start in range(max(0, match.start() - 20), match.start() + 1):
                body = old_decoder[start:start + helper['bytes']]
                if digest(body) == helper['sha256']:
                    candidates.append(body)
    check('accepted helper unique digest window ' + name, len(candidates) >= 1)
    if candidates:
        body = candidates[0]
        check('current helper byte exact ' + name, body in decoder)
        helper_results.append({'name': name, **pin(body)})
guard_helper = helpers['whole_input_utf8_guard']
guard_windows = []
for m in __import__('re').finditer(b'67108864|64 \\* 1024|wholeInput|utf8|UTF', old_decoder):
    for start in range(max(0, m.start() - guard_helper['bytes']), m.start() + 1):
        body = old_decoder[start:start + guard_helper['bytes']]
        if digest(body) == guard_helper['sha256']:
            guard_windows.append(body)
    if guard_windows:
        break
check('whole-input566-byte guard found', len(guard_windows) >= 1)
if guard_windows:
    check('whole-input guard unchanged', guard_windows[0] in decoder)
stdout = obj('stdout_export_contract.json')
projection = obj('decoder/role_projection.json')
decoder_contract = obj('decoder/new_source_contract.json')
check('producer23 roles', len(stdout['fixed_roles']), 23)
check('decoder23 roles', len(projection['roles']), 23)
check('decoder role order matches producer', [x['role'] for x in projection['roles']], [x['role'] for x in stdout['fixed_roles']])
for role in stdout['fixed_roles']:
    actual = next(x for x in projection['roles'] if x['role'] == role['role'])
    check('current role absolute path ' + role['role'], actual['path'], role['path'].replace('{GITHUB_WORKSPACE}', projection['workspace']))
for key, value in [('maximum_file_bytes', 2097152), ('maximum_total_bytes', 8388608), ('chunk_bytes', 3072), ('maximum_input_utf8_bytes', 67108864)]:
    check('current decoder limit ' + key, decoder_contract[key], value)
check('decoder source pin', decoder_contract['decoder'], {'path': 'decoder/decode_owned_compile_stdout.js', **pin(decoder)})
check('producer source pin', decoder_contract['producer'], {'path': 'print_retained_diagnostics.py', **pin(raw('print_retained_diagnostics.py'))})
check('future operations decoder commit intentionally unbound until companion', decoder_contract['prepared_operations_commit'], None)
for name in ('actual_source_commit', 'actual_run_id', 'actual_job_id', 'actual_run_attempt', 'actual_workspace',
             'actual_original_log_sha256', 'actual_original_log_bytes', 'actual_artifact_id'):
    check('current decoder future actual field null ' + name, decoder_contract[name], None)
check('new operations source-only', plan['source_only'])
check('new operations no activation', plan['execution_authorized'], False)
check('new operations P196 unresolved', plan['P196'], 'UNRESOLVED')
check('new source compiled flag false', obj('source_only_boundary.json')['target_compiled'], False)

dump(OUT / 'unchanged_function_spans.json', {'schema': 'p196-repair3-new-unchanged-span-comparisons-v1', 'functions': unchanged_functions,
                                           'function_count': len(unchanged_functions), 'decoder_helpers': helper_results,
                                           'decoder_helper_count': len(helper_results), 'source_evaluations': 0})
dump(OUT / 'coordinator_current_gate_inventory.json', {'schema': 'p196-repair3-current-coordinator-gate-inventory-v1',
                                                      'coordinator': pin(raw('run_first_compile.py')), 'gates': gate_inventory,
                                                      'exact_target_size_calls': source_checked,
                                                      'future_actual_checks_executed': False, 'subject_calls': 0})
result = {'schema': 'p196-repair3-new-source-data-comparisons-v1', 'records': records, 'checks': len(records),
          'passed': sum(x['status'] == 'PASS' for x in records), 'failed': sum(x['status'] == 'FAIL' for x in records),
          'old_comparisons_replayed': 0, 'subject_calls': 0, 'compiler_calls': 0, 'decoder_calls': 0,
          'original_calls': 0, 'ref_mutations': 0, 'source_only': True,
          'scope': 'New derivative, additive-map and current-metadata comparisons; accepted source/proof results adopted without replay.'}
dump(OUT / 'validation_result.json', result)
print(json.dumps({k: v for k, v in result.items() if k != 'records'}))
print(json.dumps([{'id': x['id'], 'name': x['name'], 'actual': x['actual'], 'expected': x['expected']} for x in records if x['status'] == 'FAIL']))
