#!/usr/bin/env python3
"""Reproduce bounded author DATA checks only: bytes, JSON, strings and graph identity.

No Lean, compiler, controller, model, project helper, network or subprocess is used.
Usage: python3 AUTHOR_DATA_CHECKER.py PACKET REPORT.json
The packet may be partially materialized exactly as AUTHOR_DATA_INPUTS.json says.
Unmaterialized original bodies are covered by saved full readback plus raw Git rows,
not claimed as new whole-body reads.
"""
import hashlib
import json
import pathlib
import re
import sys

SOURCE = 'OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport.lean.txt'
PROVIDER_SOURCE = 'OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt'
ORIGINAL = '476fb9f5c6640ba23825a4c68a2bfc815d1fb1cf'
PROVIDER = 'd83c83c857fe4a57c31ea5ef278da8003885bf6b'
NAMES = ['future_prefix_zero', 'future_zero_pair', 'future_sixteenth_nine', 'incoming_nine_bound']
PIN_KEYS = ('bytes', 'sha256', 'git_blob_sha1', 'mode')

def fingerprint(value):
    data = value.encode('utf-8') if isinstance(value, str) else value
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False)

def declarations(source):
    starts = list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)', source))
    result = {}
    for index, match in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(source)
        text = source[match.start():end]
        marker = text.find(' := by')
        result[match.group(1)] = {'start': match.start(), 'end': end, 'text': text,
                                 'header': text[:marker] if marker >= 0 else text,
                                 'proof_offset': marker + len(' := by') if marker >= 0 else None}
    return result

def telescope(type_text):
    index = 0
    binders = []
    while True:
        while index < len(type_text) and type_text[index].isspace():
            index += 1
        if index >= len(type_text) or type_text[index] != '(':
            break
        start = index
        depth = 0
        while index < len(type_text):
            char = type_text[index]
            index += 1
            if char == '(':
                depth += 1
            elif char == ')':
                depth -= 1
                if depth == 0:
                    break
        group = type_text[start + 1:index - 1]
        name, kind = group.split(':', 1)
        binders.append((name.strip(), kind.strip()))
    return binders, type_text[index:]

def verify(packet):
    records = []
    files = {}
    def check(name, passed):
        records.append({'name': name, 'passed': bool(passed)})
        if not passed:
            raise ValueError(name)
    def read(name):
        if name not in files:
            files[name] = (packet / name).read_bytes()
        return files[name]
    def text(name):
        return read(name).decode('utf-8')
    def obj(name):
        return json.loads(text(name))
    def pins(row):
        return {key: row[key] for key in PIN_KEYS}

    check('sha256_empty_vector', fingerprint(b'')['sha256'] == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855')
    check('sha256_abc_vector', fingerprint(b'abc')['sha256'] == 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad')
    recipe = obj('AUTHOR_DATA_INPUTS.json')
    check('recipe_is_author_only', recipe['status'] == 'AUTHOR_DATA_INPUT_RECIPE_NOT_INDEPENDENT_REVIEW')
    check('recipe_unique_paths', len(recipe['rows']) == len({row['file'] for row in recipe['rows']}))
    for row in recipe['rows']:
        check('whole_current_recipe_body:' + row['file'], fingerprint(read(row['file'])) == pins(row))

    raw = obj('RAW_BOUND_INPUT_IDENTITIES.json')
    original_tree = {row['path']: row for row in raw['original_packet']['tree'] if row['type'] == 'blob'}
    provider_tree = {row['path']: row for row in raw['repair_packet']['tree'] if row['type'] == 'blob'}
    check('actual_original_commit', raw['original_commit']['sha'] == ORIGINAL)
    check('actual_original_whole_tree', raw['original_commit']['tree']['sha'] == 'f50561caf61f3883704c9d26a4c18dd1b0a457eb')
    check('actual_original_packet', raw['original_packet']['sha'] == '0abb270acde296d9975184389d030cd66759dd5c')
    check('actual_provider_commit', raw['repair_commit']['sha'] == PROVIDER)
    check('actual_provider_sole_failure_parent', [p['sha'] for p in raw['repair_commit']['parents']] == ['b12865accda83f91cac2cdaa06e65a5f2dc1d9c2'])
    check('actual_provider_packet', raw['repair_packet']['sha'] == '4e84c1ecf48c325914427e9a99176c148e811c73')
    check('actual_original120_and_provider15', len(original_tree) == 120 and len(provider_tree) == 15)
    historical = obj('ORIGINAL_COMPLETE_READBACK.json')
    check('historical_full_readback_candidate', historical['candidate']['commit'] == ORIGINAL and historical['candidate']['packet_tree'] == raw['original_packet']['sha'])
    original_rows = historical['current_body_bindings']
    check('historical_readback_all120_rows', len(original_rows) == 120 and {r['path'] for r in original_rows} == set(original_tree))
    whole_rows = obj('compatibility/COMPLETE_ORIGINAL_INPUT_IDENTITIES.json')['local_whole_rows']
    check('original_whole_coverage_exact31', len(whole_rows) == 31)
    all_expected = {}
    for row in original_rows:
        actual = original_tree[row['path']]
        check('original_immutable_mode_size_blob:' + row['path'], (actual['mode'], actual['size'], actual['sha']) == (row['mode'], row['bytes'], row['git_blob_sha1']))
        all_expected['original/' + row['path']] = pins(row)
    for row in whole_rows:
        path = 'original/' + row['file']
        check('whole_original_retained:' + row['file'], fingerprint(read(path)) == all_expected[path] == pins(row))
    for row in raw['repair_local_rows']:
        actual = provider_tree[row['path']]
        path = 'provider_seventeenth/' + row['path']
        check('whole_provider_retained:' + row['path'], fingerprint(read(path)) == pins(row))
        check('provider_immutable_mode_size_blob:' + row['path'], (actual['mode'], actual['size'], actual['sha']) == (row['mode'], row['bytes'], row['git_blob_sha1']))
        all_expected[path] = pins(row)
    for row in recipe['rows']:
        if row['file'] in all_expected:
            check('recipe_and_inherited_identity:' + row['file'], pins(row) == all_expected[row['file']])
        all_expected[row['file']] = pins(row)

    original = text('original/' + SOURCE)
    current = text(SOURCE)
    old_provider = text('provider_seventeenth/prior/FailedSource.lean.txt')
    new_provider = text('provider_seventeenth/' + PROVIDER_SOURCE)
    before_decl, after_decl = declarations(original), declarations(current)
    provider_before, provider_after = declarations(old_provider), declarations(new_provider)
    operations = obj('REPAIR_OPERATIONS.json')
    check('original_source_pin', fingerprint(original) == operations['source_before'])
    check('current_source_pin', fingerprint(current) == operations['source_after'])
    check('unchanged_audit_pin', fingerprint(read('FullTypeAudit.lean.txt')) == operations['audit_unchanged'])
    check('exact_five_operations', len(operations['operations']) == 5)
    check('four_exact_copies_then_one_local_operation', [op['declaration'] for op in operations['operations']] == NAMES + ['future_eighteenth_filter'])
    check('all35_headers_unchanged', len(before_decl) == 35 and {n:d['header'] for n,d in before_decl.items()} == {n:d['header'] for n,d in after_decl.items()})
    for name in before_decl:
        check('unchanged_declaration_header:' + name, before_decl[name]['header'] == after_decl[name]['header'])
    forwarded = original.encode()
    descending = sorted(operations['operations'], key=lambda op: op['start_utf8'], reverse=True)
    for op in descending:
        start, end = op['start_utf8'], op['end_utf8']
        check('exact_original_span:' + op['declaration'], original.encode()[start:end] == op['before'].encode())
        check('original_location:' + op['declaration'], original.encode()[:start].decode().count('\n') + 1 == op['original_line'])
        forwarded = forwarded[:start] + op['after'].encode() + forwarded[end:]
    check('complete_forward_is_current', forwarded == current.encode())
    backward = current
    for op in reversed(descending):
        check('unique_reverse_span:' + op['declaration'], backward.count(op['after']) == 1)
        backward = backward.replace(op['after'], op['before'], 1)
    check('complete_inverse_is_original476', backward == original)
    for index, name in enumerate(NAMES):
        op = operations['operations'][index]
        provider = provider_after[name]
        check('signature_equal_current_provider:' + name, before_decl[name]['header'] == provider['header'] == op['source_header'])
        proof = provider['text'][provider['proof_offset']:].rstrip('\n')
        check('exact_provider_private_body:' + name, op['after'] == proof and fingerprint(proof) == op['provider_proof'])
        check('exact_current_private_body:' + name, after_decl[name]['text'][after_decl[name]['proof_offset']:].rstrip('\n') == proof)
        check('provider_commit_binding:' + name, op['provider_commit'] == PROVIDER and op['provider_source'] == PROVIDER_SOURCE)
    fifth = operations['operations'][4]
    three_changes = '  change carry B (L + 1) = 0 at hB0\n  change carry B 17 = 0 at hBl17\n  change carry C 17 = 0 at hCl17\n'
    check('fifth_only_three_local_changes', fifth['after'].replace(three_changes, '', 1) == fifth['before'])
    filter_text = after_decl['future_eighteenth_filter']['text']
    check('fifth_definition_B_exact', '  let B := nextColumns q L\n' in filter_text)
    check('fifth_definition_C_exact', '  let C := nextColumns B (L + 1)\n' in filter_text)
    for variable, old_type, normalized in [
        ('hB0', 'carry (nextColumns q L) (L + 1) = 0', 'carry B (L + 1) = 0'),
        ('hBl17', 'carry (nextColumns q L) 17 = 0', 'carry B 17 = 0'),
        ('hCl17', 'carry (nextColumns (nextColumns q L) (L + 1)) 17 = 0', 'carry C 17 = 0')]:
        check('old_existing_alias_hypothesis:' + variable, '(' + variable + ' : ' + old_type + ')' in before_decl['future_eighteenth_filter']['header'])
        check('explicit_definitionally_equal_change:' + variable, '  change ' + normalized + ' at ' + variable + '\n' in filter_text)
    check('local_B_rewrite_uses_normalized_hypothesis', 'rw [hBl17] at ec17' in filter_text)
    check('local_C_rewrite_uses_normalized_hypothesis', 'rw [hCl17] at ed17' in filter_text)

    scope = obj('SOURCE_SCOPE.json')
    types = obj('PUBLIC_TYPES.json')
    old_types = obj('original/PUBLIC_TYPES.json')
    old_import_types = obj('provider_seventeenth/prior/PUBLIC_TYPES.json')
    new_import_types = obj('provider_seventeenth/PUBLIC_TYPES.json')
    endpoint = scope['endpoint'].split('.')[-1]
    public_marker = 'theorem ' + endpoint
    check('entire_public_statement_and_proof_suffix_byte_exact', current[current.index(public_marker):] == original[original.index(public_marker):])
    check('literal_audit_complete_bytes_unchanged', read('FullTypeAudit.lean.txt') == read('original/FullTypeAudit.lean.txt'))
    source_type = current.split(public_marker, 1)[1].split(' := by', 1)[0]
    audit_type = text('FullTypeAudit.lean.txt').split('example', 1)[1].split(' := by', 1)[0]
    check('complete_source_type_including_LF', source_type == types['complete_source_type'] == old_types['complete_source_type'])
    check('complete_literal_audit_type_including_LF', audit_type == types['complete_literal_audit_type'] == old_types['complete_literal_audit_type'])
    check('full_imported_source_type_compatible', old_import_types['complete_source_type'] == new_import_types['complete_source_type'] == old_types['prior_complete_source_type'])
    check('full_imported_literal_audit_compatible', old_import_types['complete_literal_audit_type'] == new_import_types['complete_literal_audit_type'] == old_types['prior_complete_literal_audit_type'])
    check('all36_imported_declaration_headers_compatible', len(provider_before) == 36 and {n:d['header'] for n,d in provider_before.items()} == {n:d['header'] for n,d in provider_after.items()})
    check('imported_audit_whole_identity_compatible', fingerprint(read('provider_seventeenth/FullTypeAudit.lean.txt'))['sha256'] == old_import_types['audit']['sha256'] == new_import_types['audit']['sha256'])
    names = ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
    binders, conclusion = telescope(source_type)
    audit_binders, audit_conclusion = telescope(audit_type)
    check('original17_exact_binder_names', [name for name, _ in binders] == names)
    check('original14_proof_premises', len([name for name, _ in binders if name not in {'t','d','L'}]) == 14)
    check('same_literal_audit_telescope', binders == audit_binders)
    implications = conclusion.split('\n    (', 1)[0]
    check('original_five_branch_implications', implications.count('→') == 5)
    check('same_five_audit_implications', audit_conclusion.split('\n    (', 1)[0] == implications)
    check('no_added_public_premise', scope['new_public_premises'] == 0 and scope['original_binders'] == 17 and scope['original_premises'] == 14 and scope['conclusion_implications'] == 5)
    check('sole_import_unchanged', re.findall(r'^import\s+(\S+)', current, re.M) == re.findall(r'^import\s+(\S+)', original, re.M) == [new_import_types['module']])
    check('all_options_unchanged', re.findall(r'^set_option[^\n]*', current, re.M) == re.findall(r'^set_option[^\n]*', original, re.M))
    check('no_unqualified_output_name', not re.search(r'(?<![A-Za-z0-9_.])output\b', current))
    check('no_sorry_admit_axiom_native_decide', not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', current))

    copies = obj('CURRENT_COPY_BINDINGS.json')
    historical_copies = obj('original/EXACT_COPIES.json')['copies']
    check('all30_copy_records', len(copies['rows']) == len(historical_copies) == 30)
    check('four_repaired_twenty_six_unchanged', sum(r['uses_repaired_provider'] for r in copies['rows']) == 4)
    for row in copies['rows']:
        fragment = current.encode()[row['current_start_utf8']:row['current_end_utf8']]
        provider = read(row['provider_file'])
        counterpart = provider[row['provider_start_utf8']:row['provider_end_utf8']]
        check('whole_copied_declaration:' + row['name'], fragment == counterpart and fingerprint(fragment) == row['identity'])
        check('exact_copy_header:' + row['name'], after_decl[row['name']]['header'] == (provider_after if row['uses_repaired_provider'] else provider_before)[row['name']]['header'])
    for row in historical_copies:
        fragment = original.encode()[row['current_start_utf8']:row['current_end_utf8']]
        counterpart = old_provider.encode()[row['provider_start_utf8']:row['provider_end_utf8']]
        check('historical_copy_preserved:' + row['name'], fragment == counterpart and fingerprint(fragment) == row['identity'])
    apis = obj('original/API_BINDINGS.json')
    header_reads = 0
    for row in apis['headers']:
        path = 'original/' + row['provider_file']
        check('API_provider_current_locator:' + row['name'], path in all_expected)
        check('API_provider_identity:' + row['name'], all_expected[path] == row['provider_identity'])
        check('API_header_identity:' + row['name'], fingerprint(row['header']) == row['header_identity'])
        if path in {r['file'] for r in recipe['rows']}:
            data = read(path); start = row['provider_utf8_start']
            check('whole_API_header_span:' + row['name'], data[start:start + row['header_identity']['bytes']].decode() == row['header'])
            header_reads += 1

    closure = obj('EXACT_SOURCE_CLOSURE.json')
    old_closure = obj('original/EXACT_SOURCE_CLOSURE.json')
    check('historical_closure_exact_graph', closure['graph'] == old_closure['graph'] and closure['accepted_graph'] == old_closure['accepted_graph'])
    check('historical54_accepted_records_unchanged', len(closure['accepted_records']) == 54 and closure['accepted_records'] == old_closure['accepted_records'])
    check('historical_pending_records_unchanged', closure['historical_pending_targets'] == old_closure['pending_targets'])
    check('exact_scope54_plus4_plus1', [closure[k] for k in ['accepted_inputs','pending_dependencies','new_modules','endpoints','total_nodes','project_edges','standard_edges']] == [54,4,1,1,59,96,5])
    graph = dict(closure['graph'])
    check('graph59_nodes', len(graph) == 59)
    check('graph96_project_edges', sum(x.startswith('P196.') for values in graph.values() for x in values) == 96)
    check('graph5_Std_edges', sum(x == 'Std' for values in graph.values() for x in values) == 5)
    reached, active = set(), set()
    def visit(module):
        if module == 'Std':
            return
        check('graph_member:' + module, module in graph)
        if module in reached:
            return
        check('graph_acyclic:' + module, module not in active)
        active.add(module)
        for dependency in graph[module]:
            visit(dependency)
        active.remove(module); reached.add(module)
    visit(scope['module'])
    check('entire59_reachable', reached == set(graph))
    check('unchanged_topological_order', closure['topological_order'] == old_closure['topological_order'])
    positions = {name:index for index,name in enumerate(closure['topological_order'])}
    for module, imports in graph.items():
        check('topological_predecessors:' + module, all(dependency == 'Std' or positions[dependency] < positions[module] for dependency in imports))
    selected = closure['selected_pending_sources']
    check('exact4_selected_pending_modules', [r['module'] for r in selected] == [r['module'] for r in old_closure['pending_targets']])
    for record in selected:
        old = old_closure['pending_targets'][record['historical_pending_record_index']]
        check('selected_pending_not_admitted:' + record['module'], record['native_admission'] is None and record['object'] is None)
        for kind in ['source', 'audit']:
            file = record[kind + '_file']
            check('selected_' + kind + '_locator:' + record['module'], file in all_expected)
            check('selected_' + kind + '_identity:' + record['module'], all_expected[file] == pins(record[kind]))
        if record['module'] == new_import_types['module']:
            check('selected_repaired_Seventeenth', record['selected_source_commit'] == PROVIDER and record['source_file'] == 'provider_seventeenth/' + PROVIDER_SOURCE)
            check('selected_repaired_same_full_types', record['complete_source_type'] == new_import_types['complete_source_type'] and record['complete_literal_audit_type'] == new_import_types['complete_literal_audit_type'])
        else:
            check('other_pending_descriptor_unchanged:' + record['module'], record['source'] == old['source'] and record['audit'] == old['audit'])
    for kind in ['source','audit']:
        row = closure['current_target']
        check('current_target_' + kind + '_identity', fingerprint(read(row[kind + '_file'])) == pins(row[kind]))

    failure = obj('ORIGINAL_FAILURE_PROVENANCE.json')
    run = obj(failure['run_file'])
    log = text(failure['compile_log_file'])
    check('actual_Seventeenth_failed_head', run['source_commit'] == failure['actual_failed_head'] == 'b496fe94715f2c634f7a104bd5d25d176bedacca')
    check('actual_failure_scope_not_Eighteenth', run['status'] == 'failed' and all(stage['module'] != scope['module'] for stage in run['stages']))
    check('no_current_Eighteenth_failure_claim', failure['current_Eighteenth_native_attempt'] is None and failure['current_Eighteenth_failure_observed'] is False)
    for key in ['source','compile_log','run']:
        check('complete_actual_failure_' + key, fingerprint(read(failure[key + '_file'])) == pins(failure[key]))
    last_stage = run['stages'][-1]
    check('observed_Seventeenth_compile_failure', last_stage['module'] == new_import_types['module'] and last_stage['stage'] == 'compile' and last_stage['returncode'] == 1)
    check('observed_exact_failed_log_hash', last_stage['log_sha256'] == failure['compile_log']['sha256'])
    check('observed_failed_recovery_sorryAx_preserved', 'sorryAx' in log)
    errors = [(int(m.group(1)), m.group(2)) for m in re.finditer(r'\.lean:(\d+):\d+: error: ([^\n]+)', log)]
    for name in NAMES:
        declaration = provider_before[name]
        low = old_provider[:declaration['start']].count('\n') + 1
        high = old_provider[:declaration['end']].count('\n')
        check('actual_diagnostic_for_copied_helper:' + name, any(low <= line <= high for line, _ in errors))

    compatibility = obj('DEPENDENCY_COMPATIBILITY.json')
    check('compatibility_is_author_not_peer', compatibility['source_author'] == 'root/uniform_gluing' and compatibility['independent_source_approval'] is None and compatibility['native_approval'] is None)
    check('compatibility_exact_imported_contract', compatibility['complete_source_type'] == new_import_types['complete_source_type'] and compatibility['complete_literal_audit_type'] == new_import_types['complete_literal_audit_type'])
    claim = obj('SOURCE_OWNERSHIP.json')
    old_claim = obj('original/SOURCE_OWNERSHIP.json')
    check('current_author_identified', claim['source_author'] == old_claim['source_author'] == 'root/uniform_gluing')
    check('fence2_parent_report_not_fabricated_claim', claim['current_fence_reported_by_Root'] == 2 and claim['current_claim_is_parent_assignment_not_a_fabricated_service_snapshot'] is True and claim['live_lease_check'] is False)
    check('historical_fence1_unchanged', claim['historical_original_fence'] == 1 and old_claim['task']['fence'] == 1)
    status = obj('FINAL_STATUS.json')
    check('current_complete_source_only_status', status['status'] == 'COMPLETE_SOURCE_ONLY_REPAIR_PENDING_INDEPENDENT_REVIEW')
    check('no_independent_or_native_approval', status['independent_review'] is None and status['native_acceptance'] is None and status['new_object'] is None)
    check('no_model_Lean_original_ref_actions', all(status[k] == 0 for k in ['model_runs','Lean_runs','original_requests','ref_changes']))
    check('five_private_repairs_zero_public_audit_changes', status['source_changes'] == 5 and status['public_statement_changes'] == status['audit_changes'] == 0)
    earlier = obj('compatibility/AUTHOR_COMPATIBILITY_DATA_CHECKS.json')
    check('earlier380_author_records_preserved', earlier['check_count'] == len(earlier['checks']) == 380 and earlier['failed'] == [] and all(row['passed'] for row in earlier['checks']))
    check('no_self_approval_file_in_current_recipe', not any(row['file'].startswith('INDEPENDENT_') for row in recipe['rows']))
    return {'schema': 1, 'status': 'PASS_AUTHOR_DATA_ONLY_PENDING_INDEPENDENT_SOURCE_REVIEW',
            'source_author': 'root/uniform_gluing', 'independent_approval': False,
            'source': fingerprint(current), 'audit': fingerprint(read('FullTypeAudit.lean.txt')),
            'original_candidate': ORIGINAL, 'provider_candidate': PROVIDER,
            'check_count': len(records), 'failed': [], 'checks': records,
            'recipe': fingerprint(read('AUTHOR_DATA_INPUTS.json')),
            'coverage': {'whole_recipe_bodies': len(recipe['rows']), 'original_Git_rows': 120,
                         'whole_original_bodies': 31, 'whole_provider_bodies': 15,
                         'historical_original_readback_only_bodies': 89,
                         'API_headers_verified_from_whole_bodies': header_reads},
            'execution': {'Lean': 0, 'model': 0, 'controller': 0, 'project_helper': 0,
                          'provider_original_requests': 0, 'ref_mutations': 0}}

if __name__ == '__main__':
    packet = pathlib.Path(sys.argv[1]).resolve()
    output = pathlib.Path(sys.argv[2]).resolve()
    result = verify(packet)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'status':result['status'], 'checks':result['check_count'], 'coverage':result['coverage'], 'source':result['source']}))
