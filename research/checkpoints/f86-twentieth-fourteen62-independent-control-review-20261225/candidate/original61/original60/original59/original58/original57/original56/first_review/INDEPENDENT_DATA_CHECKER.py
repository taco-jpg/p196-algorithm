#!/usr/bin/env python3
"""Independent DATA-only review of the frozen ThreeFifteenth source packet.

Reads text, identities, declarations, preserved authorities, and dependency maps.
It never imports or executes Lean, candidate builders, project helpers, a model,
or a controller. Mathematical source inspection is reported separately.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys

CANDIDATE = 'a42a05cb5db71675306a6ff5761b034103b013a8'
PARENT = 'a9976829c2617aa925d106ef06ad7c8ec9961c90'
TREE = '0028f3a94a29a9aa02667e25db96915903d55b3d'
PACKET_TREE = '442d5f5f04158582440a45f269242387c34180c8'
ROOT = 'research/checkpoints/f86-fourteen-three-fifteenth-support-source-20261225'
SOURCE = 'OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt'
AUDIT = 'FullTypeAudit.lean.txt'
FIELDS = ('bytes', 'sha256', 'git_blob_sha1')

def unique_pairs(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError('Duplicate JSON key: ' + key)
        out[key] = value
    return out

def J(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)

def fingerprint(raw):
    if isinstance(raw, str):
        raw = raw.encode('utf-8')
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()}

def git_tree(entries):
    def key(e):
        return (e['path'] + ('/' if e['type'] == 'tree' else '')).encode('utf-8')
    raw = b''
    for row in sorted(entries, key=key):
        mode = '40000' if row['type'] == 'tree' else row['mode']
        raw += mode.encode('ascii') + b' ' + row['path'].encode('utf-8') + b'\0' + bytes.fromhex(row['sha'])
    return hashlib.sha1(b'tree ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()

def imports(text):
    return re.findall(r'^import ([A-Za-z0-9_.]+)$', text, re.M)

def theorem_type(text, name):
    match = re.search(r'^theorem ' + re.escape(name) + r'(?=\s)', text, re.M)
    if not match:
        raise ValueError('Missing unique public theorem: ' + name)
    end = text.index(' :=', match.end())
    return text[match.end():end]

def example_type(text):
    match = re.search(r'^example(?=\s)', text, re.M)
    if not match:
        raise ValueError('Missing example')
    return text[match.end():text.index(' :=', match.end())]

def verify(packet, support):
    records = []
    def check(label, passed, detail=None):
        row = {'id': label, 'pass': bool(passed)}
        if detail is not None:
            row['detail'] = detail
        records.append(row)
    def same_pin(label, body, pin):
        actual = fingerprint(body)
        for field in FIELDS:
            check(label + '/' + field, actual[field] == pin[field])
        return actual
    def load_support(name):
        path = support / name
        check('support_regular/' + name, path.is_file() and not path.is_symlink())
        return path.read_bytes()

    files = {}
    for path in sorted(packet.rglob('*')):
        if not path.is_file():
            continue
        relative = path.relative_to(packet).as_posix()
        check('regular/' + relative, not path.is_symlink())
        check('safe_path/' + relative, str(PurePosixPath(relative)) == relative
              and '..' not in relative.split('/') and '\\' not in relative
              and all(part.upper() != 'TRANSFER_PRIVATE.JSON' for part in relative.split('/')))
        raw = path.read_bytes()
        text = raw.decode('utf-8')
        check('whole_utf8/' + relative, text.encode('utf-8') == raw)
        files[relative] = text
    check('whole_current_body_count', len(files) == 46)
    check('whole_current_byte_count', sum(len(t.encode('utf-8')) for t in files.values()) == 1674378)
    g = J(load_support('GIT_AUTHENTICATION_INPUT.json'))
    check('actual_candidate_identity', g['candidate']['sha'] == CANDIDATE)
    check('actual_single_parent', [r['sha'] for r in g['candidate']['parents']] == [PARENT])
    check('actual_candidate_tree', g['candidate']['tree']['sha'] == TREE)
    check('actual_packet_identity', g['packet']['sha'] == PACKET_TREE)
    check('actual_packet_untruncated', g['packet']['truncated'] is False)
    rows = g['packet']['tree']
    check('actual_recursive_entry_count', len(rows) == 53)
    check('unique_actual_paths', len({r['path'] for r in rows}) == len(rows))
    blobs = {r['path']: r for r in rows if r['type'] == 'blob'}
    dirs = {r['path']: r for r in rows if r['type'] == 'tree'}
    check('actual_exact_whole_file_census', set(blobs) == set(files) and len(blobs) == 46)
    check('actual_only_regular_blobs_trees', len(blobs) + len(dirs) == len(rows))
    body_rows = []
    for name, text in files.items():
        pin = fingerprint(text)
        row = blobs[name]
        check('git_blob/' + name, pin['git_blob_sha1'] == row['sha'])
        check('git_size/' + name, pin['bytes'] == row['size'])
        check('git_mode/' + name, row['mode'] == '100644')
        body_rows.append({'path': name, 'mode': row['mode'], **pin})
    for directory in sorted([''] + list(dirs)):
        prefix = directory + '/' if directory else ''
        children = []
        for row in rows:
            if row['path'].startswith(prefix):
                relative = row['path'][len(prefix):]
                if '/' not in relative:
                    children.append({**row, 'path': relative})
        expected = PACKET_TREE if directory == '' else dirs[directory]['sha']
        check('recursive_tree/' + (directory or '<packet>'), git_tree(children) == expected)
    path_spine = g['path_spine']
    for i, tree in enumerate(path_spine):
        check('raw_path_tree/' + str(i), git_tree(tree['tree']) == tree['sha'])
    check('root_spine_start', path_spine[0]['sha'] == TREE)
    for i, name in enumerate(['research', 'checkpoints']):
        check('path_spine_link/' + name,
              next(r for r in path_spine[i]['tree'] if r['path'] == name)['sha'] == path_spine[i + 1]['sha'])
    check('packet_spine_link', next(r for r in path_spine[2]['tree']
          if r['path'] == ROOT.split('/')[-1])['sha'] == PACKET_TREE)
    early = J(files['EARLY_SOURCE_READBACK.json'])
    check('historical_early_commit', early['commit'] == PARENT)
    check('historical_early_parent', early['parent'] == '71e55aad60f3b8c26dd03ad7d1184a0469f1d754')
    early_names = set()
    for row in early['files']:
        early_names.add(row['path'])
        same_pin('unchanged_early/' + row['path'], files[row['path']], row)
    changes = g['comparison']['files']
    check('exact_additive_comparison_count', len(changes) == 41)
    check('exact_additive_comparison_paths', {r['filename'] for r in changes} ==
          {ROOT + '/' + name for name in set(files) - early_names})
    check('exact_additive_statuses', all(r['status'] == 'added' for r in changes))
    check('no_outside_comparison', all(r['filename'].startswith(ROOT + '/') for r in changes))

    direct = J(load_support('COMPLETE_SOURCE_AUDIT_READBACKS.json'))
    for label, name in [('source', SOURCE), ('audit', AUDIT)]:
        check('fresh_complete_saved_git/' + label, direct[label]['encoding'] == 'utf-8'
              and direct[label]['content'] == files[name]
              and direct[label]['sha'] == blobs[name]['sha'])
    for file, pin in [
        ('AUTHOR_SOURCE_READBACK.json', {'bytes': 54607, 'sha256': 'e2ef0b844a8a4d84647c66fb49d69bdf369407cda3ccf1ad230025ee8fa745cb', 'git_blob_sha1': 'e15733f5a39bf3a0ead4c22142776a7ec6fbaad2'}),
        ('AUTHOR_FINAL_HANDOFF.json', {'bytes': 2874, 'sha256': 'c48402c9086240f8aed48cfb4f8fc22686f8694eccd3a44dca847be479cc08f0', 'git_blob_sha1': 'b4dcb24cf692f02ae8c52200e039888263fb9ef8'})]:
        same_pin('author_saved_git_readback/' + file, load_support(file), pin)
    handoff = J(load_support('AUTHOR_FINAL_HANDOFF.json'))
    check('author_handoff_exact_candidate', handoff['candidate']['commit'] == CANDIDATE
          and handoff['candidate']['packet_tree'] == PACKET_TREE)

    S, A = files[SOURCE], files[AUDIT]
    types, contract, scope = map(lambda n: J(files[n]), ['PUBLIC_TYPES.json', 'ENDPOINT_CONTRACT.json', 'SOURCE_SCOPE.json'])
    module, endpoint = types['module'], types['endpoint']
    endpoint_short = endpoint.split('.')[-1]
    source_type = theorem_type(S, endpoint_short)
    audit_type = example_type(A)
    for label, body, expected in [('source', S, types['source']), ('audit', A, types['audit'])]:
        same_pin('operative_' + label, body, expected)
        same_pin('scope_' + label, body, scope[label])
        check('scope_' + label + '_file', scope[label]['file'] == (SOURCE if label == 'source' else AUDIT))
    check('source_module_namespace', '\nnamespace ' + module + '\n' in S and S.endswith('end ' + module + '\n'))
    check('one_public_theorem', re.findall(r'^theorem (\S+)', S, re.M) == [endpoint_short])
    check('one_literal_example', len(re.findall(r'^example\b', A, re.M)) == 1)
    for label, typ, key in [('source', source_type, 'complete_source_type'), ('literal', audit_type, 'complete_literal_audit_type')]:
        check('exact_complete_' + label + '_type', typ == types[key] == contract[key])
        check('initial_LF_' + label, typ.startswith('\n'))
    prior_type = theorem_type(files['prior/ThreeZeroCut.lean.txt'],
        'actual196_0001000_ten_eight_seventeen_fourteen_three_zero_cut')
    prior_audit_type = example_type(files['prior/ThreeZeroCutAudit.lean.txt'])
    boundary = 'columnSum d L 9 = 17 →\n'
    for label, old, current, old_key in [('source', prior_type, source_type, 'old_complete_source_type'),
                                       ('literal', prior_audit_type, audit_type, 'old_complete_literal_audit_type')]:
        check('prior_' + label + '_exact_type', old == types[old_key])
        check('one_branch_boundary_' + label, old.count(boundary) == current.count(boundary) == 1)
        prefix, old_conclusion = old.split(boundary)
        current_prefix, current_conclusion = current.split(boundary)
        check('old_telescope_and_five_implications_' + label, prefix == current_prefix)
        check('whole_prior_conclusion_' + label,
              current_conclusion == '    (\n' + old_conclusion + '\n    ) ∧\n' + types['new_appendix'])
    telescope = source_type.split(' :\n    columnSum d L 4 = 9 →')[0]
    names = re.findall(r'\(([A-Za-z_][A-Za-z0-9_]*)\s*:', telescope)
    expected_names = ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
    check('exact_seventeen_binders', names == expected_names)
    check('exact_fourteen_premises', len([n for n in names if n not in ['t','d','L']]) == 14)
    check('complete_telescope_field', contract['public_telescope'] == telescope)
    check('five_branch_implications', source_type.split(boundary)[0].count(' = 9 →') == 2
          and source_type.split(boundary)[0].endswith('columnSum d L 7 = 4 → columnSum d L 8 = 9 → '))
    check('new_conditions_only_in_conclusion', 'hUten' not in names and 'hU14' not in names
          and types['new_appendix'].startswith('    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →'))
    check('no_new_public_guard', not contract['new_width_premise'] and not contract['new_predecessor_premise'] and not contract['new_model_premise'])
    options = ['set_option autoImplicit false', 'set_option Elab.async false',
               'set_option maxRecDepth 1024', 'set_option maxHeartbeats 8000000']
    for label, text in [('source', S), ('audit', A)]:
        check('exact_options_' + label, re.findall(r'^set_option .+$', text, re.M) == options)
        check('no_unchecked_proof_command_' + label, re.search(r'\b(?:sorry|admit|unsafe|native_decide)\b|^axiom\s|^opaque\s', text, re.M) is None)
        check('no_linter_suppression_' + label, 'linter.unused' not in text)
    check('literal_audit_full_application', A.split(' := by\n', 1)[1].startswith('  exact ' + endpoint +
          '\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n'))
    check('literal_audit_no_redundant_intro', '\n  intro ' not in A)
    check('one_source_axiom_print', re.findall(r'^#print axioms (.+)$', S, re.M) == [endpoint_short])
    check('one_audit_axiom_print', re.findall(r'^#print axioms (.+)$', A, re.M) == [endpoint])

    composition = J(files['SOURCE_COMPOSITION.json'])
    declaration_names = re.findall(r'^(?:private )?theorem (\S+)', S, re.M)
    copied = composition['copied_declarations']
    new = composition['new_private_declarations']
    check('exact_declaration_census', len(declaration_names) == 24 and len(copied) == 19 and len(new) == 4)
    check('exact_declaration_order', declaration_names == [r['name'] for r in copied] + [r['name'] for r in new] + [endpoint_short])
    accepted_copies = 0
    for row in copied:
        original = files[row['provider_file']].encode('utf-8')[row['provider_utf8_start']:row['provider_utf8_end']]
        current = S.encode('utf-8')[row['target_utf8_start']:row['target_utf8_end']]
        check('whole_private_copy/' + row['name'], original == current)
        check('copied_private_name/' + row['name'], original.startswith(('private theorem ' + row['name']).encode()))
        same_pin('copied_private_pin/' + row['name'], current, row['identity'])
        check('copied_provider_commit/' + row['name'], row['provider_commit'] == '82c2649cc94a021cc34a76c3a9a6e56c414fdda9')
        if row['also_exact_accepted_fifth_declaration']:
            accepted_copies += 1
            check('accepted_fifth_copy/' + row['name'], original in files['reference/Fifth.lean.txt'].encode('utf-8'))
    check('seventeen_accepted_fifth_copies', accepted_copies == 17)
    for row in new:
        body = S.encode('utf-8')[row['utf8_start']:row['utf8_end']]
        same_pin('new_private_pin/' + row['name'], body, row['identity'])
        check('new_private_header/' + row['name'], body.decode().split(' := by\n', 1)[0] == row['header'])
    check('no_generic_induction_duplication', not composition['generic_induction_copied_or_reproved']
          and 'growing_nine_mirror_boundary_forces_high_output_cut' not in S)

    api = J(files['API_BINDINGS.json'])
    check('thirteen_api_headers', len(api['headers']) == api['count'] == 13)
    for row in api['headers']:
        same_pin('api_provider/' + row['name'], files[row['file']], row['provider'])
        header = row['header'].encode('utf-8')
        check('api_exact_slice/' + row['name'], files[row['file']].encode('utf-8')[row['utf8_start']:row['utf8_start'] + len(header)] == header)
        same_pin('api_header/' + row['name'], header, row['identity'])
    for text in ['theorem add_le_add {a b c d : Nat}', '@[simp] theorem sub_le (n m : Nat)',
                 'protected theorem sub_sub (n m k : Nat)']:
        check('supplemental_core_header/' + text, text in files['reference/core/NatBasic.lean.txt'])
    for text in ['def T (U : Nat → Nat) (L : Nat) : Nat → Nat :=\n  nextColumns U L',
                 'def R (U : Nat → Nat) (L : Nat) : Nat → Nat :=\n  nextColumns (T U L) L',
                 'def Q (U : Nat → Nat) (L : Nat) : Nat → Nat :=\n  nextColumns (R U L) L']:
        check('actual_successor_definition/' + text.split(' ')[1], text in files['reference/OuterElevenSupport.lean.txt'])

    prior_pins = {
        'PAIR_SOURCE_REVIEW.json': (9153, 'c1bd4d961f1698b990cff59ab8855c33ba2449699fc76194364c2f72f266feb2'),
        'PAIR_BINDINGS.json': (95459, '59d224648505ef0779887f42e2f588ff5c5e7f96263886cb000a149472dcad90'),
        'GENERIC_SOURCE_REVIEW.json': (9302, 'aea5430c8bb824afa8cfe38411109ba2ee51754e5a24209cdccdd7fe1d9e3220'),
        'THREE_ZERO_CUT_SOURCE_REVIEW.json': (30398, '9b152d6de8835b1cc724dfdd97ba1f090b522fd743b1529e8e7333f50be259da')
    }
    prior_reports = {}
    for name, (size, sha) in prior_pins.items():
        raw = load_support('prior_authority/' + name)
        pin = fingerprint(raw)
        check('genuine_prior_review_bytes/' + name, pin['bytes'] == size)
        check('genuine_prior_review_sha/' + name, pin['sha256'] == sha)
        prior_reports[name] = J(raw)
    pair_bindings = prior_reports['PAIR_BINDINGS.json']
    context_rows = {r['path']: r for r in pair_bindings['current_context_bodies']}
    for old_name, name in [('ACCEPTED_THREE_ORIGINAL_RECEIPT.json', 'authority/ACCEPTED_THREE_ORIGINAL_RECEIPT.json'),
                          ('CONTEXT_BINDINGS.json', 'authority/CONTEXT_BINDINGS.json'),
                          ('CURRENT_SOURCE_CLOSURE.json', 'authority/PRIOR_SOURCE_CONTEXT_CLOSURE.json'),
                          ('ORIGINAL_ACCEPTED51_MANIFEST.json', 'authority/ORIGINAL_ACCEPTED51_MANIFEST.json'),
                          ('ORIGINAL_ACCEPTED54_CLOSURE.json', 'authority/ORIGINAL_ACCEPTED54_CLOSURE.json')]:
        same_pin('exact_prior_genuine_context/' + name, files[name], context_rows[old_name])
    pending = J(files['PENDING_DEPENDENCIES.json'])
    check('exact_pending_count', pending['count'] == len(pending['pending']) == 2)
    for i, (name, original_counts) in enumerate([('GENERIC_SOURCE_REVIEW.json', (16, 11, 0)), ('THREE_ZERO_CUT_SOURCE_REVIEW.json', (17, 14, 5))]):
        review = prior_reports[name]
        target = pending['pending'][i]
        check('genuine_pending_source_review/' + target['label'], review['status'] == 'PASS_UNCOMPILED'
              and review['candidate']['commit'] == '71e55aad60f3b8c26dd03ad7d1184a0469f1d754'
              and review['candidate']['selected_source_commit'] == '82c2649cc94a021cc34a76c3a9a6e56c414fdda9')
        check('pending_scope_counts/' + target['label'], (target['explicit_arguments'], target['proof_premises'], target['conclusion_implications']) == original_counts)
        check('pending_public_type/' + target['label'], target['complete_source_type'] == review['complete_source_type'])
        check('pending_literal_type/' + target['label'], target['complete_literal_audit_type'] == review['complete_literal_audit_type'])
        for field in ['source', 'audit']:
            check('pending_local_path_exists/' + target['label'] + '/' + field, target[field + '_file'] in files)
            same_pin('pending_current_body/' + target['label'] + '/' + field, files[target[field + '_file']], target[field])
            same_pin('pending_current_genuine_review/' + target['label'] + '/' + field, files[target[field + '_file']], review[field])
        check('pending_not_promoted/' + target['label'], target['current_status'] == 'SOURCE_ONLY_UNCOMPILED'
              and review['native_acceptance'] is None and review['new_object'] is None)
    old_combined = J(files['pending/GENERIC_INDEPENDENT_INDEX.json'])
    check('old_combined_qualification_preserved', 'PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY' in files['pending/GENERIC_INDEPENDENT_INDEX.json'])
    check('freeze_time_null_review_not_silently_rewritten', pending['pending'][1]['genuine_independent_review_index'] is None)

    closure = J(files['EXACT_SOURCE_CLOSURE.json'])
    context = J(files['authority/PRIOR_SOURCE_CONTEXT_CLOSURE.json'])
    input_bindings = J(files['INPUT_BINDINGS.json'])
    accepted = input_bindings['accepted_records']
    check('accepted_count', input_bindings['accepted_count'] == len(accepted) == 54)
    check('all_accepted_records_exact_prior_genuine_review', accepted == pair_bindings['accepted_records'])
    check('all_accepted_records_exact_context', accepted == context['accepted_records'] == closure['accepted_records'])
    check('unique_accepted_modules', len({r['module'] for r in accepted}) == 54)
    original51 = J(files['authority/ORIGINAL_ACCEPTED51_MANIFEST.json'])
    original3 = J(files['authority/ACCEPTED_THREE_ORIGINAL_RECEIPT.json'])
    check('original51_census', len(original51['imports']) == 51)
    check('original3_genuine_admission', original3['status'] == 'GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'
          and original3['accepted_modules'] == original3['accepted_endpoints'] == 3
          and len(original3['targets']) == 3)
    for i, row in enumerate(accepted[:51]):
        old = original51['imports'][i]
        for field in ['module', 'imports', 'source', 'object']:
            check('original51_exact/' + str(i) + '/' + field, row[field] == old[field])
        check('original51_index/' + str(i), row['historical_record_index'] == i)
    for row in accepted[51:]:
        old = next(r for r in original3['targets'] if r['module'] == row['module'])
        for field in ['source', 'audit', 'object', 'trace_sha256', 'canonical_replay_key']:
            check('genuine_three_exact/' + row['module'] + '/' + field, row[field] == old[field])
        check('genuine_three_imports/' + row['module'], row['imports'] == old['source_imports'])
        check('genuine_three_endpoint/' + row['module'], row['full_original_endpoint'] == old['endpoints'][0])
    check('prior_graph_unchanged', closure['graph'][:-1] == context['graph'])
    check('exact_single_project_extension', closure['graph'][-1] == [module, [pending['pending'][1]['module']]])
    graph = dict(closure['graph'])
    check('exact57_distinct_nodes', len(closure['graph']) == len(graph) == closure['total_nodes'] == 57)
    check('accepted_graph_exact_prior', closure['accepted_graph'] == context['accepted_graph'])
    check('closure_scope', (closure['accepted_inputs'], closure['pending_dependencies'], closure['new_modules'], closure['endpoints']) == (54, 2, 1, 1))
    order = closure['topological_order']
    check('topological_census', len(order) == len(set(order)) == 57 and set(order) == set(graph))
    position = {m: i for i, m in enumerate(order)}
    projects = standards = 0
    for m, dependencies in closure['graph']:
        check('unique_imports/' + m, len(set(dependencies)) == len(dependencies))
        for d in dependencies:
            if d in graph:
                projects += 1
                check('topological_project/' + m + '/' + d, position[d] < position[m])
            else:
                standards += 1
                check('only_std_external/' + m + '/' + d, d == 'Std')
    check('exact94_project_edges', projects == closure['project_edges'] == 94)
    check('exact5_standard_edges', standards == closure['standard_edges'] == 5)
    for target in pending['pending']:
        check('pending_graph_actual_imports/' + target['label'], graph[target['module']] == imports(files[target['source_file']]))
    check('current_graph_actual_import', graph[module] == imports(S))
    check('current_audit_import', imports(A) == [module])
    check('generic_foundation_only', graph[pending['pending'][0]['module']] == ['P196.Foundations.LychrelDigitSums'])
    check('failed_other_consumer_absent', 'P196Research82.Source35OriginalRowIdentification' not in graph)
    for name, mod in [('reference/Foundation.lean.txt', 'P196.Foundations.LychrelDigitSums'),
                      ('reference/OuterElevenSupport.lean.txt', 'P196.Actual196NongrowthAdjacency.OuterElevenSupport'),
                      ('reference/EightContinuation.lean.txt', 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'),
                      ('reference/Fifth.lean.txt', 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport')]:
        expected = next(r['source'] for r in accepted if r['module'] == mod)
        actual = fingerprint(files[name])
        check('selected_accepted_source_bytes/' + mod, actual['bytes'] == expected['bytes'])
        check('selected_accepted_source_hash/' + mod, actual['sha256'] == expected['sha256'])
        check('selected_accepted_source_imports/' + mod, imports(files[name]) == graph[mod])
    check('inherited_pending_targets_preserved', closure['pending_targets'] == context['targets'])
    for original, local in zip(closure['pending_targets'], pending['pending']):
        check('explicit_pending_local_resolution/' + local['label'], original['module'] == local['module']
              and original['source'] == local['source'] and original['audit'] == local['audit'])
    check('no_native_graph_promotion', closure['native_execution'] is False and closure['native_acceptance'] is False)

    manifest = J(files['SOURCE_MANIFEST.json'])
    check('manifest_only_documented_self_exclusions', manifest['excluded'] == ['AUTHOR_DATA_CHECKS.json', 'SOURCE_MANIFEST.json'])
    check('manifest_covers_exact_remaining_files', {r['path'] for r in manifest['rows']} == set(files) - set(manifest['excluded']))
    for row in manifest['rows']:
        same_pin('full_manifest_identity/' + row['path'], files[row['path']], row)
        check('manifest_actual_mode/' + row['path'], row['mode'] == blobs[row['path']]['mode'])
    author_original = files['AUTHOR_DATA_CHECKS.json'].encode('utf-8')
    author_reproduced = load_support('AUTHOR_REPRODUCED.json')
    check('complete_author_report_reproduced_byte_exact', author_original == author_reproduced)
    author = J(author_reproduced)
    check('all501_author_predicates_pass', author['check_count'] == len(author['records']) == 501
          and author['failed'] == [] and all(r['pass'] for r in author['records']))
    for field in ['native_executions', 'model_executions', 'original_acquisitions', 'ref_mutations']:
        check('source_zero_counter/' + field, scope[field] == 0)
    check('scope_P196_undecided', scope['P196'] == 'UNDECIDED')
    check('scope_source_only', scope['status'] == 'SOURCE_ONLY_UNCOMPILED' and scope['current_independent_source_review'] is None)
    check('scope_one_full_target', scope['exact_source_scope'] == {'new_modules': 1, 'endpoints': 1})
    failed = [r for r in records if not r['pass']]
    return {'schema': 1, 'status': 'PASS_INDEPENDENT_SOURCE_DATA' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA',
            'candidate': CANDIDATE, 'check_count': len(records), 'failed': failed, 'records': records,
            'whole_body_rows': body_rows, 'whole_body_bytes': sum(r['bytes'] for r in body_rows),
            'qualification': 'DATA checks authenticate the frozen text, authorities, complete types and import closure. They do not execute Lean or a finite mathematical model; mathematical proof reading is a separate genuine reviewer assessment.'}

if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('Usage: INDEPENDENT_DATA_CHECKER.py PACKET SUPPORT REPORT')
    result = verify(Path(sys.argv[1]), Path(sys.argv[2]))
    output = (json.dumps(result, indent=2, ensure_ascii=False) + '\n').encode('utf-8')
    Path(sys.argv[3]).write_bytes(output)
    print(json.dumps({'status': result['status'], 'check_count': result['check_count'],
                      'failed': result['failed'], 'report': fingerprint(output)}, ensure_ascii=False))
    raise SystemExit(1 if result['failed'] else 0)
