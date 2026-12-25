from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_seventh'
SOURCE = BASE / 'ElevenSixFourteenIncomingEighth.lean.txt'
source = SOURCE.read_text()
parent = (PARENT / 'ElevenSixFourteenIncomingSeventh.lean.txt').read_text()
metadata = json.loads((BASE / 'ENDPOINTS.json').read_text())
provenance = json.loads((BASE / 'PROVENANCE.json').read_text())
checks = []


def pin(path):
    b = path.read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}


def check(name, ok, detail=None):
    assert ok, name
    row = {'name': name, 'pass': True}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)


def declaration(text, name):
    start = text.index('theorem ' + name) + len('theorem ' + name)
    stop = text.index(' := by', start)
    head = text[start:stop]
    level = 0
    binder_start = None
    binders = []
    for i, c in enumerate(head):
        if c == '(':
            if level == 0:
                binder_start = i
            level += 1
        elif c == ')':
            level -= 1
            if level == 0:
                binders.append(head[binder_start + 1:i])
        elif c == ':' and level == 0:
            args = []
            for b in binders:
                match = re.match(r'\s*([A-Za-z0-9_ ]+)\s*:', b)
                assert match, b
                args.extend(match.group(1).split())
            return head, head[i + 1:].strip(), args, binders
    raise AssertionError(name)


def top_conjuncts(text):
    depth = 0
    start = 0
    parts = []
    for i, c in enumerate(text):
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        elif c == '∧' and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    parts.append(text[start:].strip())
    return parts


def copied_helper(text, name):
    return re.search(r'private theorem ' + re.escape(name) +
                     r'\b[\s\S]*?(?=\n\n(?:private theorem|theorem))',
                     text).group(0)


check('exact_parent_source', pin(PARENT / 'ElevenSixFourteenIncomingSeventh.lean.txt') == {
    'bytes': 13879,
    'sha256': '7b1a9f9e713b72f9f50d6e6e2225a8325ebb1b32a7a19cfbf8d8c557ab08b482'})
check('sole_import_pending_parent', re.findall(r'^import (\S+)', source, re.M) == [
    'P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh'])
check('source_exact_pin', pin(SOURCE) == {'bytes': 15011,
    'sha256': '55127ffad4dd216f6e249b5a7b0820591af6143f65e27b73d500146282233354'})
check('no_placeholder_or_native_tactic', not re.search(
    r'\b(sorry|admit|native_decide|run_tac|unsafe|by_contra)\b', source))
check('no_added_axiom', not re.search(r'^\s*axiom\b', source, re.M))
check('four_private_theorems', re.findall(r'^private theorem (\w+)', source, re.M) == [
    'next_agrees', 'back_equation', 'growth_identity', 'eighth_from_seventh'])
for name in ('next_agrees', 'back_equation', 'growth_identity'):
    check('copied_helper_' + name, copied_helper(source, name) == copied_helper(parent, name))

names = ['physical_three_growths_eighth', 'actual196_same_predecessors_eighth',
         'actual196_eighth_restriction']
check('public_three_exact', re.findall(r'^theorem (\w+)', source, re.M) == names)
examples = []
decls = []
for name in names:
    head, result, args, binders = declaration(source, name)
    full_name = metadata['module'] + '.' + name
    examples.append('example' + head + ' :=\n  ' + full_name + ' ' + ' '.join(args) + '\n')
    decls.append({'name': name, 'arguments': args, 'binders': binders,
                  'conclusion': result, 'outer_conjuncts': top_conjuncts(result)})
check('metadata_exact_full_examples', examples == metadata['type_examples'])
check('metadata_exact_endpoints', metadata['endpoints'] == [
    metadata['module'] + '.' + name for name in names])
audit = (metadata['audit_header'] + '\n'.join(examples) + '\n' +
         ''.join('#print axioms ' + n + '\n' for n in metadata['endpoints']))
check('full_audit_regeneration_exact', audit.encode() == (BASE / 'ImportedAudit.lean.txt').read_bytes())
check('audit_batched', metadata['audit_layout'] == 'batched')
check('printed_axioms_exact_three', re.findall(r'^#print axioms (\w+)', source, re.M) == names)

for current, previous, count, added in (
        (names[0], 'physical_three_growths_seventh', 15, ['hf0', 'hu6']),
        (names[1], 'actual196_same_predecessors_seventh', 16, ['hu6'])):
    _, new_prop, new_args, new_binders = declaration(source, current)
    _, old_prop, old_args, old_binders = declaration(parent, previous)
    clauses = top_conjuncts(new_prop)
    check(current + '_parent_result_exact', clauses[0] == '(' + old_prop + ')')
    check(current + '_parent_clauses_exact', len(top_conjuncts(clauses[0][1:-1])) == count)
    check(current + '_14_new_facts', len(clauses[1:]) == 14,
          {'facts': clauses[1:]})
    check(current + '_parent_binders_exact', new_binders[:len(old_binders)] == old_binders)
    check(current + '_only_declared_new_arguments', new_args == old_args + added)

_, _, wrapper_args, wrapper_binders = declaration(source, names[2])
_, _, parent_wrapper_args, parent_wrapper_binders = declaration(parent, 'actual196_seventh_restriction')
check('wrapper_parent_premises_exact', wrapper_binders[:-1] == parent_wrapper_binders)
check('wrapper_only_new_current_coefficient', wrapper_args == parent_wrapper_args + ['hu6'])
check('wrapper_width_and_eighth_result', decls[2]['conclusion'] ==
    '11 ≤ L ∧ (columnSum d L 7 ≤ 2 ∨ columnSum d L 7 = 9)')
check('actual_no_new_time_or_future_binder', all(
    not re.search(r'\(h(?:t|pal|future|clock)\b', declaration(source, n)[0])
    for n in names[1:]))
check('one_physical_parent_call', source.count(
    'ElevenSixFourteenIncomingSeventh.physical_three_growths_seventh') == 1)
check('one_actual_parent_call', source.count(
    'ElevenSixFourteenIncomingSeventh.actual196_same_predecessors_seventh') == 1)
check('one_genuine_three_growth_call', source.count(
    'ActualElevenFifthThirdGrowth.actual196_three_incoming_growths') == 1)
check('no_new_saved_table_or_inverse_call', not re.search(
    r'checkBelow|rankTree|\.all |inverse|Inverse|retained_signature', source))
check('qualified_width_api', 'DecimalWidthGrowth.numeric196_width_bounds t' in source)
check('same_three_orbit_edges', all(s in source for s in (
    'next_agrees (orbit 196 (t-3)) f a F A hf haStep',
    'next_agrees (orbit 196 (t-2)) a e A E ha heStep',
    'next_agrees (orbit 196 (t-1)) e d E L he hdStep')))
check('physical_room_from_actual_outer', 'change f 6 = f 0 at hs' in source and
      '(hf0 : f 0 = 18)' in source)
check('no_outgoing_T_R_Q_symbols', not re.search(r'\b(?:T|R|Q)\b',
      source[source.index('private theorem next_agrees'):]))
check('source_only_dependency_status', provenance['parent']['native_acceptance'] is None and
      provenance['parent']['status'] == 'STATIC_SOURCE_API_FULL3_REVIEW_PASS_NATIVE_PENDING')
for filename, expected in provenance['payload_pins'].items():
    check('payload_' + filename, pin(BASE / filename) == expected)

report = {
    'schema': 'p196-r91-incoming-eighth-author-static-checks-v1',
    'status': 'PASS_STRUCTURAL_SOURCE_API_BINDING_FULL3_AUDIT_NO_NATIVE',
    'not_independent_review': True,
    'source': pin(SOURCE),
    'audit': pin(BASE / 'ImportedAudit.lean.txt'),
    'metadata': pin(BASE / 'ENDPOINTS.json'),
    'checks': checks,
    'public_declarations': decls,
    'native_execution': False,
    'new_mathematical_enumeration': False,
    'remote_calls': False
}
(BASE / 'STATIC_CHECKS.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'checks': len(checks), 'status': report['status'],
                  'report': pin(BASE / 'STATIC_CHECKS.json')}, indent=2))
