from pathlib import Path
import ast, hashlib, json, re

here = Path(__file__).resolve().parent
parent = here.parent / 'parents'
source = (here / 'FocusedTenEightSeventhThreeHistory.lean.txt').read_text()
audit = (here / 'ImportedAudit.lean.txt').read_text()
metadata = json.loads((here / 'endpoints.json').read_text())
old = (parent / 'FocusedIncomingSeventhTerminalHistories.lean.txt').read_text()
table_source = (parent / 'FixedIncomingSeventhTerminalCuts.lean.txt').read_text()
accepted = json.loads((parent / 'ActualTerminalAcceptedResult.json').read_text())
old_full = accepted['accepted_modules'][0]['explicit_type_examples'][0]
new_full = metadata['type_examples'][1]

def group(text, start):
    depth = 0
    for j in range(start, len(text)):
        depth += text[j] == '('
        depth -= text[j] == ')'
        if depth == 0:
            return text[start:j+1]
    raise AssertionError('unbalanced group')

def fixed(text):
    text = re.sub(r'\bp\b', '[1,7,15,10,9,8]', text)
    return re.sub(r'\bs\b', '[10,6,9,1,17,9]', text)

checks = {}
regen = metadata['audit_header'] + '\n'.join(metadata['type_examples']) + '\n'
regen += ''.join('#print axioms ' + e + '\n' for e in metadata['endpoints'])
checks['full_two_audit_exact_regeneration'] = regen == audit
literal = re.search(r'def selectedHistories[^\n]*:= (.*)', source).group(1)
selected = ast.literal_eval(literal)
table_literal = re.search(r'def terminalCases[^\n]*:= (.*)', table_source).group(1)
table = ast.literal_eval(table_literal)
projected = [hist for hist, allowed in table if hist[-1] == [1,7,15,10,9,8] and 3 in allowed]
checks['literal_projection_exact_order'] = selected == projected
checks['eight_distinct_nine_row_histories'] = len(selected) == 8 and all(len(h) == 9 for h in selected) and len({str(h) for h in selected}) == 8
checks['checked_audit_exact_table_and_selected'] = table_literal in metadata['type_examples'][0] and literal in metadata['type_examples'][0]
checks['same_selected_in_full_actual_type'] = literal in new_full

old_four = group(old, old.index('(∃ (q r u v'))
new_four = group(source, source.index('(∃ (q r u v'))
old_tail = 'currentSeventh ∈ sevenths'
checks['source_preserves_all_four_branch_clauses'] = new_four[:new_four.index(old_tail)+len(old_tail)] == old_four[:-1]
old_four_full = fixed(group(old_full, old_full.index('(∃ (q r u v')))
new_four_full = group(new_full, new_full.index('(∃ (q r u v'))
tail = 'columnSum d L 6 ∈ sevenths'
checks['full_actual_audit_preserves_all_four_branch_clauses'] = new_four_full[:new_four_full.index(tail)+len(tail)] == old_four_full[:-1]
start = '    14 ≤ L ∧'
old_common = fixed(old_full[old_full.index(start):old_full.index('((∃ (q r :')])
new_common = new_full[new_full.index(start):new_full.index('(∃ (q r u v')]
checks['all_common_bounds_witnesses_recent_history_preserved'] = old_common == new_common
checks['no_unverified_placeholder'] = not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', source)
checks['single_accepted_actual_history_call'] = source.count('FocusedIncomingSeventhTerminalHistories.actual196_ten_history') == 1
checks['same_witnesses_retained'] = all(s in source for s in ['z,options,hcase,hHistory,?_', 'hretained,sevenths,hterminal,hvalue,?_', 'change 7 = 9 at hlen'])

result = {
    'status': 'PASS_STATIC_SOURCE_API_FULL2_NO_NATIVE' if all(checks.values()) else 'FAIL',
    'source_checkpoint': 'cc5f50eb3af3624b2fc828e7e7df70437f79409b',
    'parent_acceptance': '93ffbcc6a13534b269908a34551352945b520e0b',
    'table_acceptance': 'fa09344660bc743dbeddb5670a08f863d0eaed75',
    'checks': checks,
    'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'audit_sha256': hashlib.sha256(audit.encode()).hexdigest(),
    'scope': 'Necessary eight-history classification under supplied current seventh=3; no realization or exclusion. Native proof acceptance remains pending.',
    'new_inverse_queries': 0,
    'new_native_executions': 0,
}
(here / 'independent_review.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
assert all(checks.values())
