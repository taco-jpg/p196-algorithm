"""Only the normalization delta; no old 120-check suite or Lean execution."""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parent
inp = json.loads((root / 'INPUT_R1.json').read_text())
checks = []


def need(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    if not value:
        raise AssertionError(name)


def pin(text):
    raw = text.encode()
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def header(text, name):
    m = re.search(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M)
    assert m
    return text[m.start():text.index(' := by', m.start())]


def declaration(text, name):
    m = re.search(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M)
    assert m
    after = re.search(r'^(?:(?:private )?theorem |def |#print axioms |end )', text[m.end():], re.M)
    return text[m.start():m.end()+after.start() if after else len(text)].strip()


def run():
    old = inp['old_source']['text']
    new = inp['selected_source']['text']
    audit = inp['audit']['text']
    need('old exact7e62', pin(old) == '7e62c676ad73512ea294f42fb240b656e9c41f47')
    need('selected exacte3baa', pin(new) == 'e3baa2957c574d3ab78062b3af9f965ed56696a0')
    need('audit exact unchanged', pin(audit) == 'ea0c5ce4ad3cd8ebd6d9eb12f68f61dc8a39157d')
    need('five documented splices only', len(inp['delta']['splices']) == 5)
    work = old
    for i, s in enumerate(inp['delta']['splices']):
        need('splice available ' + str(i), work.count(s['before']) == (2 if i == 3 else 1))
        work = work.replace(s['before'], s['after'], 1)
    need('forward delta exact', work == new)
    for i, s in enumerate(reversed(inp['delta']['splices'])):
        need('inverse splice unique ' + str(i), work.count(s['after']) == 1)
        work = work.replace(s['after'], s['before'], 1)
    need('inverse exact original', work == old)
    publics = ['one_one_two_three_next_fifth_le_eleven',
               'canonical_one_one_two_three_fifth_le_eleven',
               'one_one_two_three_fifth_ten_counterexample']
    for name in publics:
        need('unchanged public header ' + name, header(new, name) == header(old, name))
        need('unchanged public proof ' + name, declaration(new, name) == declaration(old, name))
    for name in ['scalar_fourth_one_or_ten', 'scalar_fifth_eleven_bound',
                 'ten_bound_counterexample_admissible']:
        need('unchanged new arithmetic/counterexample ' + name,
             declaration(new, name) == declaration(old, name))
    # Only one of the eleven old proof bodies changed. Its theorem type is literal.
    need('inherited type unchanged', header(new, 'growing_initial_profile') == header(old, 'growing_initial_profile'))
    old_decls = ['fringe_carry_equations', 'fringe_growing_equation', 'canonical_next_map',
                 'bit_one', 'one_step_clock', 'scalar_zero_or_nine',
                 'growing_from_first_one', 'scalar_growing_one',
                 'scalar_third_after_zero', 'scalar_third_after_nine']
    for name in old_decls:
        need('literal untouched inherited helper ' + name, declaration(new, name) == declaration(old, name))
    need('three explicit typed balances', new.count('have hNumeralBalance :') == 3)
    need('known failing one-line proof removed', "have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by omega" not in new)
    need('inherited typed balance exact', '1 + 10 * (carry q 2 + 1) = q 1 + 10 + 1 + backCarry q N 1 := hEq1' in new)
    need('new lower typed balance exact', '3 + 10 * (carry q 4 + 0) = q 3 + 2 + 0 + backCarry q N 3 := hEq' in new)
    need('new upper typed balance exact', '3 + 10 * (carry q 4 + 1) = q 3 + 11 + 1 + backCarry q N 3 := hEq' in new)
    # Definitional numeral normalizations and the three constant cancellations.
    need('index1 numeral transition', 1+1 == 2 and 1-1 == 0)
    need('index3 numeral transition', 3+1 == 4 and 3-1 == 2)
    need('inherited constant cancellation', 1+10 == 10+1)
    need('new lower constant cancellation', 3-(2+0) == 1)
    need('new upper constant cancellation', (3+10)-(11+1) == 1)
    need('new fourth type unchanged', header(new, 'growing_fourth_three_profile') == header(old, 'growing_fourth_three_profile'))
    need('no reflected bit strengthened', 'backCarry q N 4 = 0' not in header(new, 'growing_fourth_three_profile'))
    need('known failure retained', 'd21613fe91312346c269dc319654f04e1ff2ddfd' == inp['delta']['known_upstream_failure'])
    need('source-only qualifier retained', 'SOURCE_ONLY_UNCOMPILED' in new)
    need('no native or old comparison replay', inp['native'] == 0 and inp['old_comparisons'] == 0)
    return {'schema': 'direct386-N1123-normalization-r1-focused-report-v1',
            'status': 'PASS_SOURCE_DELTA_ONLY_NOT_COMPILED', 'checks_passed': len(checks),
            'checks': checks, 'old120_replayed': False, 'comparisons': 1,
            'source': pin(new), 'audit': pin(audit), 'native': 0,
            'qualification': 'Explicit typed balances repair the known source form; actual Lean verification remains pending.'}


try:
    report = run()
except Exception as exc:
    report = {'status': 'FAIL', 'error': repr(exc), 'checks': checks, 'native': 0}
    with (root / 'REPORT_R1.FAIL.json').open('x') as out:
        out.write(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': 'FAIL', 'error': repr(exc)}))
    sys.exit(1)
with (root / 'REPORT_R1.json').open('x') as out:
    out.write(json.dumps(report, indent=2)+'\n')
print(json.dumps({k: report[k] for k in ['status', 'checks_passed', 'comparisons', 'native']}))
