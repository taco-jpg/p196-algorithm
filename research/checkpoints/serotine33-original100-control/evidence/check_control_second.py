"""Second fixed original100 control supplied by task owner. No search or census is performed."""
from pathlib import Path
import hashlib
import json

DIGITS = [1, 9, 0, 0, 9, 0, 0, 1, 9, 9, 9, 9, 0, 0, 9, 9]
EXPECTED_Q = [10, 18, 0, 0, 18, 9, 9, 10, 10, 9, 9, 18, 0, 0, 18, 10]
EXPECTED_R = [1, 10, 9, 0, 9, 9, 0, 1, 2, 1, 0, 9, 9, 0, 9, 10, 1]

def value(digits):
    return sum(digit * 10 ** i for i, digit in enumerate(digits))

def low_source(x):
    return x <= 4 or 9 <= x <= 14

def high_nine_flank(x):
    return 10 <= x <= 13 or x == 18

def long_nine_flanks(u, v):
    return ((u <= 4 and 10 <= v <= 14)
            or (v <= 4 and 10 <= u <= 14)
            or (high_nine_flank(u) and high_nine_flank(v)))

digits = DIGITS[:]
initial_value = value(digits)
orbit = [initial_value]
trace = []
for step in range(3):
    width = len(digits)
    columns = [digits[i] + digits[width - 1 - i] for i in range(width)]
    carries = [0]
    output = []
    for coefficient in columns:
        total = coefficient + carries[-1]
        output.append(total % 10)
        carries.append(total // 10)
    if carries[-1]:
        output.append(carries[-1])
    before, after = value(digits), value(output)
    reverse_add = before + int(str(before)[::-1])
    assert after == reverse_add
    assert digits[-1] != 0 and output[-1] != 0
    assert all(0 <= digit < 10 for digit in digits + output)
    trace.append({
        'step': step, 'value_before': before, 'width_before': width,
        'digits_lsf': digits[:], 'columns_lsf': columns, 'carries': carries,
        'terminal_carry': carries[-1], 'output_digits_lsf': output,
        'value_after': after, 'width_after': len(output),
    })
    digits = output
    orbit.append(after)

q, r, s = [entry['columns_lsf'] for entry in trace]
assert q == EXPECTED_Q
assert r == EXPECTED_R
assert all(low_source(x) for x in r)
clock = [entry['terminal_carry'] for entry in trace]
assert clock == [1, 0, 0]
assert s[5] == 18
palindromes = [str(n) == str(n)[::-1] for n in orbit]
assert palindromes == [False, False, False, False]

runs = []
i = 0
while i < len(q):
    if q[i] != 9:
        i += 1
        continue
    a = i
    while i < len(q) and q[i] == 9:
        i += 1
    b = i
    assert 0 < a < b < len(q)
    u, v = q[a - 1], q[b]
    assert u != 9 and v != 9 and b - a >= 2
    assert long_nine_flanks(u, v)
    alpha = trace[1]['carries'][a]
    beta = trace[1]['carries'][len(q) - b]
    runs.append({'a': a, 'b': b, 'flanks': [u, v],
                 'LongNineFlanks': True, 'actual_alpha': alpha, 'actual_beta': beta})
assert [(x['a'], x['b']) for x in runs] == [(5, 7), (9, 11)]

report = {
    'kind': 'single_supplied_canonical_control',
    'search_or_census_performed': False,
    'input_origin': 'Exact digits 和 candidate coefficient rows supplied by task owner.',
    'digits_lsf': DIGITS, 'canonical_value': initial_value,
    'orbit_values_t0_through_t3': orbit, 'palindrome_flags': palindromes,
    'actual_terminal_clock': clock, 'trace': trace,
    'original_maximal_nine_runs': runs,
    'whole_first_successor_LowSource': True,
    'second_successor_index5': s[5],
    'third_step_palindrome': False,
    'scope': 'The same actual100 history has no palindrome at steps0,1,2,3. No196 orbit membership or all-time assertion is made.',
    'verification_status': 'Transparent arithmetic calculation; Lean source/gates tracked separately.',
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
out = Path(__file__).with_name('control_trace_second.json')
out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'canonical_value': initial_value, 'orbit': orbit, 'clock': clock,
                  'palindrome_flags': palindromes, 'q': q, 'r': r, 's': s,
                  'runs': runs, 'report_sha256': hashlib.sha256(out.read_bytes()).hexdigest()}, indent=2))
