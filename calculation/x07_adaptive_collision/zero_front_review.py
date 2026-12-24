#!/usr/bin/env python3
"""Independent one-step review of the proposed zero-front equations.

This checks finite actual decimal words, never long orbits. It supplies
computational review evidence, not an all-width theorem or a Lychrel claim.
"""
from pathlib import Path
import json


def potential(p):
    return 0 if p <= 1 else 1 if p <= 3 else 2 if p <= 7 else 3


def front_value(p, d, g):
    a = (p + d) // 10
    return (1 if a == 1 else (p + d) % 10 + p % 10) if g == 0 else p % 10 + a


def normalize(q):
    carries = [0]
    digits = []
    for p in q:
        z = p + carries[-1]
        digits.append(z % 10)
        carries.append(z // 10)
    if carries[-1]:
        digits.append(carries[-1])
    output_pairs = [a + b for a, b in zip(digits, reversed(digits))]
    return carries, digits, output_pairs


def integer_of_digits(digits):
    return sum(d * 10 ** i for i, d in enumerate(digits))


def examine(digits, lo, hi):
    q = [a + b for a, b in zip(digits, reversed(digits))]
    L = len(q)
    assert 1 <= lo and hi < L and hi - lo >= 2
    assert all(q[i] == 0 for i in range(lo, hi))
    carries, result_digits, output = normalize(q)
    n = integer_of_digits(digits)
    actual = n + int(str(n)[::-1])
    assert integer_of_digits(result_digits) == actual
    g = carries[L]
    p_left, d_left = q[lo - 1], carries[lo - 1]
    p_right, d_right = q[hi], carries[L - hi - 1]
    a, b = carries[lo], carries[L - hi]
    assert a == (p_left + d_left) // 10
    assert b == (p_right + d_right) // 10
    left_loss = a if g == 0 else 1
    right_loss = b if g == 0 else 0
    new_lo, new_hi = lo + left_loss, hi - right_loss
    assert new_lo <= new_hi
    assert all(output[i] == 0 for i in range(new_lo, new_hi))
    assert output[new_lo - 1] == front_value(p_left, d_left, g)
    assert output[new_hi] == front_value(p_right, d_right, g)
    old_P = potential(p_left) + potential(p_right)
    new_P = potential(output[new_lo - 1]) + potential(output[new_hi])
    assert 4 * (left_loss + right_loss) + new_P <= old_P + 2 + 2 * g
    return g, a, b


def main():
    table_cases = 0
    for p in range(19):
        for d in range(2):
            for g in range(2):
                a = (p + d) // 10
                cost = a if g == 0 else 0
                assert 4 * cost + potential(front_value(p, d, g)) <= potential(p) + 1 - g
                table_cases += 1

    state = 196
    def random_digit():
        nonlocal state
        state = (1664525 * state + 1013904223) % (2 ** 32)
        return state % 10

    count = 0
    controls = {}
    for L in range(4, 21):
        for lo in range(1, L - 2):
            for hi in range(lo + 2, L):
                for _ in range(4):
                    digits = [random_digit() for _ in range(L)]
                    if digits[-1] == 0:
                        digits[-1] = 1
                    for i in range(lo, hi):
                        digits[i] = 0
                        digits[L - 1 - i] = 0
                    control = examine(digits, lo, hi)
                    key = ','.join(map(str, control))
                    controls[key] = controls.get(key, 0) + 1
                    count += 1

    # Essential hypothesis check: the no-overflow frontier equation is false
    # for a singleton zero run when both incoming carries equal one.
    digits = [0, 1, 0, 9, 1]
    q = [a + b for a, b in zip(digits, reversed(digits))]
    carries, result_digits, output = normalize(q)
    assert q == [1, 10, 0, 10, 1]
    assert carries[5] == 0 and carries[2] == 1
    assert output[2] == 2 and front_value(q[1], carries[1], 0) == 1
    result = {
        'status': 'COMPUTATIONAL_REVIEW_ONLY',
        'finite_local_table_cases': table_cases,
        'actual_one_step_words': count,
        'widths': [4, 20],
        'controls_g_a_b': controls,
        'formula_mismatches_under_stated_hypotheses': 0,
        'singleton_counterexample': {
            'n': integer_of_digits(digits),
            'next': integer_of_digits(result_digits),
            'q': q,
            'q_next': output,
            'lo': 2,
            'hi': 3,
            'predicted_front_without_span_hypothesis': 1,
            'actual_front': 2,
        },
    }
    path = Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
