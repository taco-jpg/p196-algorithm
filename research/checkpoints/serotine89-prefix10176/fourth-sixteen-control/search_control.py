#!/usr/bin/env python3
"""Bounded complete-word search; no Lean/checker invocation.

Enumerate symmetric C words at widths 8..15 with prefix (3,10,16,16),
free pairs 0..18, odd center even. One word supplies the SAME history.
Times 0..4 are C,D,E,F,Q; outgoing carries at times 0..7 are 00101000.
Physical pair updates filter before literal ordinary integer simulation.
Retain only the first actual control whose first palindrome is at time 8.
Exhausting these finite widths implies no universal exclusion.
"""

from collections import Counter
from itertools import product
from pathlib import Path
import hashlib
import json
import time

MIN_WIDTH, MAX_WIDTH = 8, 15
INPUT_PREFIX = (3, 10, 16, 16)
PREFIXES = {1: (7, 1, 14), 2: (14, 3, 9), 3: (5, 8, 13), 4: (10, 17, 6)}
CLOCK = (0, 0, 1, 0, 1, 0, 0, 0)
OUTPUT = Path(__file__).resolve().with_name('search_result.json')


def carries(word):
    values = [0]
    for q in word:
        values.append((q + values[-1]) // 10)
    return values


def update(word):
    cs = carries(word)
    ds = [(q + cs[i]) % 10 for i, q in enumerate(word)]
    if cs[-1]:
        ds.append(cs[-1])
    assert ds[-1] != 0
    return tuple(a + b for a, b in zip(ds, reversed(ds))), cs, ds


def complete_words(width):
    free_count = width // 2 - 4
    assert free_count >= 0
    centers = range(0, 19, 2) if width % 2 else (None,)
    for free in product(range(19), repeat=free_count):
        half = INPUT_PREFIX + free
        for center in centers:
            word = half + (() if center is None else (center,)) + half[::-1]
            assert len(word) == width
            yield word


def filter_word(initial):
    word, trace = initial, []
    for t, expected in enumerate(CLOCK):
        nxt, cs, ds = update(word)
        if cs[-1] != expected:
            return None, 'terminal_carry_at_' + str(t)
        nt = t + 1
        if nt in PREFIXES and nxt[:3] != PREFIXES[nt]:
            return None, 'prefix_at_' + str(nt)
        palindrome = ds == ds[::-1]
        if palindrome and nt < 8:
            return None, 'earlier_palindrome_at_' + str(nt)
        if nt == 8 and not palindrome:
            return None, 'not_palindrome_at_8'
        trace.append({'input_pairword': list(word), 'input_carries': cs,
                      'output_digits_lsf': ds, 'output_pairword': list(nxt)})
        word = nxt
    return trace, None


def canonical_seed(word):
    """Valid split with nonzero high endpoint 3 and low endpoint 0."""
    width, ds = len(word), [0] * len(word)
    for i in range(width // 2):
        low = max(0, word[i] - 9)
        ds[i], ds[width - 1 - i] = low, word[i] - low
    if width % 2:
        assert word[width // 2] % 2 == 0
        ds[width // 2] = word[width // 2] // 2
    assert all(0 <= d <= 9 for d in ds) and ds[-1] == 3 and ds[0] == 0
    assert tuple(a + b for a, b in zip(ds, reversed(ds))) == word
    value = sum(d * 10 ** i for i, d in enumerate(ds))
    assert len(str(value)) == width
    return value


def ordinary_row(value, t):
    text = str(value)
    ds = [int(c) for c in text[::-1]]
    word = [a + b for a, b in zip(ds, reversed(ds))]
    return {'time': t, 'value': value, 'width': len(ds), 'digits_lsf': ds,
            'pairword': word, 'carries': carries(word), 'palindrome': text == text[::-1]}


def literal_control(initial, trace):
    value = canonical_seed(initial)
    rows = [ordinary_row(value, 0)]
    for t in range(8):
        value += int(str(value)[::-1])
        rows.append(ordinary_row(value, t + 1))
    assert rows[0]['pairword'] == list(initial)
    for t, item in enumerate(trace):
        assert rows[t]['pairword'] == item['input_pairword']
        assert rows[t]['carries'] == item['input_carries']
        assert rows[t + 1]['digits_lsf'] == item['output_digits_lsf']
        assert rows[t + 1]['pairword'] == item['output_pairword']
    assert tuple(row['carries'][-1] for row in rows[:-1]) == CLOCK
    assert [row['time'] for row in rows if row['palindrome']] == [8]
    assert all(tuple(rows[t]['pairword'][:3]) == p for t, p in PREFIXES.items())
    return {'seed': rows[0]['value'], 'first_palindrome_time': 8,
            'clock': list(CLOCK), 'rows': rows}


def save(report):
    temporary = OUTPUT.with_suffix('.tmp')
    temporary.write_text(json.dumps(report, indent=2) + '\n')
    temporary.replace(OUTPUT)


def main():
    started = time.monotonic()
    report = {'status': 'RUNNING_BOUNDED_SEARCH',
              'verification_status': 'COMPUTATIONAL_ONLY_NO_LEAN_EXECUTION',
              'search_source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'width_range': [MIN_WIDTH, MAX_WIDTH], 'input_prefix': list(INPUT_PREFIX),
              'expected_prefixes': {str(t): list(p) for t, p in PREFIXES.items()},
              'expected_clock': list(CLOCK), 'free_pair_entries': list(range(19)),
              'odd_center_entries': list(range(0, 19, 2)),
              'order': 'width ascending, free pairs lexicographic, center ascending',
              'candidates_checked': 0, 'literal_integer_simulations': 0,
              'per_width': [], 'control': None, 'universal_exclusion_claim': False}
    save(report)
    for width in range(MIN_WIDTH, MAX_WIDTH + 1):
        total = 19 ** (width // 2 - 4) * (10 if width % 2 else 1)
        entry = {'width': width, 'complete_candidates_in_scope': total,
                 'checked': 0, 'rejected': {}, 'exhausted': False}
        rejects = Counter()
        report['per_width'].append(entry)
        for initial in complete_words(width):
            entry['checked'] += 1
            report['candidates_checked'] += 1
            trace, reason = filter_word(initial)
            if reason is not None:
                rejects[reason] += 1
                continue
            report['literal_integer_simulations'] += 1
            report['control'] = literal_control(initial, trace)
            entry['rejected'] = dict(sorted(rejects.items()))
            report['status'] = 'FOUND_ACTUAL_FIRST_EIGHT_CONTROL'
            report['elapsed_seconds'] = time.monotonic() - started
            save(report)
            print(json.dumps({'status': report['status'], 'width': width,
                              'seed': report['control']['seed'],
                              'checked': report['candidates_checked']}))
            return
        assert entry['checked'] == total
        entry['rejected'] = dict(sorted(rejects.items()))
        entry['exhausted'] = True
        report['elapsed_seconds'] = time.monotonic() - started
        save(report)
    report['status'] = 'BOUNDED_WIDTHS_8_THROUGH_15_EXHAUSTED_NO_CONTROL'
    report['elapsed_seconds'] = time.monotonic() - started
    save(report)
    print(json.dumps({'status': report['status'], 'checked': report['candidates_checked'],
                      'elapsed_seconds': report['elapsed_seconds']}))


if __name__ == '__main__':
    main()
