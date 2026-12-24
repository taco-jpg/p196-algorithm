#!/usr/bin/env python3
"""Read back exactly the sixteen recorded rows using the existing inverse equations.

This is an audit of fixed rows, not a new prefix census. The Lean certificate
checks the complete repository inverse independently and also checks all short
source words. Python success is computational evidence, not Lean acceptance.
"""
import argparse
import json
from pathlib import Path

def carry(a, c):
    return (a + c) // 10

def digit(a, c):
    return (a + c) % 10

def no_overflow_pred(p, low, high):
    if not p:
        return [[]]
    out = []
    for a in range(19):
        for inward in range(2):
            if carry(a, inward) == high and p[0] == digit(a, low) + digit(a, inward):
                out.extend([a] + tail for tail in
                           no_overflow_pred(p[1:], carry(a, low), inward))
    return out

def overflow_tail_pred(p, previous, low, high):
    if not p:
        return [[]] if any(carry(previous, z) == high for z in range(2)) else []
    out = []
    for a in range(19):
        for inward in range(2):
            if carry(previous, inward) == high and p[0] == digit(a, low) + digit(previous, inward):
                out.extend([a] + tail for tail in
                           overflow_tail_pred(p[1:], a, carry(a, low), inward))
    return out

def predecessors(p):
    out = [s for s in no_overflow_pred(p, 0, 0) if s[0] > 0]
    if p and 0 < p[0] <= 10:
        first = p[0] + 9 if p[0] <= 9 else 9
        out.extend([first] + tail for tail in
                   overflow_tail_pred(p[1:], first, carry(first, 0), 1))
    return out

def word_code(word):
    code = 1
    for digit_value in word:
        code = 19 * code + digit_value
    return code

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path,
                        default=Path(__file__).with_name("prefix11011_certificate.json"))
    args = parser.parse_args()
    data = json.loads(args.data.read_text())
    rows = data["rows"]
    assert len(rows) == 16
    by_word = {tuple(row["row"]): row for row in rows}
    assert len(by_word) == len(rows)
    for row in rows:
        word = row["row"]
        actual = predecessors(word)
        assert sorted(actual) == sorted(row["predecessors"]), (word, actual)
        assert row["code"] == word_code(word)
        assert len(word) == 4 and all(0 <= x < 19 for x in word)
        for previous in actual:
            assert tuple(previous) in by_word, (word, previous)
            assert by_word[tuple(previous)]["rank"] < row["rank"], (word, previous)
    assert by_word[tuple(data["target"])]["rank"] == data["rank"] == 7
    assert sorted(predecessors([10, 7, 9, 13])) == [[5, 3, 9, 16], [5, 3, 14, 16]]
    print("PASS: exactly 16 fixed rows; complete inverse equality; all rank edges decrease; target rank 7.")

if __name__ == "__main__":
    main()
