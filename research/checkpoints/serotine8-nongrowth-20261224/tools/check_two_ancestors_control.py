"""Reproduce the single explicit control; no search or theorem acceptance."""
from pathlib import Path
import hashlib
import json


def reverse_decimal(n):
    return int(str(n)[::-1])


def paired_word(n):
    digits = [int(c) for c in reversed(str(n))]
    return [a + b for a, b in zip(digits, reversed(digits))]


def terminal_carry(word):
    carry = 0
    for coefficient in word:
        carry = (coefficient + carry) // 10
    return carry


start = 29091007
trace = [start]
for _ in range(5):
    trace.append(trace[-1] + reverse_decimal(trace[-1]))
words = [paired_word(n) for n in trace]
bits = [terminal_carry(q) for q in words[:-1]]
palindromes = [n == reverse_decimal(n) for n in trace]
expected_trace = [29091007, 99110099, 198111298, 1090223189,
                  10903444090, 19947874991]
expected_words = [[9, 9, 0, 10, 10, 0, 9, 9],
                  [18, 18, 1, 1, 1, 1, 18, 18],
                  [9, 18, 10, 2, 2, 2, 10, 18, 9]]
assert trace == expected_trace
assert words[:3] == expected_words
assert bits == [0, 1, 1, 1, 0]
assert palindromes == [False] * 5 + [True]
assert start % 11 == 0 and start % 9 == 1
assert bits == [len(str(b)) - len(str(a)) for a, b in zip(trace, trace[1:])]
root = Path(__file__).resolve().parents[1]
source = root / "draft/IncomingEighteenPair.lean.txt"
receipt = {
    "schema": "p196-fixed-decimal-control-v1",
    "status": "FIXED_ARITHMETIC_CHECK_PASSED_LEAN_PENDING",
    "start": start,
    "trace": trace,
    "complete_paired_words": words,
    "actual_terminal_carries": bits,
    "palindrome_flags": palindromes,
    "initial_residues": {"mod11": start % 11, "mod9": start % 9},
    "lean_source": "draft/IncomingEighteenPair.lean.txt",
    "lean_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "lean_endpoint": "Direct196Nongrowth.two_ancestors_eighteen_first_hit_control",
    "scope": "One literal ordinary-integer control. No search,196 membership, or accepted Lean result.",
}
destination = root / "two_ancestors_control.json"
destination.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, sort_keys=True))
