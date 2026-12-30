"""Necessary preflight for the compact learner's literal-196 DFA matrix.

Input: row-major little-endian uint32 transitions, 19 columns, initial state 0.
The accepted PaddedAliases words supply mandatory accepting cells, so this
test works before terminal bits are selected. Survival is not a certificate.
The binary parser and matrix-to-trace binding are executable evidence; the
mathematical providers are ZeroOrbitGuard, LinearZeroGuard, PaddedAliases,
and ArrivalCases.fork79. No old matrix search or arithmetic path is rerun.
"""
from __future__ import annotations
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import sys
from typing import Sequence

FORCED = (
    (59, (8,15,15,13,9,10,8,10,12,8,5,7,7,4), 6),
    (74, (17,1,7,16,9,6,3,9,6,10,8,16,3,12,11,15,2), 6),
    (96, (15,13,12,10,12,10,7,13,6,17,7,3,13,16,12,10,15,3,16,18,8,2), 6),
    (109, (5,8,8,11,7,5,4,4,11,11,8,11,10,12,18,15,8,6,9,6,9,15,8,10,10), 2),
    (118, (17,7,11,9,18,9,0,6,11,0,5,17,14,16,11,9,9,0,13,18,9,1,12,18,8,7), 2),
)
PREFIX = (1,0,0,0)
FAMILIES = (("fsnE", (0,0,5,18,13), 6, 11),
            ("efoC", (0,0,4,5,14), 2, 10))
FORK_LEFT = (6,10,11,12,12,17,9,2,10)
FORK_RIGHT = (6,10,11,12,12,17,9,2,15)
FORK_TAIL = (16,14,9,10,7,2,9,8,1,2)

def encode(word: Sequence[int], center: int | None) -> str:
    return "".join(chr(97 + x) for x in word) + chr(65 if center is None else 66 + center // 2)

def load_matrix(path: Path) -> array:
    size = path.stat().st_size
    if size == 0 or size % 76:
        raise ValueError("Expected a positive whole number of 19-uint32 rows")
    values = array("I")
    if values.itemsize != 4:
        raise ValueError("This Python build does not supply 32-bit unsigned arrays")
    with path.open("rb") as stream:
        values.fromfile(stream, size // 4)
    if sys.byteorder != "little":
        values.byteswap()
    return values

def run(table: Sequence[int], word: Sequence[int], state: int = 0) -> int:
    for letter in word:
        state = table[19 * state + letter]
    return state

def trace(table: Sequence[int], word: Sequence[int]) -> list[int]:
    states = [0]
    for letter in word:
        states.append(table[19 * states[-1] + letter])
    return states

def preflight(table: Sequence[int], *, check_fork: bool = True) -> dict:
    """Return a replayable obstruction or scoped survival; never return SAFE."""
    n = len(table) // 19
    if n == 0 or len(table) != 19 * n or min(table) < 0 or max(table) >= n:
        raise ValueError("Matrix shape or transition destination is invalid")
    forced = {}
    for time, word, center in FORCED:
        forced.setdefault((run(table, word), center), (time, word))
    left, right = run(table, FORK_LEFT), run(table, FORK_RIGHT)
    if check_fork and left == right:
        return dict(status="REFUTED", reason="fork79", states=n,
                    theorem="Fusion196.Arrival.fork79", equal_state=left,
                    left=list(FORK_LEFT), right=list(FORK_RIGHT),
                    left_trace=trace(table, FORK_LEFT), right_trace=trace(table, FORK_RIGHT),
                    ordinary_palindrome_steps=15, legacy_distance=14,
                    proof="79 14 " + encode(FORK_RIGHT + FORK_TAIL, None),
                    zero_states_tested=0)

    state = run(table, PREFIX)
    visited = {}
    while state not in visited:
        padding = len(visited)
        if padding >= n:
            raise AssertionError("A finite transition orbit exceeded its state count")
        visited[state] = padding
        for family, suffix, center, depth in FAMILIES:
            cell = run(table, suffix, state)
            if (cell, center) in forced:
                time, positive = forced[(cell, center)]
                alias = PREFIX + (0,) * padding + suffix
                return dict(status="REFUTED", reason="forced_padding_collision",
                            states=n, family=family, padding=padding,
                            complete_zero_length=5 + padding, center=center,
                            equal_state=cell, forced_time=time,
                            forcing_theorem=f"Fusion196.Padded.forced{time}",
                            rejection_theorem=f"Fusion196.Padded.{family}_rejected",
                            positive=list(positive), negative=list(alias),
                            positive_trace=trace(table, positive), negative_trace=trace(table, alias),
                            ordinary_palindrome_steps=depth, legacy_distance=depth - 1,
                            proof=f"{time} {depth - 1} " + encode(alias, center),
                            zero_states_tested=padding + 1,
                            zero_prefix=list(visited), fork79_distinct=left != right)
        state = table[19 * state]

    return dict(status="NECESSARY_GUARDS_SURVIVE", states=n,
                zero_states_tested=len(visited), zero_orbit=list(visited),
                cycle_start=visited[state], cycle_length=len(visited) - visited[state],
                fork79_distinct=left != right,
                scope="All natural padding lengths checked against five forced accepting cells; no safety or closure conclusion")

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = preflight(load_matrix(args.matrix))
    with args.matrix.open("rb") as stream:
        result["matrix_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
    result.update(matrix_bytes=args.matrix.stat().st_size, initial_state=0, alphabet_size=19)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")
    return 2 if result["status"] == "REFUTED" else 0

if __name__ == "__main__":
    raise SystemExit(main())
