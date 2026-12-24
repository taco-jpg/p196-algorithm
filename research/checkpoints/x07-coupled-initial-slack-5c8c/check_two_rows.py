#!/usr/bin/env python3
"""Inspect only two packed H rows; no graph search or Lean acceptance."""
import argparse, hashlib, json, re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", nargs="?", type=Path,
    default=Path("lean/P196/X07AdaptiveZeros/FrontTriplePotentialData.lean"))
args = parser.parse_args()
source = args.source.read_text()
digest = hashlib.sha256(source.encode()).hexdigest()
assert digest == "0b6da8a697d84b15ee5831de4fac1e66a496f9dde2f3077868a7f942d706ad10"
outer = int(re.search(r"private def tripleOuterCode\s*:\s*Nat\s*:=\s*(\d+)", source).group(1))
def decode(name):
    body = re.search(r"(?:private )?def " + name +
        r" \(i : Nat\) : Nat :=\s*(.*?)(?=\n(?:private )?(?:def|theorem) |\Z)",
        source, re.S).group(1)
    tokens = re.findall(r"if|then|else|i|<|\d+", body)
    pos = 0
    def take():
        nonlocal pos
        value = tokens[pos]; pos += 1
        return value
    def parse():
        token = take()
        if token != "if": return int(token)
        assert take() == "i" and take() == "<"
        bound = int(take())
        assert take() == "then"
        yes = parse()
        assert take() == "else"
        return bound, yes, parse()
    tree = parse()
    assert pos == len(tokens)
    def value(index):
        branch = tree
        while isinstance(branch, tuple):
            branch = branch[1] if index < branch[0] else branch[2]
        return branch
    return value
slice_value, matrix_value, row_value = map(decode,
    ("tripleSliceCode", "tripleMatrixCode", "tripleRowCode"))
rows = []
for p, f in ((6, 14), (2, 9)):
    si = outer // 16**7 % 16
    mi = slice_value(si) // 256**p % 256
    ri = matrix_value(mi) // 512**f % 512
    packed = row_value(ri)
    values = [2 * (packed // 7**t % 7) for t in range(19)]
    rows.append({"a": 8, "p": p, "f": f, "slice_id": si, "matrix_id": mi,
        "row_id": ri, "row_code": packed,
        "values_t0_through18": values, "maximum": max(values)})
print(json.dumps({"source_sha256": digest, "finite_evaluations": 38,
    "rows": rows, "status": "exact_source_data_evaluation_not_yet_Lean_verified"}, indent=2))
