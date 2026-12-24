"""Source-only checks of fixed queries to existing accepted prefix APIs.

The Lean counterparts are BDeltaOneIncomingProfiles.lean.  This script does
not compile Lean, run a checker, generate an inverse graph, or establish
actual196 membership of the surviving local prefix.
"""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "dependency_recovery/cache/lean"
SOURCE = ROOT / "lean/P196Research13/BDeltaOneIncomingProfiles.lean"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
sub = lambda a, b: max(a - b, 0)


def no_pred(word, x=0, y=0):
    if not word:
        return [[]]
    v, *tail = word
    result = []
    for b, z in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        a = sub(sub(v + 10 * (b + y), x), z) // 2
        if a < 19 and (a + x) // 10 == b and (a + z) // 10 == y and \
                v == (a + x) % 10 + (a + z) % 10:
            result.extend([a] + rest for rest in no_pred(tail, b, z))
    return result


def ov_tail(word, prev, x, y):
    if not word:
        return [[]] if prev // 10 == y or (prev + 1) // 10 == y else []
    v, *tail = word
    result = []
    for b, z in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        a = sub(sub(sub(v + 10 * y, prev), z) + 10 * b, x)
        if a < 19 and (a + x) // 10 == b and (prev + z) // 10 == y and \
                v == (a + x) % 10 + (prev + z) % 10:
            result.extend([a] + rest for rest in ov_tail(tail, a, b, z))
    return result


def pred(word):
    result = [row for row in no_pred(word) if row and row[0] > 0]
    v, *tail = word
    if 0 < v <= 10:
        a = v + 9 if v <= 9 else 9
        result.extend([a] + rest for rest in ov_tail(tail, a, a // 10, 1))
    return result


def parse_tree(expression):
    tokens = re.findall(r"\(|\)|\.node|\.empty|leaf\d+|\d+", expression)
    index = 0

    def parse():
        nonlocal index
        token = tokens[index]
        index += 1
        if token == "(":
            node = parse()
            assert tokens[index] == ")"
            index += 1
            return node
        if token == ".empty":
            return None
        if token.startswith("leaf"):
            return token
        assert token == ".node"
        key, rank = int(tokens[index]), int(tokens[index + 1])
        index += 2
        return key, rank, parse(), parse()

    value = parse()
    assert index == len(tokens)
    return value


tree_files = [BASE / "P196/Agent124ForwardInvariant" / name for name in
              ["A124W3Data000.lean", "A124W3Data001.lean", "A124W3Tree.lean"]]
trees = {}
for file in tree_files:
    for line in file.read_text().splitlines():
        match = re.match(r"def (leaf\d+|fset) : CodeTree := (.*)$", line)
        if match:
            trees[match[1]] = parse_tree(match[2])


def old_guard(word):
    code = 1
    for value in word:
        code = 19 * code + value
    node, trail = trees["fset"], []
    while node is not None:
        if isinstance(node, str):
            node = trees[node]
            continue
        key, rank, left, right = node
        trail.append(key)
        if code == key:
            return {"word": word, "wordCode": code, "lookup": rank, "path": trail}
        node = left if code < key else right
    return {"word": word, "wordCode": code, "lookup": None, "path": trail}


fixed = [([9, 17, 1], [[4, 18, 10]]), ([9, 17, 10], [[4, 18, 14]]),
         ([4, 18, 10], [[2, 9, 5]]), ([4, 18, 14], [[2, 9, 7]])]
queries = []
for word, expected in fixed:
    actual = no_pred(word)
    assert actual == expected
    queries.append({"API": "Agent124.FastPred.noPred2", "target": word,
                    "low_carry": 0, "high_carry": 0, "result": actual})
for word, expected in [([2, 9, 5], [[1, 4, 12]]),
                       ([2, 9, 7], [[1, 4, 13], [11, 7, 0], [11, 16, 0], [11, 16, 9]])]:
    actual = pred(word)
    assert actual == expected
    queries.append({"API": "Agent124.FastPred.pred2", "target": word, "result": actual})
guards = [old_guard(word) for word in [[11, 16, 0], [11, 16, 9], [11, 7, 0]]]
assert [row["lookup"] for row in guards] == [None, None, 0]

record = {
    "status": "SOURCE_ONLY_STATIC_CHECKS_NOT_LEAN_VERIFICATION",
    "lean_source": str(SOURCE), "lean_source_sha256": sha(SOURCE),
    "source_bytes": SOURCE.stat().st_size,
    "queries": queries, "existing_guard_queries": guards,
    "original_tree_sources": [{"path": str(p), "sha256": sha(p)} for p in tree_files],
    "original_inverse_source": {
        "path": str(BASE / "P196/Agent117P2641/Agent124FastPred.lean"),
        "sha256": sha(BASE / "P196/Agent117P2641/Agent124FastPred.lean")},
    "significance": "The old W3 guard excludes two overflowing alternatives but retains [11,7,0].",
    "new_inverse_census": False, "new_forward_closure": False,
    "lean_compilation_performed": False, "kernel_replay_performed": False,
    "actual196_membership_claimed_for_surviving_prefix": False,
}
destination = ROOT / "research/notes/BDeltaOneIncomingProfiles_static.json"
destination.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({"receipt": str(destination), "sha256": sha(destination),
                  "lean_source_sha256": sha(SOURCE), "source_bytes": SOURCE.stat().st_size,
                  "fixed_inverse_queries": len(queries), "fixed_guard_queries": len(guards)}))
