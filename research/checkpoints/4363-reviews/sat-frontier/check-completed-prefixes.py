#!/usr/bin/env python3
"""Independent exhaustive DFS-frontier controls for the exact two adapter helpers.
No P196 model, SAT solver, propagation, or owner-source mutation is performed.
"""
import ast, copy, hashlib, itertools, json, sys
from pathlib import Path
from types import SimpleNamespace

source_path, receipt_path = map(Path, sys.argv[1:3])
raw = source_path.read_bytes()
tree = ast.parse(raw, filename=str(source_path))
wanted = {"completed_prefixes", "blocker_clause"}
definitions = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in wanted]
assert {n.name for n in definitions} == wanted
namespace = {}
exec(compile(ast.Module(body=definitions, type_ignores=[]), str(source_path), "exec"), namespace)
completed_prefixes, blocker_clause = (namespace[n] for n in ("completed_prefixes", "blocker_clause"))

def cursor_after(order, domains, stop):
    """Independent plain DFS; stop only after recording an actually visited leaf."""
    if stop == 0:
        return [{"v": order[0], "values": domains[order[0]][:], "next": 0}], set()
    frames, assignment, visited, saved = [], {}, [], None
    def visit(depth):
        nonlocal saved
        v = order[depth]
        f = {"v": v, "values": domains[v][:], "next": 0}
        frames.append(f)
        for value in f["values"]:
            f["next"] += 1
            assignment[v] = value
            if depth + 1 == len(order):
                visited.append(tuple(assignment[i] for i in range(len(order))))
                if len(visited) == stop:
                    saved = copy.deepcopy(frames)
                    return True
            elif visit(depth + 1):
                return True
        frames.pop()
        return False
    assert visit(0) and saved is not None and len(visited) == stop
    return saved, set(visited)

def fake_encoder(domains):
    """Only domain and actual-width bit fields needed by the reviewed helper."""
    bits, nv = [], 1
    masks = [sum(1 << x for x in values) for values in domains]
    for values in domains:
        width = max(1, max(values).bit_length())
        if len(values) == 1:
            bits.append([1 if values[0] >> i & 1 else -1 for i in range(width)])
        else:
            row = []
            for _ in range(width):
                nv += 1
                row.append(nv)
            bits.append(row)
    return SimpleNamespace(model=SimpleNamespace(dom=masks), bits=bits)

def accepts(enc, clauses, leaf):
    truth = {1: True}
    for v, bits in enumerate(enc.bits):
        for i, lit in enumerate(bits):
            bit = bool(leaf[v] >> i & 1)
            if abs(lit) == 1:
                assert bit == (lit == 1)
            else:
                value = bit if lit > 0 else not bit
                assert abs(lit) not in truth or truth[abs(lit)] == value
                truth[abs(lit)] = value
    return all(any(truth[lit] if lit > 0 else not truth[-lit] for lit in clause)
               for clause in clauses)

cases = [
    ("three_variables", [0,1,2], [[2,0,1],[1,0],[3,0,2]], None),
    ("four_variables_permuted_order", [2,0,3,1], [[2,0],[0,2],[3,1,0],[1,0]], None),
    ("four_variables_narrowed_18_to_2_alias", [0,2,3,1],
     [[18,2,9],[1,0],[0,3],[1,0]], [[2,9],[1,0],[0,3],[1,0]]),
    ("three_variables_constant_narrowed", [2,1,0],
     [[2,0,1],[1,0],[3,0,2]], [[1],[0],[3,2]]),
]
checks, assignments = [], 0
for name, order, old, narrowed in cases:
    roots = old if narrowed is None else narrowed
    for a, b in zip(old, roots):
        assert set(b) <= set(a) and b
    universe = set(itertools.product(*roots))
    total = len(list(itertools.product(*old)))
    enc = fake_encoder(roots)
    for stop in range(total + 1):
        frames, completed = cursor_after(order, old, stop)
        prefixes = completed_prefixes(frames)
        generated = [blocker_clause(enc, p) for p in prefixes]
        clauses = [c for c in generated if c is not None]
        expected = universe - completed
        actual = {leaf for leaf in universe if accepts(enc, clauses, leaf)}
        assert actual == expected, (name, stop, sorted(actual ^ expected))
        assignments += len(universe)
        checks.append({"case": name, "completed_leaves": stop,
                       "frames": len(frames), "completed_prefixes": len(prefixes),
                       "already_impossible": sum(c is None for c in generated),
                       "remaining_leaves": len(actual), "status": "PASS"})

alias = fake_encoder([[2,9]])
assert len(alias.bits[0]) == 4
assert blocker_clause(alias, [(0,18)]) is None
assert accepts(alias, [], (2,)) and accepts(alias, [], (9,))
assert blocker_clause(alias, [(0,2),(0,9)]) is None
one = blocker_clause(alias, [(0,2)])
twice = blocker_clause(alias, [(0,2),(0,2)])
assert one == twice
assert not accepts(alias, [one], (2,)) and accepts(alias, [one], (9,))
const = fake_encoder([[2]])
constant_block = blocker_clause(const, [(0,2)])
assert constant_block is not None and not accepts(const, [constant_block], (2,))
assert blocker_clause(const, [(0,18)]) is None

receipt = {
    "status": "PASS_EXHAUSTIVE_COMPLETED_PREFIX_AND_BIT_BLOCKER_CONTROLS",
    "adapter_path": str(source_path), "adapter_sha256": hashlib.sha256(raw).hexdigest(),
    "control_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "helper_loading": "The two exact AST function bodies only; no adapter top-level imports, model builder, arithmetic circuits or solver.",
    "oracle": "Independent plain DFS records actual visited leaves; expected is all narrowed-root leaves minus those visits.",
    "case_count": len(checks), "assignment_comparisons": assignments,
    "explicit_alias_controls": {
        "old18_excluded_before_four_bit_encoding": True,
        "value2_and_value9_remain_allowed": True,
        "conflicting_duplicate_variable_is_impossible": True,
        "identical_duplicate_is_idempotent": True,
        "constant_true_prefix_blocks_every_root_leaf": True,
        "excluded_constant_value_is_impossible": True,
    },
    "cases": checks, "p196_model_loaded": False, "sat_solver_called": False,
    "lean_proof": False, "owner_source_mutated": False,
}
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({k: v for k, v in receipt.items() if k != "cases"}))
