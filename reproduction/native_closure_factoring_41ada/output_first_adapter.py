"""Emit the exact output-first existential factorization of native closure.

No solver call is made here. The caller must separately bind the accepted
Lean equivalence and finite-table receipt before dispatch. Original DFA,
global safety, retained samples and independent candidate checks are unchanged.
"""
from pathlib import Path
import hashlib
import json
import sys

FOLDED_SHA = "5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a"
ROW_TABLE_SHA = "f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def add_output_first_closure(learner, vendor_dir):
    vendor_dir = Path(vendor_dir).resolve()
    path = vendor_dir / "folded.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() == FOLDED_SHA,
            "Pinned native transducer changed")
    folded = sys.modules.get("folded")
    require(folded is not None and Path(folded.__file__).resolve() == path,
            "A different transducer module is loaded")
    require(not getattr(learner, "_direct_closure_applied", False),
            "A complete closure block was already emitted")
    n = learner.k
    require(type(n) is int and n > 0, "Positive original DFA state count required")
    states = [s for s in folded.states(10) if s != folded.INVALID]
    indices = {s: i for i, s in enumerate(states)}
    require(len(states) == 45 and len(indices) == 45 and states[0] == folded.INIT,
            "Native state indexing changed")
    ends = folded.end_letters(10)
    source_outputs, groups, short, long, rows = set(), {}, [], [], []
    for s in states:
        for letter in range(19):
            for target, out, _ in folded.step(s, letter, 10):
                if target == folded.INVALID:
                    continue
                require(target in indices and 0 <= out < 19, "Invalid native transition")
                source_outputs.add((s, out))
                groups.setdefault((target, letter), []).append((s, out))
                rows.append({"source": indices[s], "input": letter,
                             "target": indices[target], "output": out})
        for z, end in enumerate(ends):
            for tail, _ in folded.finish(s, end, 10):
                if tail is None:
                    continue
                require(len(tail) in (1, 2), "Unexpected native terminal length")
                if len(tail) == 1:
                    short.append((s, z, ends.index(tail[0])))
                else:
                    out, end2 = tail
                    require(0 <= out < 19, "Invalid long-finish letter")
                    long.append((s, z, out, ends.index(end2)))
    rows.sort(key=lambda r: (r["source"], r["input"], r["target"], r["output"]))
    row_bytes = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode("ascii")
    require(hashlib.sha256(row_bytes).hexdigest() == ROW_TABLE_SHA,
            "Exact finite transition table differs")
    ordered_outputs = sorted(source_outputs, key=lambda k: (indices[k[0]], k[1]))
    ordered_groups = sorted(groups, key=lambda k: (indices[k[0]], k[1]))
    require(all(len(v) == len(set(v)) for v in groups.values()),
            "Duplicate source/output in a target/input group")
    long_targets = sorted({(out, slot) for _, _, out, slot in long})
    singletons = sum(len(groups[key]) == 1 for key in ordered_groups)
    links = sum(len(groups[key]) for key in ordered_groups if len(groups[key]) != 1)
    require((len(rows), len(ordered_outputs), len(ordered_groups), singletons,
             links, len(short), len(long), len(long_targets)) ==
            (872, 492, 80, 3, 869, 46, 205, 19), "Exact native grouping changed")

    before = learner.ids.top
    var = lambda *key: learner.ids.id(key)
    rc = lambda a, b, s: var("Rc", a, b, s)
    zed = lambda a, p2, s, out: var("FoZ", a, p2, s, out)
    d = lambda a, letter, p: var("d", a, letter, p)
    last = lambda b, out, slot: var("FcFinal", b, out, slot)
    counts = {"initial": 0, "output": 0, "collect": 0,
              "input": 0, "short": 0, "long": 0, "last_output": 0}
    def emit(family, clause):
        learner.clause(clause)
        counts[family] += 1
    emit("initial", [rc(0, 0, folded.INIT)])
    for s, out in ordered_outputs:
        for a in range(n):
            for b in range(n):
                for p2 in range(n):
                    emit("output", [-rc(a, b, s), -d(b, out, p2), zed(a, p2, s, out)])
    for target, letter in ordered_groups:
        sources = groups[(target, letter)]
        for a in range(n):
            for p2 in range(n):
                if len(sources) == 1:
                    s, out = sources[0]
                    collected = zed(a, p2, s, out)
                else:
                    collected = var("FoY", a, p2, target, letter)
                    for s, out in sources:
                        emit("collect", [-zed(a, p2, s, out), collected])
                for p in range(n):
                    emit("input", [-collected, -d(a, letter, p), rc(p, p2, target)])
    for s, slot, slot2 in short:
        for a in range(n):
            for b in range(n):
                emit("short", [-rc(a, b, s), -learner.e(a, slot), learner.e(b, slot2)])
    for s, slot, out, slot2 in long:
        for a in range(n):
            for b in range(n):
                emit("long", [-rc(a, b, s), -learner.e(a, slot), last(b, out, slot2)])
    for out, slot in long_targets:
        for b in range(n):
            for p2 in range(n):
                emit("last_output", [-last(b, out, slot), -d(b, out, p2), learner.e(p2, slot)])
    expected = {"initial": 1, "output": 492*n**3, "collect": 869*n*n,
                "input": 80*n**3, "short": 46*n*n,
                "long": 205*n*n, "last_output": 19*n*n}
    require(counts == expected, "Output-first closure clause accounting changed")
    require(sum(counts.values()) == 1 + 572*n**3 + 1139*n*n,
            "Output-first closure total changed")
    learner._direct_closure_applied = True
    return {
        "states": n, "closure_clauses": sum(counts.values()), "clause_families": counts,
        "new_variables": learner.ids.top - before, "original_closure_predicate_preserved": True,
        "representation": "output-first-native-target-input-sharing",
        "transducer_sha256": FOLDED_SHA, "canonical_rows_sha256": ROW_TABLE_SHA,
        "native_states": 45, "transducer_arcs": 872, "source_output_pairs": 492,
        "target_input_pairs": 80, "shared_target_groups": 77, "singleton_alias_groups": 3,
        "long_finish_targets": 19, "partial": False, "bfs_symmetry": False,
        "existing_transition_clauses_skipped": 0, "transition_clauses_emitted": 0,
        "safety_clauses_emitted": 0, "solver_calls": 0,
        "independent_candidate_checks_required": True,
        "lean_equivalence_required_before_dispatch": True,
        "lean_theorem_asserted_by_this_program": False,
    }
