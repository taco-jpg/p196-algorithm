"""Emit an existentially factored version of the exact native closure block.

This module emits no DFA/safety/sample clauses and performs no solver call.
The constructor must separately bind the accepted Lean equivalence/table
receipt before dispatch. Original global candidate checkers remain mandatory.
"""
from pathlib import Path
import hashlib
import sys

FOLDED_SHA = "5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def add_factored_closure(learner, vendor_dir):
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
    active, groups, short, long = [], {}, [], []
    for s in states:
        for a in range(19):
            rows = [r for r in folded.step(s, a, 10) if r[0] != folded.INVALID]
            if rows:
                active.append((s, a))
            for target, out, _ in rows:
                require(target in indices and 0 <= out < 19, "Invalid native transition")
                groups.setdefault((target, out), []).append((s, a))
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
    ordered = sorted(groups, key=lambda k: (indices[k[0]], k[1]))
    require(all(len(v) == len(set(v)) for v in groups.values()),
            "Duplicate source in a native target group")
    long_targets = sorted({(out, slot) for _, _, out, slot in long})
    singletons = sum(len(groups[key]) == 1 for key in ordered)
    links = sum(len(groups[key]) for key in ordered if len(groups[key]) != 1)
    require((len(active), sum(map(len, groups.values())), len(ordered),
             singletons, links, len(short), len(long), len(long_targets)) ==
            (458, 872, 510, 167, 705, 46, 205, 19), "Exact native grouping changed")

    before = learner.ids.top
    var = lambda *key: learner.ids.id(key)
    rc = lambda a, b, s: var("Rc", a, b, s)
    x = lambda p, b, s, letter: var("X", p, b, s, letter)
    d = lambda a, letter, p: var("d", a, letter, p)
    last = lambda b, out, slot: var("FcFinal", b, out, slot)
    counts = {"initial": 0, "input": 0, "collect": 0,
              "edge": 0, "short": 0, "long": 0, "last_output": 0}
    def emit(family, clause):
        learner.clause(clause)
        counts[family] += 1
    emit("initial", [rc(0, 0, folded.INIT)])
    for s, letter in active:
        for a in range(n):
            for b in range(n):
                for p in range(n):
                    emit("input", [-rc(a, b, s), -d(a, letter, p), x(p, b, s, letter)])
    for target, out in ordered:
        sources = groups[(target, out)]
        for p in range(n):
            for b in range(n):
                if len(sources) == 1:
                    s, letter = sources[0]
                    collected = x(p, b, s, letter)
                else:
                    collected = var("FcEdge", p, b, target, out)
                    for s, letter in sources:
                        emit("collect", [-x(p, b, s, letter), collected])
                for p2 in range(n):
                    emit("edge", [-collected, -d(b, out, p2), rc(p, p2, target)])
    for s, z, slot in short:
        for a in range(n):
            for b in range(n):
                emit("short", [-rc(a, b, s), -learner.e(a, z), learner.e(b, slot)])
    for s, z, out, slot in long:
        for a in range(n):
            for b in range(n):
                emit("long", [-rc(a, b, s), -learner.e(a, z), last(b, out, slot)])
    for out, slot in long_targets:
        for b in range(n):
            for p in range(n):
                emit("last_output", [-last(b, out, slot), -d(b, out, p), learner.e(p, slot)])
    expected = {"initial": 1, "input": 458*n**3, "collect": 705*n*n,
                "edge": 510*n**3, "short": 46*n*n,
                "long": 205*n*n, "last_output": 19*n*n}
    require(counts == expected, "Factored closure clause accounting changed")
    require(sum(counts.values()) == 1 + 968*n**3 + 975*n*n,
            "Factored closure total changed")
    learner._direct_closure_applied = True
    return {
        "states": n, "closure_clauses": sum(counts.values()), "clause_families": counts,
        "new_variables": learner.ids.top - before, "original_closure_predicate_preserved": True,
        "representation": "shared-native-targets-and-one-letter-final-observations",
        "transducer_sha256": FOLDED_SHA, "native_states": 45,
        "active_state_letters": 458, "transducer_arcs": 872,
        "shared_target_groups": 343, "singleton_alias_groups": 167,
        "long_finish_targets": 19, "partial": False, "bfs_symmetry": False,
        "existing_transition_clauses_skipped": 0, "transition_clauses_emitted": 0,
        "safety_clauses_emitted": 0, "solver_calls": 0,
        "independent_candidate_checks_required": True,
        "lean_equivalence_required_before_dispatch": True,
        "lean_theorem_asserted_by_this_program": False,
    }
