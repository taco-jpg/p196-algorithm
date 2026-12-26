"""Emit native closure indexed by proved incoming-profile representatives.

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

REPRESENTATIVES = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32)
QUOTIENT_ROWS_SHA = "51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def add_source_union_closure(learner, vendor_dir):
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
    triples, short, long, rows = {}, [], [], []
    for s in states:
        for letter in range(19):
            for target, out, _ in folded.step(s, letter, 10):
                if target == folded.INVALID:
                    continue
                require(target in indices and 0 <= out < 19, "Invalid native transition")
                triples.setdefault((target, letter, out), set()).add(indices[s])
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

    require(len(REPRESENTATIVES) == 45 and len(set(REPRESENTATIVES)) == 27
            and all(0 <= i < 45 and REPRESENTATIVES[i] == i for i in REPRESENTATIVES),
            "Invalid incoming-profile retraction")
    normalized = {}
    for (target, letter, out), source_indices in triples.items():
        key = (states[REPRESENTATIVES[indices[target]]], letter, out)
        sources = tuple(dict.fromkeys(REPRESENTATIVES[i] for i in sorted(source_indices)))
        require(key not in normalized or normalized[key] == sources,
                "Incoming-profile equality is not satisfied by the native table")
        normalized[key] = sources
    triples = normalized
    quotient_rows = [
        {"source": i, "input": letter, "target": indices[target], "output": out}
        for (target, letter, out), sources in triples.items() for i in sources]
    quotient_rows.sort(key=lambda r: (r["source"], r["input"], r["target"], r["output"]))
    require(hashlib.sha256(json.dumps(quotient_rows, sort_keys=True,
            separators=(",", ":")).encode("ascii")).hexdigest() == QUOTIENT_ROWS_SHA,
            "Exact incoming-profile quotient table differs")

    ordered_triples = sorted(triples, key=lambda k: (indices[k[0]], k[1], k[2]))
    source_sets = sorted(set(triples.values()))
    applications = sorted({(v, out) for (_, _, out), v in triples.items()})
    target_apps = {}
    for target, letter, out in ordered_triples:
        sources = triples[(target, letter, out)]
        target_apps.setdefault((target, letter), []).append((sources, out))
    ordered_targets = sorted(target_apps, key=lambda k: (indices[k[0]], k[1]))
    require(all(len(v) == len(set(v)) for v in target_apps.values()),
            "Duplicate routed source-set/output application")
    long_targets = sorted({(out, slot) for _, _, out, slot in long})
    source_singletons = sum(len(sources) == 1 for sources in source_sets)
    group_links = sum(len(sources) for sources in source_sets if len(sources) != 1)
    route_singletons = sum(len(v) == 1 for v in target_apps.values())
    route_links = sum(len(v) for v in target_apps.values() if len(v) != 1)
    require((len(rows), len(triples), len(source_sets), len(applications),
             len(target_apps), source_singletons, group_links, route_singletons,
             route_links, len(short), len(long), len(long_targets)) ==
            (872, 314, 38, 248, 62, 26, 25, 4, 310, 46, 205, 19),
            "Exact native source-set factoring changed")
    before = learner.ids.top
    var = lambda *key: learner.ids.id(key)
    rc = lambda a, b, i: var("Rc", a, b, states[REPRESENTATIVES[i]])
    d = lambda a, letter, p: var("d", a, letter, p)
    def union(sources, a, b):
        return rc(a, b, sources[0]) if len(sources) == 1 else var("SuGroup", a, b, sources)
    zed = lambda sources, out, a, p2: var("SuZ", a, p2, sources, out)
    last = lambda b, out, slot: var("FcFinal", b, out, slot)
    counts = {"initial": 0, "collect_sources": 0, "output": 0, "route": 0,
              "input": 0, "short": 0, "long": 0, "last_output": 0}
    def emit(family, clause):
        learner.clause(clause)
        counts[family] += 1
    emit("initial", [rc(0, 0, 0)])
    for sources in source_sets:
        if len(sources) == 1:
            continue
        for a in range(n):
            for b in range(n):
                for i in sources:
                    emit("collect_sources", [-rc(a, b, i), union(sources, a, b)])
    for sources, out in applications:
        for a in range(n):
            for b in range(n):
                for p2 in range(n):
                    emit("output", [-union(sources, a, b), -d(b, out, p2),
                                    zed(sources, out, a, p2)])
    for target, letter in ordered_targets:
        incoming = target_apps[(target, letter)]
        for a in range(n):
            for p2 in range(n):
                if len(incoming) == 1:
                    sources, out = incoming[0]
                    routed = zed(sources, out, a, p2)
                else:
                    routed = var("SuY", a, p2, target, letter)
                    for sources, out in incoming:
                        emit("route", [-zed(sources, out, a, p2), routed])
                for p in range(n):
                    emit("input", [-routed, -d(a, letter, p), rc(p, p2, indices[target])])

    for state, slot, slot2 in short:
        for a in range(n):
            for b in range(n):
                emit("short", [-rc(a, b, indices[state]), -learner.e(a, slot), learner.e(b, slot2)])
    for state, slot, out, slot2 in long:
        for a in range(n):
            for b in range(n):
                emit("long", [-rc(a, b, indices[state]), -learner.e(a, slot), last(b, out, slot2)])
    for out, slot in long_targets:
        for b in range(n):
            for p2 in range(n):
                emit("last_output", [-last(b, out, slot), -d(b, out, p2), learner.e(p2, slot)])
    expected = {"initial": 1, "collect_sources": 25*n*n, "output": 248*n**3,
                "route": 310*n*n, "input": 62*n**3, "short": 46*n*n,
                "long": 205*n*n, "last_output": 19*n*n}
    require(counts == expected, "Source-set closure clause accounting changed")
    require(sum(counts.values()) == 1 + 310*n**3 + 605*n*n,
            "Source-set closure total changed")
    learner._direct_closure_applied = True
    return {
        "states": n, "closure_clauses": sum(counts.values()), "clause_families": counts,
        "new_variables": learner.ids.top - before, "original_closure_predicate_preserved": True,
        "representation": "shared-native-incoming-profile-source-sets-before-output",
        "transducer_sha256": FOLDED_SHA, "canonical_rows_sha256": ROW_TABLE_SHA,
        "native_states": 45, "native_profile_states": 27, "transducer_arcs": 872,
        "quotient_arcs": 503, "native_transition_triples": 314,
        "canonical_quotient_rows_sha256": QUOTIENT_ROWS_SHA,
        "source_groups": 38, "source_singleton_aliases": 26, "source_collect_links": 25,
        "source_set_output_applications": 248, "target_input_pairs": 62,
        "route_singleton_aliases": 4, "route_collect_links": 310,
        "long_finish_targets": 19, "partial": False, "bfs_symmetry": False,
        "existing_transition_clauses_skipped": 0, "transition_clauses_emitted": 0,
        "safety_clauses_emitted": 0, "solver_calls": 0,
        "independent_candidate_checks_required": True,
        "lean_equivalence_required_before_dispatch": True,
        "lean_theorem_asserted_by_this_program": False,
    }
