#!/usr/bin/env python3
"""Continue exact minimum-length filtered saved depth-eight prefix languages.

No seed construction or inverse layer at depth <=8 is invoked. At most six
new LongCompatible preimages (9..14) are computed. Each family has the original
20,000-state/200,000-edge NFA caps, 4,096 deterministic-state cap, 30-second
layer cap and 120-second total computation cap, including length filtering.
All tables are computational evidence, not Lean-certified instances.
"""
import argparse
import gzip
import hashlib
import importlib
import json
import os
from pathlib import Path
import resource
import sys
import time

TOOL_SHA256 = "6a20229dbedc7f8d6977ada66a712dc1cea9fa68356e0e3445a4cb28df3f2986"
QUOTIENT_SHA256 = "4b046f678ea6f8ae334c6762db763a9233ca87232e1138ee56a3aa2ee3cd4e12"
A_CANONICAL = "35f5df67e95587648ab7d13d0a17b6d834b4ba841892a36f10f7ac8bf4a2b164"
B_GZIP = "72f3672401800ab0b8496cfa2492a06e8318459a8985ddeb4b3d51ea7b2f31b9"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def atomic_json(path, value):
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temp, path)


def hard_limits():
    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def load_core(directory):
    assert sha((directory / "longcompatible_nfa.py").read_bytes()) == TOOL_SHA256
    assert sha((directory / "nfa_quotient.py").read_bytes()) == QUOTIENT_SHA256
    sys.path.insert(0, str(directory.resolve()))
    core = importlib.import_module("longcompatible_nfa")
    quotient = importlib.import_module("nfa_quotient")
    assert Path(core.__file__).resolve() == (directory / "longcompatible_nfa.py").resolve()
    assert Path(quotient.__file__).resolve() == (directory / "nfa_quotient.py").resolve()
    return core, quotient


def validate_dfa(obj):
    assert obj["kind"] == "complete_dfa"
    n = len(obj["table"])
    assert n > 0 and type(obj["initial"]) is int and 0 <= obj["initial"] < n
    assert sorted(set(obj["finals"])) == obj["finals"]
    assert all(type(q) is int and 0 <= q < n for q in obj["finals"])
    assert all(len(row) == 19 and
               all(type(r) is int and 0 <= r < n for r in row)
               for row in obj["table"])


def load_saved(core, directory, family):
    raw_receipt = (directory / "INPUTS.json").read_bytes()
    receipt = json.loads(raw_receipt)
    assert receipt["status"] == "PINNED_DEPTH8_INPUTS_ONLY_NO_INVERSE_RUN"
    assert receipt["tool_sha256"] == TOOL_SHA256
    assert receipt["quotient_sha256"] == QUOTIENT_SHA256
    description = receipt["families"][family]
    assert description["inverse_depth"] == 8
    threshold, expected_states = (9, 3388) if family == "A" else (8, 3212)
    assert description["minimum_length"] == threshold
    assert description["state_count"] == expected_states
    pin = description["dfa_file"]
    packed = (directory / pin["file"]).read_bytes()
    assert len(packed) == pin["bytes"] and sha(packed) == pin["sha256"]
    obj = json.loads(gzip.decompress(packed))
    validate_dfa(obj)
    assert len(obj["table"]) == expected_states
    assert core.digest(obj) == description["canonical_dfa_sha256"]
    if family == "A":
        assert core.digest(obj) == A_CANONICAL
    else:
        assert sha(packed) == B_GZIP
    return core.DFA.from_record(obj), threshold, {
        "input_receipt_sha256": sha(raw_receipt),
        "source_description": description,
        "archive_bindings": receipt["original_archives"],
        "source_checkout": receipt.get("checkout"),
    }


def length_product(core, target, threshold, budget):
    """Reachable product with counter max(threshold-consumed,0)."""
    states = [(target.initial, threshold)]
    ids = {states[0]: 0}
    table = [[None] * core.ALPHABET]
    finals = {0} if threshold == 0 and target.initial in target.finals else set()
    cursor_state, cursor_letter = 0, 0

    def snapshot():
        return {
            "complete": False,
            "cursor": {"state": cursor_state, "letter": cursor_letter},
            "threshold": threshold, "states": states, "initial": 0,
            "finals": sorted(finals), "table": table,
            "target": target.record(),
        }

    while cursor_state < len(states):
        q, remaining = states[cursor_state]
        for cursor_letter in range(core.ALPHABET):
            now = time.monotonic()
            if (now - budget.total_start > budget.limits.total_seconds or
                    now - budget.layer_start > budget.limits.layer_seconds):
                budget.check("length filter product", snapshot())
            successor = (target.go(q, cursor_letter), max(remaining - 1, 0))
            if successor not in ids:
                if len(states) >= budget.limits.dfa_subsets:
                    raise core.LimitReached("DFA state cap", "length filter product", snapshot())
                ids[successor] = len(states)
                states.append(successor)
                table.append([None] * core.ALPHABET)
                if successor[1] == 0 and successor[0] in target.finals:
                    finals.add(ids[successor])
            table[cursor_state][cursor_letter] = ids[successor]
        cursor_state += 1
    result = core.DFA(0, finals, table)
    for i, (q, remaining) in enumerate(states):
        budget.check("length filter contract", {"cursor": i, "states": states})
        assert (i in finals) == (remaining == 0 and q in target.finals)
        for a in range(core.ALPHABET):
            assert states[table[i][a]] == (target.go(q, a), max(remaining - 1, 0))
    return result, {
        "states": states, "threshold": threshold,
        "counter_step": "max(remaining-1,0)",
        "initial_checked": states[0] == (target.initial, threshold),
        "finals_checked": True, "all_labelled_transitions_checked": True,
        "labels_outside_0_to_18": "false in both source and product relations",
    }


def verify_dfa_quotient(core, original, minimal, certificate, budget):
    mapping = certificate["original_state_to_quotient"]
    assert len(mapping) == len(original.table)
    assert mapping[original.initial] == minimal.initial
    for q, row in enumerate(original.table):
        budget.check("DFA quotient contract", {"cursor": q, "mapping": mapping})
        assert (q in original.finals) == (mapping[q] in minimal.finals)
        for a in range(core.ALPHABET):
            assert mapping[row[a]] == minimal.table[mapping[q]][a]
    return {
        "initial_checked": True, "all_finals_checked": True,
        "all_labelled_transitions_checked": True,
        "labels_outside_0_to_18": "false in both relations",
    }


def run(args):
    core, quotient_api = load_core(args.tool_dir)
    original, threshold, provenance = load_saved(core, args.inputs, args.family)
    if args.out.exists():
        raise SystemExit("Output directory already exists; saved cursors must not be overwritten")
    args.out.mkdir(parents=True)
    budget = core.Budget(core.Limits())
    receipt = {
        "status": "RUNNING_COMPUTATIONAL_ONLY",
        "family": args.family, "seed_inverse_depth": 8,
        "minimum_length": threshold, "new_layer_limit": args.layers,
        "new_depth_range": [9, 8 + args.layers],
        "limits_per_family": vars(budget.limits),
        "filter_deterministic_state_cap": budget.limits.dfa_subsets,
        "hard_limits": {"address_space_bytes": 4 * 1024**3, "cpu_seconds": 120, "cpu_affinity_count": 1},
        "budget_scope": "Length filtering and all new layers, including any quotient repair; archive download excluded.",
        "source": provenance, "checkout": os.environ.get("GITHUB_SHA"),
        "tool_sha256": TOOL_SHA256, "quotient_sha256": QUOTIENT_SHA256,
        "new_preimage_calls": 0, "earlier_inverse_layers_repeated": False,
        "artifacts": [], "layers": [],
        "lean_scope": "RegularLengthFilter supplies a generic semantic identity. Numeric product, subset and quotient tables remain computational only.",
        "ordinary_scope": "LongCompatible prefixes only; no full-word centre matching, short crossing, actual196 ancestry, or P196 conclusion.",
    }
    stage = "length_filter"

    def checkpoint():
        atomic_json(args.out / "STATUS.json", receipt)

    def saved(name, value):
        record = core.save_record(args.out, name, value)
        receipt["artifacts"].append(record)
        checkpoint()
        return record

    def partial(label, exc):
        return saved(label + "_partial_" + exc.phase.replace(" ", "_"),
                     {"reason": exc.reason, "phase": exc.phase,
                      "partial": exc.snapshot})

    def finish(status):
        receipt["status"] = status
        receipt["total_elapsed_seconds"] = time.monotonic() - budget.total_start
        checkpoint()
        print(json.dumps({
            "family": args.family, "status": status,
            "filter": receipt.get("filter_summary"),
            "completed_new_layers": receipt["layers"],
            "new_preimage_calls": receipt["new_preimage_calls"],
            "stop": receipt.get("stop"),
            "total_elapsed_seconds": receipt["total_elapsed_seconds"],
        }), flush=True)
        return receipt

    checkpoint()
    saved("saved_depth8_input", original.record())
    try:
        filtered, filter_certificate = length_product(core, original, threshold, budget)
        saved("length_filter_product", filtered.record())
        saved("length_filter_contract", filter_certificate)
        current, minimization = core.minimize(filtered, budget)
        saved("length_filter_minimization", minimization)
        saved("length_filter_dfa", current.record())
        saved("length_filter_quotient_check",
              verify_dfa_quotient(core, filtered, current, minimization, budget))
        witness = core.shortest(current, budget)
        assert witness is None or len(witness) >= threshold
        key = core.digest(current.record())
        receipt["filter_summary"] = {
            "input_states": len(original.table), "product_states": len(filtered.table),
            "minimal_dfa_states": len(current.table),
            "canonical_dfa_sha256": key, "shortest_word": witness,
            "elapsed_seconds": time.monotonic() - budget.layer_start,
        }
        checkpoint()
        if witness is None:
            receipt["empty_at_inverse_depth"] = 8
            return finish("EMPTY_FILTERED_DEPTH8_LANGUAGE_COMPUTED")
        seen = {key: (8, current.record())}
        for number in range(1, args.layers + 1):
            budget.begin_layer()
            depth = 8 + number
            assert 9 <= depth <= 14
            stage = "depth_" + str(depth)
            receipt["active_layer"] = depth
            receipt["new_preimage_calls"] += 1
            checkpoint()
            raw, counts = core.preimage_nfa(current, budget)
            saved(stage + "_product", {"complete": True, "counts": counts,
                                      "automaton": raw.record()})
            trimmed, raw_indices = core.trim_nfa(raw, budget)
            saved(stage + "_trimmed", {"raw_state_indices": raw_indices,
                                      "automaton": trimmed.record()})
            repaired = False
            used = trimmed
            try:
                deterministic, subsets = core.determinize(trimmed, budget)
            except core.LimitReached as first_cap:
                if first_cap.reason != "DFA subset cap":
                    raise
                partial(stage + "_original", first_cap)
                reduced, quotient = quotient_api.bisimulation_quotient(trimmed, budget)
                saved(stage + "_nfa_quotient_certificate", quotient)
                saved(stage + "_nfa_quotient", reduced.record())
                if len(reduced.states) >= len(trimmed.states):
                    raise core.LimitReached(
                        "DFA subset cap; exact quotient gives no state reduction",
                        "subset construction",
                        {"original_partial": first_cap.snapshot,
                         "quotient_certificate": quotient})
                used = reduced
                repaired = True
                deterministic, subsets = core.determinize(reduced, budget)
            saved(stage + "_subsets", subsets)
            minimal, minimization = core.minimize(deterministic, budget)
            saved(stage + "_minimization", minimization)
            saved(stage + "_dfa", minimal.record())
            saved(stage + "_quotient_check",
                  verify_dfa_quotient(core, deterministic, minimal, minimization, budget))
            witness = core.shortest(minimal, budget)
            assert witness is None or len(witness) >= threshold
            key = core.digest(minimal.record())
            summary = {
                "inverse_depth": depth, **counts,
                "trimmed_nfa_states": len(trimmed.states),
                "exact_nfa_quotient_repair_used": repaired,
                "determinization_input_states": len(used.states),
                "determinized_states": len(deterministic.table),
                "minimal_dfa_states": len(minimal.table),
                "canonical_dfa_sha256": key, "shortest_word": witness,
                "elapsed_seconds": time.monotonic() - budget.layer_start,
            }
            receipt["layers"].append(summary)
            print(json.dumps({"family": args.family, **summary}), flush=True)
            checkpoint()
            if witness is None:
                receipt["empty_at_inverse_depth"] = depth
                return finish("EMPTY_LANGUAGE_COMPUTED")
            if key in seen:
                old_depth, old_record = seen[key]
                assert old_record == minimal.record()
                receipt["repeat"] = {
                    "earlier_depth": old_depth, "later_depth": depth,
                    "full_canonical_tables_equal": True,
                }
                return finish("EXACT_DFA_REPETITION_COMPUTED")
            seen[key] = (depth, minimal.record())
            current = minimal
            checkpoint()
        return finish("BOUNDED_NONEMPTY_LAYERS_ONLY")
    except core.LimitReached as exc:
        partial(stage, exc)
        receipt["stop"] = {
            "phase": exc.phase, "reason": exc.reason, "stage": stage,
            "partial_preserved": True,
        }
        return finish("UNKNOWN_RESOURCE_CAP")
    except Exception as exc:
        receipt["stop"] = {
            "stage": stage, "exception_type": type(exc).__name__,
            "message": str(exc), "last_completed_artifacts_preserved": True,
        }
        finish("FAILED_UNACCEPTED_COMPUTATION")
        raise


def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--family", required=True, choices=("A", "B"))
    p.add_argument("--inputs", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--tool-dir", type=Path, default=here)
    p.add_argument("--layers", type=int, default=6, choices=range(0, 7))
    args = p.parse_args()
    hard_limits()
    run(args)


if __name__ == "__main__":
    main()
