"""Compare emitted clauses with the original native closure predicate.

This bounded semantic audit imports no solver, runs no satisfiability query,
and performs no arithmetic trajectory probe.
"""
import argparse
import base64
from collections import deque
from functools import lru_cache
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

ENCODER_SHA = "6ef2e1453d4e4bbc6eb651d506782861c9e46bbe0017608ec832cc17f47b8ea9"
FOLDED_SHA = "5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a"
ROWS_SHA = "f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

class Symbols:
    def __init__(self):
        self.top = 0
        self.forward = {}
        self.backward = {}
    def id(self, key):
        if key not in self.forward:
            self.top += 1
            self.forward[key] = self.top
            self.backward[self.top] = key
        return self.forward[key]

class Recorder:
    def __init__(self):
        self.k = 2
        self.ids = Symbols()
        self.clauses = []
    def e(self, state, slot):
        return self.ids.id(("audit_final", state, slot))
    def clause(self, values):
        need(all(type(v) is int and v != 0 for v in values), "Invalid literal")
        self.clauses.append(tuple(values))

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repository = Path.cwd()
    package = repository / "reproduction/native_closure_factoring_41ada"
    payload = repository / "reproduction/actual196_ice21_continuation_41ada/payload/0014.b64"
    need(not args.output.exists(), "Fresh audit output directory required")
    args.output.mkdir(parents=True)
    vendor = args.output / "vendor"
    vendor.mkdir()
    encoded = payload.read_bytes()
    need(len(encoded) == 2558 and sha(encoded) ==
         "14a50f60feaf62a2945f5a5c1ffb684a768972367d1cf5065d6cade539c0facd",
         "Original native transducer payload differs")
    raw = gzip.decompress(base64.b64decode(encoded))
    need(len(raw) == 4800 and sha(raw) == FOLDED_SHA, "Native transducer bytes differ")
    (vendor / "folded.py").write_bytes(raw)
    folded = load_module("folded", vendor / "folded.py")
    encoder_path = package / "source_union_adapter.py"
    need(sha(encoder_path.read_bytes()) == ENCODER_SHA, "Encoder bytes differ")
    encoder = load_module("source_union_encoder", encoder_path)
    evidence = json.loads((repository / "reports/research/NativeClosureFactoring/source_union_structure.json").read_text())
    routes = evidence["routes"]
    all_rows = [{"input": r["input"], "output": r["output"], "source": i, "target": r["target"]}
                for r in routes for i in r["sources"]]
    all_rows.sort(key=lambda r: (r["source"], r["input"], r["target"], r["output"]))
    need(len(all_rows) == 872 and sha(json.dumps(all_rows, sort_keys=True, separators=(",", ":")).encode()) == ROWS_SHA,
         "Independent finite row certificate differs")
    recorder = Recorder()
    result = encoder.add_source_union_closure(recorder, vendor)
    need(len(recorder.clauses) == 6413, "Two-state symbolic clause count differs")
    states = [s for s in folded.states(10) if s != folded.INVALID]
    indices = {s: i for i, s in enumerate(states)}
    ends = folded.end_letters(10)
    arcs, finishes = {}, {}
    for i, state in enumerate(states):
        arcs[i] = [(letter, indices[target], out) for letter in range(19)
                   for target, out, _ in folded.step(state, letter, 10) if target != folded.INVALID]
        finishes[i] = [(slot, tuple(tail)) for slot, end in enumerate(ends)
                       for tail, _ in folded.finish(state, end, 10) if tail is not None]
    target_apps = {}
    for row in routes:
        target_apps.setdefault((row["target"], row["input"]), []).append((tuple(row["sources"]), row["output"]))
    results = []

    def check_case(label, transition, relation, final):
        def original():
            if (0, 0, 0) not in relation:
                return False
            for i, a, b in relation:
                for letter, target, out in arcs[i]:
                    if (target, transition(a, letter), transition(b, out)) not in relation:
                        return False
                for slot, tail in finishes[i]:
                    if (a, slot) in final:
                        after = b if len(tail) == 1 else transition(b, tail[0])
                        if (after, ends.index(tail[-1])) not in final:
                            return False
            return True
        @lru_cache(None)
        def image(sources, out, a, target):
            return any((i, a, b) in relation and transition(b, out) == target
                       for i in sources for b in range(2))
        @lru_cache(None)
        def value(identifier):
            tag, *args = recorder.ids.backward[identifier]
            if tag == "Rc":
                a, b, state = args
                return (indices[state], a, b) in relation
            if tag == "d":
                a, letter, b = args
                return transition(a, letter) == b
            if tag == "audit_final":
                a, slot = args
                return (a, slot) in final
            if tag == "SuGroup":
                a, b, sources = args
                return any((i, a, b) in relation for i in sources)
            if tag == "SuZ":
                a, b, sources, out = args
                return image(sources, out, a, b)
            if tag == "SuY":
                a, b, target, letter = args
                return any(image(sources, out, a, b)
                           for sources, out in target_apps[(indices[target], letter)])
            if tag == "FcFinal":
                b, out, slot = args
                return (transition(b, out), slot) in final
            raise ValueError("Unexpected emitted predicate: " + tag)
        expected = original()
        actual = all(any(value(abs(lit)) == (lit > 0) for lit in clause)
                     for clause in recorder.clauses)
        need(actual == expected, "Emitted CNF differs from original closure in " + label)
        results.append({"case": label, "closure": expected})
    all_final = {(a, slot) for a in range(2) for slot in range(11)}
    all_relation = {(i, a, b) for i in range(45) for a in range(2) for b in range(2)}
    transitions = [lambda a, letter: a, lambda a, letter: 1-a,
                   lambda a, letter: letter % 2, lambda a, letter: (a+letter) % 2]
    for mode, transition in enumerate(transitions):
        reached = {(0, 0, 0)}
        queue = deque(reached)
        while queue:
            i, a, b = queue.popleft()
            for letter, target, out in arcs[i]:
                cell = (target, transition(a, letter), transition(b, out))
                if cell not in reached:
                    reached.add(cell)
                    queue.append(cell)
        check_case(str(mode)+":reachable-true", transition, reached, all_final)
        check_case(str(mode)+":reachable-empty-final", transition, reached, set())
        check_case(str(mode)+":universal", transition, all_relation, all_final)
        for cell in sorted(reached):
            check_case(str(mode)+":remove-"+repr(cell), transition, reached-{cell}, all_final)
        for entry in sorted(all_final):
            check_case(str(mode)+":one-final-"+repr(entry), transition, reached, {entry})
            check_case(str(mode)+":remove-final-"+repr(entry), transition, reached, all_final-{entry})
    before = len(recorder.clauses)
    blocked = False
    try:
        encoder.add_source_union_closure(recorder, vendor)
    except ValueError as error:
        blocked = "already emitted" in str(error)
    need(blocked and len(recorder.clauses) == before, "Completed-block guard failed")
    need(not any(name.startswith(("pysat", "pysolvers", "z3")) for name in sys.modules),
         "A solver was imported by a semantic audit")
    positives = sum(row["closure"] for row in results)
    need(positives >= 12 and len(results)-positives >= 4, "Audit missed a semantic polarity")
    receipt = {"schema": "p196-source-union-semantic-audit-v1",
               "status": "PASS_BOUNDED_SYMBOLIC_CNF_SEMANTICS_NOT_A_LEAN_PROOF",
               "encoder_sha256": ENCODER_SHA, "native_transducer_sha256": FOLDED_SHA,
               "canonical_rows_sha256": ROWS_SHA, "dfa_state_indices": 2,
               "clause_count": len(recorder.clauses), "symbol_count": recorder.ids.top,
               "comparisons": len(results), "true_cases": positives,
               "false_cases": len(results)-positives, "cases": results,
               "encoding_summary": result, "completion_guard_pass": True,
               "solver_imports": 0, "sat_calls": 0, "p196_constructor_queries": 0,
               "arithmetic_trajectory_probes": 0, "lean_invocations": 0,
               "scope": "Finite semantic regression only; universal Lean equivalence/count gate remains required."}
    (args.output / "semantic_audit.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in ("cases", "encoding_summary")}, sort_keys=True))

if __name__ == "__main__":
    main()
