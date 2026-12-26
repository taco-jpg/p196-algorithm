#!/usr/bin/env python3
"""Run one original684 RIGHT24 query after the Lean interface gate."""
import gzip, hashlib, importlib.metadata, json, os, pathlib, random, resource
import shutil, subprocess, sys, time, traceback

ROOT = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(sys.argv[1]).resolve()
assert os.environ.get("GITHUB_ACTIONS") == "true", "Hosted run required; no local restart."
assert shutil.disk_usage(pathlib.Path.cwd()).free >= 64 * 1024 * 1024
OUT.mkdir(parents=True, exist_ok=False)
MANIFEST = json.loads((ROOT / "query.json").read_bytes())
assert MANIFEST["period"] == 684 and MANIFEST["width"] == 24 and MANIFEST["cut"] == 2
assert MANIFEST["complete_solver_checks"] == 1 and not MANIFEST["extra_filters"]
assert MANIFEST["native_unsat_is_Lean_exclusion"] is False

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def save(name, obj):
    p = OUT / name
    assert not p.exists(), name
    p.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
    return {"file": name, "bytes": p.stat().st_size, "sha256": digest(p.read_bytes())}

def pin_sources():
    checked = []
    for name, expected in MANIFEST["source_pins"].items():
        p = ROOT / name
        if name.startswith("lean/"):
            p = pathlib.Path.cwd() / name
        raw = p.read_bytes()
        assert digest(raw) == expected["sha256"] and len(raw) == expected["bytes"], name
        checked.append({"path": name, **expected})
    return checked

source_receipt = pin_sources()
publication = json.loads((OUT.parent / "publication_receipt.json").read_bytes())
assert publication["status"] == "PUSH_SUCCEEDED_READBACK_MATCH"
assert publication["force"] is False and publication["readback"] == publication["commit"]
reports = [p for p in OUT.parent.glob("round_*/verification.json")
    if digest(p.read_bytes()) == publication["report_sha256"]]
assert len(reports) == 1
gate = json.loads(reports[0].read_bytes())
assert gate["status"] == "passed" and gate["errors"] == []
assert gate["source_commit"] == publication["commit"]
assert all(gate["phases"][p]["status"] == "passed"
    for p in ("rules", "build", "kernel_replay", "axioms"))
assert gate["phases"]["kernel_replay"]["incomplete_count"] == 0
assert gate["source_modules_sha256"][MANIFEST["lean_query_module"]] == MANIFEST["lean_query_source_sha256"]
audit = gate["endpoint_audits"][MANIFEST["lean_registry_project"]]
assert set(audit["requested"]) == set(MANIFEST["lean_endpoints"])
assert set(audit["observed_axioms"]) == set(MANIFEST["lean_endpoints"])
assert all(set(a).issubset({"propext", "Quot.sound", "Classical.choice"})
    for a in audit["observed_axioms"].values())
save("canonical_gate_binding.json", {"status": "PASS",
    "publication": publication, "report_member": str(reports[0].relative_to(OUT.parent)),
    "report_sha256": digest(reports[0].read_bytes()), "source_sha256": MANIFEST["lean_query_source_sha256"],
    "endpoint_audits": audit, "query_started": False})
resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
resource.setrlimit(resource.RLIMIT_CPU, (600, 620))
if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
assert importlib.metadata.version("z3-solver") == "4.13.0.0"
from z3 import And, BitVec, Bool, BoolVal, SolverFor, get_version_string, is_true, sat, simplify
from encoding import bv, word, right_frame, row_constraints
assert get_version_string() == "4.13.0"
FRAMES = json.loads((ROOT / "frames.json").read_bytes())
WORDS = json.loads((ROOT / "phase_words.json").read_bytes())
assert len(FRAMES) == 76 and len(WORDS) == 114

def norm(q, c):
    ds, carries = [], [c]
    for x in q:
        ds.append((x + c) % 10)
        c = (x + c) // 10
        carries.append(c)
    return ds, carries

def candidate_and_carries(cap, t):
    f = right_frame(FRAMES, WORDS, t, 2)
    source = word(WORDS, t, 2) + cap
    lo, low = norm(source, f["lowIn"])
    hrev, hscan = norm(list(reversed(source)), f["highIn"])
    high = list(reversed(hscan))
    a = lo + f["lowHead" + str(low[-1])]
    b = f["highLeft" + str(high[0])] + list(reversed(hrev)) + f["highRight" + str(low[-1])]
    assert len(a) == len(b) == len(source) + 1
    output = [x + y for x, y in zip(a, b)]
    left, right = len(f["targetLeft"]), len(f["targetRight"])
    middle = output[left:len(output) - right if right else len(output)]
    cap_next = middle[3:]
    assert len(cap_next) == 24 and all(0 <= x <= 18 for x in cap_next)
    return cap_next, low, high

def physical_reference(cases, name):
    inp, out = OUT / (name + "_input.json"), OUT / (name + "_output.json")
    assert not inp.exists() and not out.exists()
    inp.write_text(json.dumps({"mode": "checks", "cases": cases}) + "\n")
    command = ["node", str(ROOT / "reference24.mjs"), str(ROOT / "frames.json"),
               str(ROOT / "phase_words.json"), str(inp), str(out)]
    started = time.monotonic()
    result = subprocess.run(command, capture_output=True, text=True, timeout=90)
    (OUT / (name + ".log")).write_text(result.stdout + result.stderr)
    assert result.returncode == 0, result.stderr
    values = json.loads(out.read_bytes())
    assert len(values) == len(cases)
    save(name + "_receipt.json", {"command": command, "exit_code": result.returncode,
        "elapsed_seconds": time.monotonic() - started,
        "input_sha256": digest(inp.read_bytes()), "output_sha256": digest(out.read_bytes()),
        "cases": len(cases), "complete_cap_solver_calls": 0})
    return values

started = time.monotonic()
checks_called = 0
try:
    rng = random.Random(19668424)
    controls = []
    for t in range(684):
        w = word(WORDS, t, 2)
        controls += [
            {"phase": t, "cut": 2, "root": (w * 8)[:-3] + [1, 1, 4]},
            {"phase": t, "cut": 2, "root": [rng.randrange(19) for _ in range(21)] + [1, 10, 4]},
        ]
    reference = physical_reference(controls, "local_controls")
    positive = negative = mutated = 0
    records = []
    for case, expected in zip(controls, reference):
        cap, t = case["root"], case["phase"]
        candidate, low, high = candidate_and_carries(cap, t)
        source = [bv(x) for x in word(WORDS, t, 2) + cap]
        target = [bv(x) for x in word(WORDS, t + 1, 2) + candidate]
        f = right_frame(FRAMES, WORDS, t, 2)
        constraints = row_constraints(f, source, target,
            [BoolVal(bool(x)) for x in low], [BoolVal(bool(x)) for x in high])
        actual = is_true(simplify(And(*constraints)))
        assert actual == (expected is not None)
        if actual:
            assert candidate == expected
            positive += 1
            wrong = candidate.copy()
            wrong[0] = (wrong[0] + 1) % 19
            rejected = row_constraints(f, source, [bv(x) for x in word(WORDS, t + 1, 2) + wrong],
                [BoolVal(bool(x)) for x in low], [BoolVal(bool(x)) for x in high])
            assert not is_true(simplify(And(*rejected)))
            mutated += 1
        else:
            negative += 1
        records.append({"phase": t, "accepted": actual,
            "source": cap, "candidate": candidate, "low": low, "high": high})
    assert positive > 0 and negative > 0 and positive == mutated
    save("encoding_controls.json", {"status": "PASS", "positive": positive,
        "negative": negative, "mutated_targets_rejected": mutated,
        "closed_solver_queries": 0, "cases": records})
    print(json.dumps({"stage": "controls_passed", "positive": positive, "negative": negative}), flush=True)

    period, width = 684, 24
    rows = [[BitVec("r_%d_%d" % (t, j), 5) for j in range(width)] for t in range(period)]
    solver = SolverFor("QF_BV")
    solver.set(timeout=300000, random_seed=196)
    counts = []
    for t in range(period):
        source = [bv(x) for x in word(WORDS, t, 2)] + rows[t]
        target = [bv(x) for x in word(WORDS, t + 1, 2)] + rows[(t + 1) % period]
        low = [Bool("low_%d_%d" % (t, i)) for i in range(width + 4)]
        high = [Bool("high_%d_%d" % (t, i)) for i in range(width + 4)]
        constraints = row_constraints(right_frame(FRAMES, WORDS, t, 2), source, target, low, high)
        solver.add(*constraints)
        counts.append(len(constraints))
    query_bytes = solver.to_smt2().encode()
    with (OUT / "query.smt2.gz").open("xb") as out:
        with gzip.GzipFile(fileobj=out, mode="wb", mtime=0) as compressed:
            compressed.write(query_bytes)
    frozen = save("query_frozen.json", {"status": "FROZEN_BEFORE_FIRST_CHECK",
        "query_sha256": digest(query_bytes), "query_bytes": len(query_bytes),
        "compressed_sha256": digest((OUT / "query.smt2.gz").read_bytes()),
        "query_manifest_sha256": digest((ROOT / "query.json").read_bytes()),
        "coefficient_variables": period * width, "carry_variables": period * 2 * (width + 4),
        "row_constraint_counts": counts, "assertions": len(solver.assertions()),
        "period": period, "cut": 2, "free_width": width, "closure": [683, 0],
        "extra_filters": [], "z3_version": get_version_string(), "timeout_ms": 300000,
        "random_seed": 196, "checks_called": 0, "source_pins": source_receipt,
        "affinity": sorted(os.sched_getaffinity(0)), "memory_limit_bytes": 8 * 1024**3,
        "CPU_soft_limit_seconds": 600, "CPU_hard_limit_seconds": 620})
    print(json.dumps({"stage": "query_frozen", **frozen}), flush=True)
    begin_check = time.monotonic()
    save("solver_call_intent.json", {"status": "ABOUT_TO_CALL_CHECK_ONCE",
        "intended_call_number": 1, "observed_completed_calls": 0,
        "query_sha256": digest(query_bytes), "automatic_restart_authorized": False})
    checks_called += 1
    assert checks_called == 1
    answer = solver.check()
    save("solver_returned.json", {"status": "OBSERVED_UNVALIDATED_SOLVER_RETURN",
        "answer": str(answer), "checks_called": checks_called,
        "solver_seconds": time.monotonic() - begin_check,
        "query_sha256": digest(query_bytes), "Lean_exclusion": False,
        "cap_witness_accepted": False, "P196_resolved": False})
    native = {"status": str(answer), "checks_called": checks_called,
        "solver_seconds": time.monotonic() - begin_check,
        "total_seconds": time.monotonic() - started,
        "statistics": str(solver.statistics()), "query_sha256": digest(query_bytes),
        "scope": "one complete original684 cut2 RIGHT free-width24 instance",
        "Lean_exclusion": False, "P196_resolved": False}
    if str(answer) == "unknown":
        native["reason_unknown"] = solver.reason_unknown()
        native["instance_continuation_available"] = False
        native["automatic_restart_authorized"] = False
    if answer == sat:
        model = solver.model()
        model_bytes = model.sexpr().encode()
        with (OUT / "raw_model_unverified.sexpr").open("xb") as raw_model:
            raw_model.write(model_bytes)
        save("raw_model_unverified_receipt.json", {"status": "UNVERIFIED_MODEL_CAPTURED",
            "sha256": digest(model_bytes), "bytes": len(model_bytes),
            "query_sha256": digest(query_bytes), "cap_witness_accepted": False})
        values = [[model.eval(x, model_completion=False).as_long() for x in row] for row in rows]
        save("candidate_rows_unverified.json", values)
        assert len(values) == 684 and all(len(row) == 24 and all(0 <= x <= 18 for x in row) for row in values)
        checks = [{"phase": t, "cut": 2, "root": values[t]} for t in range(684)]
        actual = physical_reference(checks, "candidate_all684")
        assert all(actual[t] == values[(t + 1) % 684] for t in range(684))
        save("candidate_rows.json", values)
        module = MANIFEST["lean_query_module"]
        check_name = MANIFEST["lean_checker_name"]
        import re
        assert re.fullmatch(r"[A-Za-z0-9_.]+", module) and re.fullmatch(r"[A-Za-z0-9_.]+", check_name)
        lean = "import " + module + "\n\nnamespace PeriodicCapReturn.Right24Candidate\n"
        lean += "set_option Elab.async false\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 100000\n"
        lean += "def rows : List (List Nat) := " + json.dumps(values, separators=(",", ":")) + "\n"
        lean += "theorem checked : " + check_name + " rows = true := by decide +kernel\n"
        lean += "#print axioms checked\nend PeriodicCapReturn.Right24Candidate\n"
        (OUT / "Candidate.lean.txt").write_text(lean)
        native["independent_original_edges_verified"] = 684
        native["original_closing_edge_verified"] = True
        native["Lean_candidate_status"] = "SOURCE_GENERATED_UNCOMPILED_REQUIRES_CANONICAL_GATE"
    save("native_result.json", native)
    print(json.dumps(native), flush=True)
except BaseException as error:
    save("actual_failure.json", {"status": "ACTUAL_EXCEPTION", "type": type(error).__name__,
        "message": str(error), "traceback": traceback.format_exc(),
        "checks_called": checks_called, "elapsed_seconds": time.monotonic() - started,
        "P196_resolved": False, "Lean_exclusion": False})
    raise
