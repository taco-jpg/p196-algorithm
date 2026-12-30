#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on the unchanged even16 instance.
Preparation never runs this file. There is no encoder, solver retry, installer,
provider build or Lean invocation. A validated SAT result is only a candidate.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback

FIXED = json.loads(r'''{"attempt_id":"even-n16-u0-three-lap-cadical-original01","n":16,"u":0,"laps":3,"variables":95582,"clauses":331876,"literals":884619,"input_pins":{"cnf":{"git_blob":"8db06b3fae979410495051a19cfff203098ef1e4","bytes":6338682,"sha256":"cf18b1d746e56b26480376822c2350276de1fd455aef1b389433cc9e524f7128"},"preparation":{"git_blob":"79afc6dfabb03e8b1d52993aa8273b68783eccaf","bytes":55538,"sha256":"ac67574dc3ee4975cb3ed3626c9bc45a7cec7eb01ae8b6c40fcdefd1b78b82dd"},"encoder":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder.js","original_map":"original_compact_map.js"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41]],"lapHalves":[[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41]],[[31308,31311,31316,31321,-31324],[31325,31328,31333,31338,-31341],[31342,31345,31350,31355,-31358],[31359,31362,31367,31372,-31375],[31376,31379,31384,31389,-31392],[31393,31396,31401,31406,-31409],[31410,31413,31418,31423,-31426],[31427,31430,31435,31440,-31443]],[[62710,62713,62718,62723,-62726],[62727,62730,62735,62740,-62743],[62744,62747,62752,62757,-62760],[62761,62764,62769,62774,-62777],[62778,62781,62786,62791,-62794],[62795,62798,62803,62808,-62811],[62812,62815,62820,62825,-62828],[62829,62832,62837,62842,-62845]],[[94112,94115,94120,94125,-94128],[94129,94132,94137,94142,-94145],[94146,94149,94154,94159,-94162],[94163,94166,94171,94176,-94179],[94180,94183,94188,94193,-94196],[94197,94200,94205,94210,-94213],[94214,94217,94222,94227,-94230],[94231,94234,94239,94244,-94247]]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"mass_cycles":[[0,6,3,0],[2,5,8,2]],"clause_length_histogram":{"1":481,"2":110191,"3":221180,"9":24},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":900,"wall_seconds":960},"lean_consumer":{"git_blob":"df47faf337fea028afe77518b01d27af507e6cca","bytes":2530,"sha256":"d4c47046e6d5272f8e1c8145f6fa3dcc15a2492eeba90bb7beeae04f2e87b49f"}}''')
ATTEMPT = FIXED["attempt_id"]

class InvalidEvidence(Exception):
    pass

def require(condition, message):
    if not condition:
        raise InvalidEvidence(message)

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def pin_bytes(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def pin_file(path):
    path = Path(path)
    before = path.stat()
    h1 = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    h256 = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            count += len(block)
            h1.update(block)
            h256.update(block)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "file changed while hashing: " + str(path))
    require(count == before.st_size, "short file read")
    return {"git_blob": h1.hexdigest(), "bytes": count, "sha256": h256.hexdigest()}

def exact_pin(actual, expected):
    return all(actual.get(key) == value for key, value in expected.items()
               if key in ("git_blob", "bytes", "sha256") and value is not None)

def save_json(path, value, exclusive=False):
    path = Path(path)
    raw = json_bytes(value)
    if exclusive:
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    else:
        temp = path.with_name(path.name + ".tmp")
        with temp.open("wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp, path)
    return pin_bytes(raw)

def load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))

def stage_exact(source, target, expected):
    raw = Path(source).read_bytes()
    require(exact_pin(pin_bytes(raw), expected), "input identity mismatch: " + str(source))
    with Path(target).open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    Path(target).chmod(0o444)
    require(exact_pin(pin_file(target), expected), "staged identity mismatch")
    return pin_file(target)

def dimacs_summary(path, model=None):
    header = None
    clauses = literals = max_variable = empty_clauses = unsatisfied = 0
    histogram = {}
    current = []
    first_bad = []
    with Path(path).open("r", encoding="ascii", newline=None) as stream:
        for line_number, line in enumerate(stream, 1):
            parts = line.split()
            if not parts or parts[0] == "c":
                continue
            if parts[0] == "p":
                require(header is None and clauses == 0 and not current,
                        "duplicate or misplaced DIMACS header")
                require(len(parts) == 4 and parts[:2] == ["p", "cnf"],
                        "invalid DIMACS header")
                header = [int(parts[2]), int(parts[3])]
                require(header == [FIXED["variables"], FIXED["clauses"]],
                        "wrong DIMACS dimensions")
                continue
            require(header is not None, "clause before DIMACS header")
            for token in parts:
                require(re.fullmatch(r"-?\d+", token) is not None,
                        "noninteger DIMACS token")
                lit = int(token)
                if lit != 0:
                    require(1 <= abs(lit) <= header[0], "DIMACS literal out of range")
                    current.append(lit)
                    literals += 1
                    max_variable = max(max_variable, abs(lit))
                    continue
                clauses += 1
                histogram[len(current)] = histogram.get(len(current), 0) + 1
                empty_clauses += int(not current)
                if model is not None:
                    satisfied = any((model[abs(x)] == 1) == (x > 0) for x in current)
                    if not satisfied:
                        unsatisfied += 1
                        if len(first_bad) < 32:
                            first_bad.append({"clause": clauses, "literals": list(current)})
                current.clear()
    require(header is not None and not current, "missing header or unterminated final clause")
    require(clauses == FIXED["clauses"] and literals == FIXED["literals"],
            "DIMACS clause/literal count mismatch")
    require(max_variable == FIXED["variables"] and empty_clauses == 0,
            "DIMACS variable/empty-clause mismatch")
    expected_histogram = {int(k): v for k, v in FIXED["clause_length_histogram"].items()}
    require(histogram == expected_histogram, "DIMACS clause histogram mismatch")
    return {"variables": header[0], "clauses": clauses, "literals": literals,
            "max_variable": max_variable, "empty_clauses": empty_clauses,
            "clause_length_histogram": histogram,
            "all_clauses_evaluated": model is not None,
            "unsatisfied_clauses": unsatisfied if model is not None else None,
            "first_unsatisfied_clauses": first_bad}

def parse_native_output(path, exit_code):
    statuses = []
    model = bytearray(FIXED["variables"] + 1)
    model_lines = assigned = repeated_same = 0
    ended = False
    with Path(path).open("r", encoding="utf-8", errors="strict") as stream:
        for line in stream:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "s":
                statuses.append(" ".join(parts[1:]))
            elif parts[0] == "v":
                model_lines += 1
                for token in parts[1:]:
                    require(re.fullmatch(r"-?\d+", token) is not None, "invalid model token")
                    lit = int(token)
                    if lit == 0:
                        ended = True
                        continue
                    require(not ended, "model literals after terminal zero")
                    var = abs(lit)
                    require(1 <= var <= FIXED["variables"], "model variable out of range")
                    val = 1 if lit > 0 else 2
                    if model[var] != 0:
                        require(model[var] == val, "contradictory model assignment")
                        repeated_same += 1
                    else:
                        model[var] = val
                        assigned += 1
    if exit_code == 20:
        require(statuses == ["UNSATISFIABLE"] and model_lines == 0,
                "exit20 without one unambiguous UNSAT status")
        return {"kind": "UNSAT", "statuses": statuses, "model": None}
    require(exit_code == 10 and statuses == ["SATISFIABLE"],
            "nonterminal/malformed solver result")
    require(model_lines > 0 and ended, "missing or unterminated SAT model")
    require(assigned == FIXED["variables"] and all(model[1:]),
            "incomplete SAT model; no implicit completion is permitted")
    return {"kind": "SAT", "statuses": statuses, "model": model,
            "assigned_variables": assigned, "same_assignment_repetitions": repeated_same}

def decode_half(bit_rows, model):
    require(len(bit_rows) == 8 and all(len(row) == 5 for row in bit_rows),
            "wrong encoded half shape")
    half = []
    for bits in bit_rows:
        value = 0
        for bit, lit in enumerate(bits):
            require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
                    "invalid checkpoint bit literal")
            truth = (model[abs(lit)] == 1) if lit > 0 else (model[abs(lit)] == 2)
            value += int(truth) << bit
        require(0 <= value <= 18, "decoded coefficient outside0..18")
        half.append(value)
    return half

def compact_map_original_semantics(initial, ports, lap_number):
    """Direct integer transcription of compactMap in pinned3ee40d62.
    Only this scalar validation is performed, after SAT and complete CNF validation.
    The fixedPointBatch search function from that source is never called.
    """
    core = list(initial)
    carry_failures = delay_failures = 0
    first_failure = 80
    trace = []
    for t in range(80):
        lo, hi, delay = ports[t]
        before = list(core)
        require(core and all(type(x) is int and 0 <= x <= 18 for x in core),
                "invalid actual compact input")
        digits = []
        carry = lo
        for coefficient in core:
            value = coefficient + carry
            digits.append(value % 10)
            carry = value // 10
        normalized = list(digits)
        carry_ok = carry == hi
        delay_ok = t % 4 != 0 or digits[0] == delay
        if not carry_ok:
            carry_failures += 1
        if not delay_ok:
            delay_failures += 1
        if (not carry_ok or not delay_ok) and first_failure == 80:
            first_failure = t
        if t % 4 == 0:
            digits = digits[1:]
        elif t % 2 == 0:
            digits.append(delay)
        core = [digits[i] + digits[len(digits) - 1 - i] for i in range(len(digits))]
        require(len(core) == [15, 15, 16, 16][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def validate_original_candidate(preparation, model):
    halves = [decode_half(bits, model) for bits in preparation["generated_instance"]["lapHalves"]]
    boundaries = [h + list(reversed(h)) for h in halves]
    require(len(boundaries) == 4 and all(len(c) == 16 for c in boundaries),
            "wrong checkpoint widths")
    ports = preparation["original_donor_binding"]["selected_ports"]
    current = boundaries[0]
    laps = []
    for lap in range(3):
        result = compact_map_original_semantics(current, ports, lap)
        require(result["ok"], "original compatibility failed at lap " + str(lap))
        require(result["C"] == boundaries[lap + 1],
                "model/original-map checkpoint mismatch at lap " + str(lap + 1))
        laps.append(result)
        current = result["C"]
    require(current == boundaries[0], "original240-step closure failed")
    residues = [sum(h) % 9 for h in halves]
    require(residues in FIXED["mass_cycles"], "selected half-mass cycle mismatch")
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 16, "halves": halves, "rows": boundaries,
            "half_mass_mod9": residues, "laps": laps,
            "all_three_flags": [r["ok"] for r in laps],
            "exact_final_closure": True, "Lean_status": "NOT_EXECUTED",
            "literal196_entry_claim": False}

def lean_candidate(candidate):
    rows = candidate["rows"]
    def literal(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"
    return (
        "import CompactThreeCheck\n\n"
        "/- Computational candidate only. This file has not been compiled.\n"
        "   The pending compatibility/three-lap dependency closure is required.\n"
        "   No assertion about literal196 is made. -/\n"
        "namespace Rec0Rotation.Even16CadicalCandidate\n"
        "set_option autoImplicit false\n"
        "set_option Elab.async false\n"
        "set_option maxRecDepth 10000\n"
        "set_option maxHeartbeats 1000000\n\n"
        "def candidateCore : List Nat := " + literal(rows[0]) + "\n"
        "def afterOne : List Nat := " + literal(rows[1]) + "\n"
        "def afterTwo : List Nat := " + literal(rows[2]) + "\n\n"
        "theorem witness : Rec0Rotation.compactThreeCheck 0 candidateCore = true := by\n"
        "  decide +kernel\n\n"
        "#check Rec0Rotation.compactThreeCheck_seed (u := 0) (C := candidateCore)\n"
        "  (by decide) witness 1 (by decide)\n"
        "#print axioms witness\n"
        "end Rec0Rotation.Even16CadicalCandidate\n"
    )

def validate_preparation(p):
    require(p["selected_call"]["n"] == 16 and p["selected_call"]["u"] == 0 and
            p["selected_call"]["laps"] == 3, "wrong prepared case")
    require(p["generated_instance"]["initialHalf"] == FIXED["initialHalf"],
            "initial-half identifiers changed")
    require(p["generated_instance"]["lapHalves"] == FIXED["lapHalves"],
            "lap checkpoint literals changed")
    require(p["original_donor_binding"]["selected_ports"] == FIXED["ports"],
            "ports changed")
    row_bytes = (json.dumps(FIXED["ports"], separators=(",", ":")) + "\n").encode("utf-8")
    require(exact_pin(pin_bytes(row_bytes), FIXED["ports_pin"]), "port-row identity")
    require(len(FIXED["ports"]) == 80 and
            all(len(p) == 3 and p[0] in (0, 1) and p[1] in (0, 1) and
                type(p[2]) is int and 0 <= p[2] <= 9 for p in FIXED["ports"]),
            "invalid fixed ports")
    require(p["generated_instance"]["variables"] == FIXED["variables"] and
            p["generated_instance"]["clauses"] == FIXED["clauses"] and
            p["generated_instance"]["literal_count"] == FIXED["literals"],
            "prepared counts changed")

def child_limits(cpu):
    os.setsid()
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (FIXED["limits"]["as_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (FIXED["limits"]["cpu_seconds"],) * 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--descriptor", required=True)
    parser.add_argument("--authorization", required=True)
    parser.add_argument("--inputs-dir", required=True)
    parser.add_argument("--tools-root", required=True)
    parser.add_argument("--runtime-evidence", required=True)
    parser.add_argument("--work-base", required=True)
    args = parser.parse_args()
    base = Path(args.work_base).resolve()
    base.mkdir(parents=True, exist_ok=True)
    work = base / ATTEMPT
    work.mkdir(exist_ok=False)
    result = {
        "schema": "p196.even16-native-cadical-result.v1",
        "attempt_id": ATTEMPT,
        "status": "PRECHECK_STARTED_NO_SOLVER_ENTRY",
        "solver_calls": 0,
        "formal_Lean_acceptance": False,
        "literal196_entry_claim": False,
        "previous_JS_attempt": "CONSUMED_UNKNOWN_NOT_REENTERED",
        "limits": FIXED["limits"],
        "started_utc": datetime.now(timezone.utc).isoformat(),
    }
    save_json(work / "RESULT.json", result)
    proc = None
    try:
        def handle_sigterm(signum, _frame):
            raise InterruptedError("received SIGTERM; outcome remains UNKNOWN")
        signal.signal(signal.SIGTERM, handle_sigterm)
        descriptor_path = Path(args.descriptor).resolve()
        authorization_path = Path(args.authorization).resolve()
        descriptor_raw = descriptor_path.read_bytes()
        authorization_raw = authorization_path.read_bytes()
        cfg = json.loads(descriptor_raw)
        authorization = json.loads(authorization_raw)
        descriptor_pin = pin_bytes(descriptor_raw)
        authorization_pin = pin_bytes(authorization_raw)
        runner_pin = pin_file(Path(__file__).resolve())
        require(cfg["attempt_id"] == ATTEMPT and cfg["maximum_solver_calls"] == 1,
                "wrong attempt descriptor")
        require(cfg["fixed"] == FIXED, "descriptor/frozen inputs differ")
        require(exact_pin(runner_pin, cfg["runner"]["pin"]), "runner identity mismatch")
        require(authorization["schema"] == "p196.exact-native-sat-entry-authorization.v1" and
                authorization["status"] == "AUTHORIZED_SINGLE_NATIVE_ATTEMPT" and
                authorization["owner"] == "/root" and
                authorization["attempt_id"] == ATTEMPT and
                authorization["maximum_solver_calls"] == 1 and
                isinstance(authorization["grant_ref"], str) and
                bool(authorization["grant_ref"].strip()),
                "new exact Root entry grant is absent")
        require(exact_pin(descriptor_pin, authorization["descriptor_pin"]),
                "grant does not bind this descriptor")
        require(authorization["cnf_pin"] == FIXED["input_pins"]["cnf"] and
                authorization["solver_sha256"] == FIXED["solver"]["manifest_row"]["sha256"],
                "grant input/solver mismatch")
        stage_exact(descriptor_path, work / "DESCRIPTOR.json", descriptor_pin)
        stage_exact(authorization_path, work / "AUTHORIZATION.json", authorization_pin)
        inputs = work / "inputs"
        inputs.mkdir()
        staged = {}
        for name, filename in FIXED["input_names"].items():
            target = inputs / filename
            staged[name] = stage_exact(Path(args.inputs_dir).resolve() / filename,
                                      target, FIXED["input_pins"][name])
        prep = load_json(inputs / FIXED["input_names"]["preparation"])
        validate_preparation(prep)
        cnf = inputs / FIXED["input_names"]["cnf"]
        initial_cnf = dimacs_summary(cnf)
        save_json(work / "INPUT_VALIDATION.json", {
            "status": "PASSED",
            "input_pins": staged,
            "dimacs": initial_cnf,
            "port_row": FIXED["ports_pin"],
            "signed_lap_checkpoints": FIXED["lapHalves"],
            "encoder_invocations": 0,
            "original_map_invocations_before_SAT": 0,
        })

        evidence = Path(args.runtime_evidence).resolve()
        runtime_path = evidence / "runtime.json"
        runtime = load_json(runtime_path)
        require(runtime["status"] == "PASSED" and
                runtime["artifact"]["id"] == FIXED["solver"]["artifact_id"] and
                runtime["artifact"]["run_id"] == FIXED["solver"]["original_run_id"] and
                runtime["toolchain"] == "leanprover/lean4:v4.19.0" and
                runtime["tool_builds"] == runtime["provider_compilations"] ==
                runtime["provider_replays"] == 0 and
                runtime["host_library_substitution"] is False,
                "exact tools-only restoration has not passed")
        manifest_path = evidence / "runtime-originals" / "runtime_manifest.json"
        manifest_pin = pin_file(manifest_path)
        require(exact_pin(manifest_pin, FIXED["solver"]["manifest"]),
                "original full runtime manifest identity mismatch")
        manifest = load_json(manifest_path)
        selected = [row for row in manifest["files"]
                    if row["path"] == FIXED["solver"]["manifest_row"]["path"]]
        require(len(selected) == 1, "nonunique/missing original solver manifest row")
        row = selected[0]
        expected = FIXED["solver"]["manifest_row"]
        require(row["type"] == "file" and all(row[key] == expected[key]
                for key in ("path", "mode", "bytes", "sha256")),
                "original solver row mismatch")
        tools_root = Path(args.tools_root).resolve()
        tool_path = tools_root / row["path"]
        require(not tool_path.is_symlink() and stat.S_ISREG(tool_path.lstat().st_mode),
                "solver is not an original regular file")
        solver = tool_path.resolve(strict=True)
        require(solver.is_relative_to(tools_root), "solver escapes restored tools root")
        require(stat.S_IMODE(solver.stat().st_mode) == row["mode"],
                "solver mode mismatch")
        solver_pin = pin_file(solver)
        require(solver_pin["bytes"] == row["bytes"] and
                solver_pin["sha256"] == row["sha256"], "solver bytes changed")
        stage_exact(runtime_path, work / "RUNTIME_RECEIPT.json", pin_file(runtime_path))
        save_json(work / "TOOL_CUSTODY.json", {
            "status": "PASSED",
            "original_manifest": manifest_pin,
            "original_manifest_row": row,
            "solver_path": str(solver),
            "actual_solver_pin": solver_pin,
            "runtime_receipt_pin": pin_file(runtime_path),
            "runtime_artifact_id": FIXED["solver"]["artifact_id"],
            "solver_version_probes": 0,
            "provider_builds": 0,
            "provider_replays": 0,
        })

        allowed_cpus = sorted(os.sched_getaffinity(0))
        require(bool(allowed_cpus), "no available CPU")
        cpu = allowed_cpus[0]
        argv = [str(solver), str(cnf)]
        env = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
        entry = {
            "schema": "p196.exact-native-sat-start.v1",
            "attempt_id": ATTEMPT,
            "status": "ENTRY_REQUESTED_OUTCOME_UNKNOWN",
            "entry_time_utc": datetime.now(timezone.utc).isoformat(),
            "descriptor_pin": descriptor_pin,
            "authorization_pin": authorization_pin,
            "grant_ref": authorization["grant_ref"],
            "runner_pin": runner_pin,
            "input_pins": staged,
            "solver_pin": solver_pin,
            "argv": argv,
            "cwd": str(work),
            "environment": env,
            "limits": FIXED["limits"],
            "cpu_affinity": [cpu],
            "maximum_solver_calls": 1,
            "retry_policy": "NONE",
        }
        save_json(work / "ENTRY_LATCH.json", entry, exclusive=True)
        save_json(work / "START.json", entry, exclusive=True)
        result.update(status="SOLVER_ENTRY_REQUESTED_UNKNOWN", solver_calls=1)
        save_json(work / "RESULT.json", result)
        stdout_path = work / "solver.stdout"
        stderr_path = work / "solver.stderr"
        timed_out = False
        before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        begun = time.monotonic()
        with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
            proc = subprocess.Popen(argv, cwd=str(work), env=env,
                                    stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                    preexec_fn=lambda: child_limits(cpu))
            try:
                remaining = max(0.0, FIXED["limits"]["wall_seconds"] -
                                (time.monotonic() - begun))
                exit_code = proc.wait(timeout=remaining)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(proc.pid, signal.SIGKILL)
                exit_code = proc.wait(timeout=10)
        after_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        terminal = {
            "status": "TIMEOUT_UNKNOWN" if timed_out else "PROCESS_TERMINATED",
            "exit_code": exit_code,
            "wall_seconds": time.monotonic() - begun,
            "cpu_user_seconds": after_usage.ru_utime - before_usage.ru_utime,
            "cpu_system_seconds": after_usage.ru_stime - before_usage.ru_stime,
            "maxrss_kib_cumulative_children": after_usage.ru_maxrss,
            "stdout": pin_file(stdout_path),
            "stderr": pin_file(stderr_path),
            "original_argv": argv,
            "original_cwd": str(work),
        }
        save_json(work / "SOLVER_TERMINAL.json", terminal)
        result["terminal"] = terminal
        require(exact_pin(pin_file(cnf), staged["cnf"]), "CNF changed during solve")
        require(pin_file(solver) == solver_pin, "solver changed during solve")
        if timed_out or exit_code not in (10, 20):
            result.update(status="UNKNOWN_NO_EXCLUSION", reason="timeout_or_nonterminal_exit")
            return 2

        parsed = parse_native_output(stdout_path, exit_code)
        if parsed["kind"] == "UNSAT":
            result.update(
                status="COMPUTATIONAL_RESTRICTED_UNSAT_UNCERTIFIED",
                solver_status="UNSAT",
                proof_certificate=None,
                formal_exclusion=False,
                restriction_scope={
                    "n": 16, "u": 0, "laps": 3,
                    "half_mass_mod9_cycles": FIXED["mass_cycles"],
                },
            )
            return 0
        model = parsed["model"]
        model_literals = [i if model[i] == 1 else -i
                          for i in range(1, FIXED["variables"] + 1)]
        save_json(work / "MODEL.json", {
            "status": "COMPLETE_PARSED_SAT_ASSIGNMENT",
            "variables": FIXED["variables"],
            "literals": model_literals,
            "same_assignment_repetitions": parsed["same_assignment_repetitions"],
        })
        checked = dimacs_summary(cnf, model)
        save_json(work / "CLAUSE_VALIDATION.json", checked)
        require(checked["unsatisfied_clauses"] == 0, "SAT model violates frozen CNF")
        candidate = validate_original_candidate(prep, model)
        save_json(work / "CANDIDATE.json", candidate)
        candidate_text = lean_candidate(candidate)
        with (work / "Candidate.lean").open("xb") as stream:
            stream.write(candidate_text.encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        result.update(
            status="SAT_VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            solver_status="SAT",
            validated_model_variables=FIXED["variables"],
            validated_CNF_clauses=FIXED["clauses"],
            original_compatible_laps=3,
            original_validated_steps=240,
            original_exact_closure=True,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            formal_exclusion=False,
            original_scalar_validator="direct_integer_transcription_of_pinned_compactMap_only",
        )
        return 0
    except BaseException as error:
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=10)
            except BaseException as cleanup_error:
                result["child_cleanup_error"] = repr(cleanup_error)
        result.update(
            status="UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else
                   "PRECHECK_BLOCKED_NO_SOLVER_ENTRY",
            error={"type": type(error).__name__, "message": str(error),
                   "traceback": traceback.format_exc()},
            formal_exclusion=False,
        )
        return 2
    finally:
        result["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            outputs = []
            for path in sorted(work.rglob("*")):
                if path.is_file() and path.name not in ("RESULT.json", "OUTPUT_MANIFEST.json") \
                        and not path.name.endswith(".tmp"):
                    require(not path.is_symlink(), "unexpected output symlink")
                    outputs.append({"relative_path": path.relative_to(work).as_posix(),
                                    "original_local_path": str(path), "pin": pin_file(path)})
            manifest_pin = save_json(work / "OUTPUT_MANIFEST.json", {
                "schema": "p196.exact-native-sat-output-manifest.v1",
                "attempt_id": ATTEMPT,
                "outputs": outputs,
                "original_receipt_paths_rewritten": False,
                "cleanup_performed": False,
            })
            result["output_manifest_pin"] = manifest_pin
        except BaseException as export_error:
            result["output_manifest_error"] = repr(export_error)
            result["status"] = "UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else \
                               "PRECHECK_BLOCKED_NO_SOLVER_ENTRY"
        save_json(work / "RESULT.json", result)
        print(json.dumps({
            "attempt_id": ATTEMPT,
            "status": result["status"],
            "solver_calls": result["solver_calls"],
            "result_path": str(work / "RESULT.json"),
            "result_pin": pin_file(work / "RESULT.json"),
        }, sort_keys=True), flush=True)
        if "output_manifest_error" in result:
            return 2

if __name__ == "__main__":
    sys.exit(main())
