#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n64/u0, six laps, all mass classes,
with a selected original Ck=C0 return for1<=k<=6 and qualified original artifact.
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

FIXED = json.loads(r'''{"attempt_id":"n64-u0-six-selectable-return-cadical-original01","n":64,"u":0,"laps":6,"variables":null,"clauses":null,"literals":null,"input_pins":{"cnf":null,"preparation":null,"encoder":{"git_blob":"d7ca18986e653e7b44d54fec44a0dc2cd9bb0209","bytes":4512,"sha256":"ccf4717c3661f86e33039e2bf85f750d9d9cef05ff1380012c591c045d32ae0e"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"0f9986a152c36872954064ee7b38855eaabad598","bytes":2287,"sha256":"d9f53dd32e2a22f3aba0e6dd80a07e2d13ac915c9a09e6471e6a3edcb9f5c5a3"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"input_readback":null,"generation_result":null,"cnf_custody":null},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_return_choice.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121],[122,123,124,125,126],[127,128,129,130,131],[132,133,134,135,136],[137,138,139,140,141],[142,143,144,145,146],[147,148,149,150,151],[152,153,154,155,156],[157,158,159,160,161]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":900,"wall_seconds":960},"lean_consumer":{"bytes":4793,"git_blob":"18f617062bf4b5ad52d143fd994a8631e40e5c27","sha256":"2e7ba6175a0e4f255748428bc616de081b3c2f0a8685182057db3011d3c0ed07"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b"},"preparation_artifact":{"status":"HELD_PENDING_ORIGINAL_N64_SIX_RETURN_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n64-u0-six-selectable-return-inputs-original01","run_id":null,"head_sha":null,"artifact_id":null,"artifact_name":null,"archive_pin":{"bytes":null,"sha256":null},"exact_members":{"CNF_CUSTODY.json":{"member":"p196-n64-six-return-generated01/outputs/CNF_CUSTODY.json","pin":null},"ENCODER_INVERSE.json":{"member":"p196-n64-six-return-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"0f9986a152c36872954064ee7b38855eaabad598","bytes":2287,"sha256":"d9f53dd32e2a22f3aba0e6dd80a07e2d13ac915c9a09e6471e6a3edcb9f5c5a3"}},"GENERATION_RESULT.json":{"member":"p196-n64-six-return-generated01/outputs/RESULT.json","pin":null},"INPUT_READBACK.json":{"member":"p196-n64-six-return-generated01/outputs/INPUT_READBACK.json","pin":null},"PORTS.json":{"member":"p196-n64-six-return-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"PREPARATION.json":{"member":"p196-n64-six-return-generated01/outputs/PREPARATION.json","pin":null},"encoder_return_choice.js":{"member":"p196-n64-six-return-generated01/inputs/encoder_return_choice.js","pin":{"git_blob":"d7ca18986e653e7b44d54fec44a0dc2cd9bb0209","bytes":4512,"sha256":"ccf4717c3661f86e33039e2bf85f750d9d9cef05ff1380012c591c045d32ae0e"}},"encoder_original.js":{"member":"p196-n64-six-return-generated01/inputs/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"instance.cnf":{"member":"p196-n64-six-return-generated01/outputs/instance.cnf","pin":null},"original_compact_map.js":{"member":"p196-n64-six-return-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":null},"preparation_metadata_source":{"pin":null,"signed_lap_arrays":"generated_instance.lapHalves","clause_histogram":"generated_instance.clause_length_histogram","return_selectors":"generated_instance.returnSelectors","application_clauses":"generated_instance.application_clauses","no_regeneration":true},"positive_filters":[],"transition_variables":null,"transition_clauses":null,"returnSelectors":null,"transition_only_cnf_pin":null}''')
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
    source, target = Path(source), Path(target)
    require(not source.is_symlink() and stat.S_ISREG(source.lstat().st_mode),
            "input is not an ordinary regular file")
    require(exact_pin(pin_file(source), expected), "input identity mismatch: " + str(source))
    with source.open("rb") as incoming, target.open("xb") as outgoing:
        while True:
            block = incoming.read(1048576)
            if not block:
                break
            outgoing.write(block)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    target.chmod(0o444)
    require(exact_pin(pin_file(target), expected), "staged identity mismatch")
    return pin_file(target)

def dimacs_summary(path, model=None, expected_clause_histogram=None):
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
    require(isinstance(expected_clause_histogram, dict), "exact prepared histogram absent")
    expected_histogram = {int(k): v for k, v in expected_clause_histogram.items()}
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

def decode_half(bit_rows, model, expected_count=32):
    require(len(bit_rows) == expected_count and all(len(row) == 5 for row in bit_rows),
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
        require(len(core) == [63, 63, 64, 64][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def validate_original_candidate(preparation, model):
    z = preparation["generated_instance"]
    halves = [decode_half(bits, model) for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h)) for h in halves]
    require(len(boundaries) == 7 and all(len(c) == 64 for c in boundaries),
            "wrong checkpoint widths")
    ports = preparation["original_donor_binding"]["selected_ports"]
    current = boundaries[0]
    laps = []
    for lap in range(6):
        result = compact_map_original_semantics(current, ports, lap)
        require(result["ok"], "original compatibility failed at lap " + str(lap))
        require(result["C"] == boundaries[lap + 1],
                "model/original-map checkpoint mismatch at lap " + str(lap + 1))
        laps.append(result)
        current = result["C"]
    selected = [choice["k"] for choice in z["returnSelectors"]
                if model[choice["selector"]] == 1]
    require(selected and all(1 <= k <= 6 for k in selected),
            "complete model selected no valid original return")
    require(all(boundaries[k] == boundaries[0] for k in selected),
            "selected original lap-boundary equality failed")
    period = selected[0]
    residues = [sum(h) % 9 for h in halves]
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 64, "halves": halves, "rows": boundaries,
            "half_mass_mod9": residues, "selected_mass_filters": [], "laps": laps,
            "all_six_flags": [r["ok"] for r in laps],
            "return_selectors": z["returnSelectors"], "true_selector_periods": selected,
            "candidate_period": period, "candidate_rows": boundaries[:period + 1],
            "selected_exact_closure": True, "least_period_claim": False,
            "positive_filters": [], "hard_final_equality_required": False,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}

def lean_candidate(candidate):
    rows = candidate["candidate_rows"]
    period = candidate["candidate_period"]
    require(1 <= period <= 6 and len(rows) == period + 1 and rows[-1] == rows[0],
            "invalid literal cycle table")
    def literal(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"
    row_table = "[" + ",\n  ".join(literal(row) for row in rows) + "]"
    return (
        "import CompactArbitraryCycle\n\n"
        "/- Computational candidate only; strict compilation, same-object replay,\n"
        "   and full-type/axiom audit remain pending. No literal196 or least-period claim. -/\n"
        "namespace Rec0Rotation.N64ReturnChoiceCandidate\n"
        "set_option autoImplicit false\n"
        "set_option Elab.async false\n"
        "set_option maxRecDepth 10000\n"
        "set_option maxHeartbeats 1000000\n\n"
        "def candidatePeriod : Nat := " + str(period) + "\n"
        "def candidateRows : List (List Nat) := " + row_table + "\n"
        "def candidateOrbit (j : Nat) : List Nat := candidateRows.getD j []\n"
        "def candidateCore : List Nat := candidateOrbit 0\n\n"
        "theorem witness :\n"
        "    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck\n"
        "      0 candidatePeriod candidateOrbit = true := by\n"
        "  decide +kernel\n\n"
        "theorem seed (q : Nat) (hq : 80*candidatePeriod ≤ q) :\n"
        "    0 < Agent120.Neutral.val 10\n"
        "      (P8UniversalPump.template 0 q\n"
        "        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧\n"
        "    Agent120.Neutral.Lychrel 10\n"
        "      (Agent120.Neutral.val 10\n"
        "        (P8UniversalPump.template 0 q\n"
        "          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧\n"
        "    P8UniversalPump.wordIter (80*candidatePeriod)\n"
        "      (P8UniversalPump.template 0 q\n"
        "        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =\n"
        "    P8UniversalPump.template 0 (q+candidatePeriod)\n"
        "      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := by\n"
        "  exact Rec0Rotation.CompactArbitraryCycle.compactCycleCheck_seed\n"
        "    (u := 0) (k := candidatePeriod) (F := candidateOrbit)\n"
        "    (by decide) witness q hq\n\n"
        "#print axioms witness\n"
        "#print axioms seed\n"
        "end Rec0Rotation.N64ReturnChoiceCandidate\n"
    )

def lean_candidate_audit():
    return r'''import Candidate

/- Imported full types. Strict candidate compilation must precede this audit. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Rec0Rotation.N64ReturnChoiceCandidate

example : Rec0Rotation.CompactArbitraryCycle.compactCycleCheck
    0 candidatePeriod candidateOrbit = true := witness
example (q : Nat) (hq : 80*candidatePeriod ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter (80*candidatePeriod)
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+candidatePeriod)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := seed q hq

#print Rec0Rotation.N64ReturnChoiceCandidate.witness
#print Rec0Rotation.N64ReturnChoiceCandidate.seed
#print axioms Rec0Rotation.N64ReturnChoiceCandidate.witness
#print axioms Rec0Rotation.N64ReturnChoiceCandidate.seed
'''

def validate_preparation(p):
    require(p["schema"] == "p196.n64-six-return.preparation01.v1" and
            p["status"] == "GENERATED_AWAITING_INDEPENDENT_FILE_READBACK" and
            p["generation_attempt_id"] == FIXED["preparation_artifact"]["generation_attempt_id"] and
            p["solver_attempt_id"] == ATTEMPT, "wrong original preparation")
    require(p["selected_call"] == {"n": 64, "u": 0, "laps": 6,
                                   "selectMassThreeCycle": False}, "wrong prepared case")
    require(p["encoder"] == FIXED["input_pins"]["encoder"] and
            p["encoder_base"] == FIXED["input_pins"]["encoder_base"] and
            p["encoder_inverse"] == FIXED["input_pins"]["encoder_inverse"] and
            p["original_map"] == FIXED["input_pins"]["original_map"],
            "original source bindings changed")
    z = p["generated_instance"]
    require(z["initialHalf"] == FIXED["initialHalf"] and
            z["initialHalf"] == [[2 + 5*i + bit for bit in range(5)] for i in range(32)],
            "initial-half identifiers changed")
    require(len(z["lapHalves"]) == 7 and z["lapHalves"][0] == z["initialHalf"] and
            all(len(half) == 32 and all(len(bits) == 5 and
                all(type(lit) is int and 1 <= abs(lit) <= FIXED["transition_variables"] for lit in bits)
                for bits in half) for half in z["lapHalves"]),
            "invalid signed lap checkpoint arrays in exact preparation")
    require(p["original_donor_binding"]["selected_ports"] == FIXED["ports"] and
            p["original_donor_binding"]["ports_pin"] == FIXED["ports_pin"], "ports changed")
    row_bytes = (json.dumps(FIXED["ports"], separators=(",", ":")) + "\n").encode("utf-8")
    require(exact_pin(pin_bytes(row_bytes), FIXED["ports_pin"]), "port-row identity")
    require(len(FIXED["ports"]) == 80 and
            all(len(port) == 3 and port[0] in (0, 1) and port[1] in (0, 1) and
                type(port[2]) is int and 0 <= port[2] <= 9 for port in FIXED["ports"]),
            "invalid fixed ports")
    require(z["variables"] == FIXED["variables"] and z["clauses"] == FIXED["clauses"] and
            z["literal_count"] == FIXED["literals"] and
            z["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            isinstance(z["clause_length_histogram"], dict), "prepared dimensions changed")
    require(z["selectedFilters"] == [] and FIXED["selected_mass_filters"] == [] and
            z["positive_filters"] == FIXED["positive_filters"] == [],
            "unexpected mass/head restriction")
    require(z["checkpoints"] == [0, 80, 160, 240, 320, 400, 480] and len(z["stageMeta"]) == 480 and
            z["original_step_widths_period4"] == [63, 63, 64, 64] and
            all(stage["t"] == i and stage["width"] == [63, 63, 64, 64][i % 4]
                for i, stage in enumerate(z["stageMeta"])),
            "prepared original-step schedule changed")
    require(z["transition_variables"] == FIXED["transition_variables"] ==
                z["stageMeta"][-1]["variables"] and
            z["transition_clauses"] == FIXED["transition_clauses"] ==
                z["stageMeta"][-1]["clauses"] and
            FIXED["variables"] == FIXED["transition_variables"] + 6,
            "original transition/selector dimensions changed")
    expected_selectors = [{"k": k, "selector": FIXED["transition_variables"] + k}
                          for k in range(1, 7)]
    require(z["returnSelectors"] == FIXED["returnSelectors"] == expected_selectors and
            z["return_selector_clause"] ==
                [choice["selector"] for choice in expected_selectors] and
            z["closure_kind"] == "selected_return_to_initial_lap_boundary" and
            z["hard_final_equality"] is False,
            "six optional return choices changed")
    application = []
    def append_original_normalized(clause):
        unique = list(dict.fromkeys(clause))
        if 1 in unique or any(-lit in unique for lit in unique):
            return
        application.append([lit for lit in unique if lit != -1])
    for choice in expected_selectors:
        selector = choice["selector"]
        target = z["lapHalves"][choice["k"]]
        for initial_bits, target_bits in zip(z["initialHalf"], target):
            for initial, final in zip(initial_bits, target_bits):
                append_original_normalized([-selector, -initial, final])
                append_original_normalized([-selector, initial, -final])
    append_original_normalized(z["return_selector_clause"])
    require(z["application_clauses"] == application and
            z["clauses"] == z["transition_clauses"] + len(application) and
            z["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"],
            "guarded return suffix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "preparation entry accounting changed")

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(binding["status"] == "QUALIFIED_ORIGINAL_N64_SIX_RETURN_PREPARATION01_ARTIFACT",
            "HELD: original n64 six-return preparation01 artifact has not been fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n64-u0-six-selectable-return-inputs-original01",
            "wrong artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n64-six-return-preparation01-" + str(binding["run_id"]) + "-attempt-1",
            "unbound original run/artifact identity")
    require(all(isinstance(pin, dict) and set(pin) == {"git_blob", "bytes", "sha256"} and
                type(pin["bytes"]) is int and pin["bytes"] > 0 and
                re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None and
                re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None
                for pin in FIXED["input_pins"].values()), "unbound exact input pin")
    archive = binding["archive_pin"]
    require(isinstance(archive, dict) and set(archive) == {"bytes", "sha256"} and
            type(archive["bytes"]) is int and 0 < archive["bytes"] <= binding["maximum_archive_bytes"] and
            re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None,
            "unbound original archive identity")
    require(type(FIXED["variables"]) is int and FIXED["variables"] >= 167 and
            type(FIXED["clauses"]) is int and FIXED["clauses"] > 6 and
            type(FIXED["literals"]) is int and FIXED["literals"] >= FIXED["clauses"] and
            type(FIXED["transition_variables"]) is int and
            type(FIXED["transition_clauses"]) is int and
            isinstance(FIXED["returnSelectors"], list) and len(FIXED["returnSelectors"]) == 6 and
            isinstance(FIXED["transition_only_cnf_pin"], dict),
            "unbound generated dimensions or return selectors")
    require(FIXED["preparation_metadata_source"]["pin"] == FIXED["input_pins"]["preparation"],
            "signed arrays/histogram do not bind exact preparation")
    require(isinstance(binding["exact_members"], dict) and
            set(binding["exact_members"]) == set(FIXED["input_names"].values()) and
            all(binding["exact_members"][FIXED["input_names"][name]]["pin"] == pin
                for name, pin in FIXED["input_pins"].items()),
            "artifact member/input binding differs")

def verify_preparation_artifact(evidence):
    evidence = Path(evidence).resolve()
    binding = FIXED["preparation_artifact"]
    receipt_path = evidence / "INPUT_TRANSPORT.json"
    metadata_path = evidence / "ARTIFACT_METADATA.json"
    require(receipt_path.stat().st_size <= 2097152 and metadata_path.stat().st_size <= 2097152,
            "oversized artifact receipt/metadata")
    receipt, metadata = load_json(receipt_path), load_json(metadata_path)
    require(receipt["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
            receipt["binding"] == binding and
            exact_pin(receipt["archive_pin"], binding["archive_pin"]) and
            receipt["solver_calls"] == receipt["encoder_calls"] == 0,
            "artifact transport was not qualified")
    require(exact_pin(pin_file(evidence / "input-artifact.zip"), binding["archive_pin"]),
            "downloaded original archive changed")
    require(metadata["id"] == binding["artifact_id"] and
            metadata["name"] == binding["artifact_name"] and metadata["expired"] is False and
            metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
            metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
            metadata["workflow_run"]["id"] == binding["run_id"] and
            metadata["workflow_run"]["head_sha"] == binding["head_sha"],
            "original artifact metadata identity differs")
    require(receipt["metadata_pin"] == pin_file(metadata_path) and
            receipt["extracted_files"] ==
                {name: row["pin"] for name, row in binding["exact_members"].items()},
            "artifact file readback manifest differs")
    return receipt_path, metadata_path

def verify_preparation_readback(inputs):
    readback = load_json(inputs / FIXED["input_names"]["input_readback"])
    terminal = load_json(inputs / FIXED["input_names"]["generation_result"])
    custody = load_json(inputs / FIXED["input_names"]["cnf_custody"])
    require(readback["status"] == terminal["status"] == "PREPARED_EXACT_INPUTS_NO_SOLVER" and
            terminal["returncode"] == 0 and terminal["process_calls"] == 1 and
            terminal["encoder_entry_observed"] is True and
            terminal["solver_calls"] == terminal["native_proof_calls"] == 0,
            "original n64 six-return preparation01 did not qualify")
    require(readback["preparation_pin"] == FIXED["input_pins"]["preparation"] and
            readback["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            readback["variables"] == FIXED["variables"] and
            readback["clauses"] == FIXED["clauses"] and
            readback["literals"] == FIXED["literals"] and
            readback["returnSelectors"] == FIXED["returnSelectors"] and
            readback["return_selector_clause"] ==
                [choice["selector"] for choice in FIXED["returnSelectors"]] and
            readback["transition_variables"] == FIXED["transition_variables"] and
            readback["transition_clauses"] == FIXED["transition_clauses"] and
            readback["application_clause_count"] ==
                FIXED["clauses"] - FIXED["transition_clauses"] and
            readback["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["all_mass"] is True and readback["hard_final_equality"] is False and
            readback["checkpoint_count"] == 7 and readback["original_flag_count"] == 480 and
            readback["encoder_calls"] == 1 and readback["solver_calls"] == 0,
            "original input readback binding differs")
    require(custody["cnf"] == FIXED["input_pins"]["cnf"] and
            custody["whole_cnf_readback"] is True and custody["concatenation_verified"] is True and
            custody["ordinary_git_creation"] is False,
            "original artifact-file custody differs")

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
    parser.add_argument("--input-artifact-evidence", required=True)
    parser.add_argument("--tools-root", required=True)
    parser.add_argument("--runtime-evidence", required=True)
    parser.add_argument("--work-base", required=True)
    args = parser.parse_args()
    base = Path(args.work_base).resolve()
    base.mkdir(parents=True, exist_ok=True)
    work = base / ATTEMPT
    work.mkdir(exist_ok=False)
    result = {
        "schema": "p196.n64-six-return-native-cadical-result.v1",
        "attempt_id": ATTEMPT,
        "status": "PRECHECK_STARTED_NO_SOLVER_ENTRY",
        "solver_calls": 0,
        "formal_Lean_acceptance": False,
        "literal196_entry_claim": False,
        "previous_consumed_attempts": FIXED["prior_consumed_attempts"],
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
        require_qualified_input_binding()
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
                authorization["solver_sha256"] == FIXED["solver"]["manifest_row"]["sha256"] and
                authorization["preparation_artifact"] == FIXED["preparation_artifact"],
                "grant input/solver/original-artifact mismatch")
        stage_exact(descriptor_path, work / "DESCRIPTOR.json", descriptor_pin)
        stage_exact(authorization_path, work / "AUTHORIZATION.json", authorization_pin)
        receipt_path, metadata_path = verify_preparation_artifact(args.input_artifact_evidence)
        stage_exact(receipt_path, work / "INPUT_TRANSPORT.json", pin_file(receipt_path))
        stage_exact(metadata_path, work / "ARTIFACT_METADATA.json", pin_file(metadata_path))
        inputs = work / "inputs"
        inputs.mkdir()
        staged = {}
        for name, filename in FIXED["input_names"].items():
            target = inputs / filename
            staged[name] = stage_exact(Path(args.inputs_dir).resolve() / filename,
                                      target, FIXED["input_pins"][name])
        prep = load_json(inputs / FIXED["input_names"]["preparation"])
        validate_preparation(prep)
        verify_preparation_readback(inputs)
        prepared_histogram = prep["generated_instance"]["clause_length_histogram"]
        cnf = inputs / FIXED["input_names"]["cnf"]
        initial_cnf = dimacs_summary(cnf, expected_clause_histogram=prepared_histogram)
        save_json(work / "INPUT_VALIDATION.json", {
            "status": "PASSED",
            "input_pins": staged,
            "dimacs": initial_cnf,
            "port_row": FIXED["ports_pin"],
            "signed_lap_checkpoints": prep["generated_instance"]["lapHalves"],
            "return_selectors": FIXED["returnSelectors"],
            "transition_only_cnf_pin": FIXED["transition_only_cnf_pin"],
            "positive_filters": [],
            "hard_final_equality_required": False,
            "original_preparation_artifact": FIXED["preparation_artifact"],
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
                    "n": 64, "u": 0, "laps": 6,
                    "return_choices": [1, 2, 3, 4, 5, 6],
                    "hard_final_equality_required": False,
                    "selected_mass_filters": [],
                    "positive_filters": FIXED["positive_filters"],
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
        checked = dimacs_summary(cnf, model, expected_clause_histogram=prepared_histogram)
        save_json(work / "CLAUSE_VALIDATION.json", checked)
        require(checked["unsatisfied_clauses"] == 0, "SAT model violates frozen CNF")
        candidate = validate_original_candidate(prep, model)
        save_json(work / "CANDIDATE.json", candidate)
        candidate_text = lean_candidate(candidate)
        with (work / "Candidate.lean").open("xb") as stream:
            stream.write(candidate_text.encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        with (work / "CandidateImportedAudit.lean").open("xb") as stream:
            stream.write(lean_candidate_audit().encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        result.update(
            status="SAT_VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            solver_status="SAT",
            validated_model_variables=FIXED["variables"],
            validated_CNF_clauses=FIXED["clauses"],
            original_compatible_laps=6,
            original_validated_steps=480,
            original_selected_closure=True,
            candidate_period=candidate["candidate_period"],
            true_selector_periods=candidate["true_selector_periods"],
            least_period_claim=False,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            candidate_imported_audit_pin=pin_file(work / "CandidateImportedAudit.lean"),
            hard_final_equality_required=False,
            selected_mass_filters=[],
            positive_filters=[],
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
