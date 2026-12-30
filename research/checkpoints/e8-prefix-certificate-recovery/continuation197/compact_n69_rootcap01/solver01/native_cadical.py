#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n69/u0, one lap, all mass classes,
with the original hard C80=C0 return and fixed r32 center/carry/delay constraints.
New actual input/artifact bindings and a fresh solver grant are required.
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

FIXED = json.loads(r'''{"attempt_id":"n69-u0-r32-root-cap-cadical-original01","n":69,"u":0,"laps":1,"variables":143948,"clauses":496361,"literals":1321333,"input_pins":{"cnf":{"git_blob":"7f4506efacde8521a117ffeed232c7210a2d4375","bytes":9920196,"sha256":"ddf59bba106b5d7ed7f0a7df465ec6031bdc9de1eb71b0c7b4a4e8f410b3a80e"},"preparation":{"git_blob":"95e24d3015328f55f9335754351c89a7de56554d","bytes":358626,"sha256":"2460cace579b912165047840c5ad2c1e8b555d5fabe37afc436d88dbe8d03d52"},"encoder":{"git_blob":"ac7295800d0c85c22f982ef7e7cef85fac55acbd","bytes":7931,"sha256":"2e6346d988e8f1cc676b720fab3dc2ac352f16b4859f9a1217029f462cb3240b"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"022c96d2722fa282be3b1cb0d88721eeb298b614","bytes":7060,"sha256":"90bdfd635512c272f9af74e85e0f05d7ddeb7f7bfe1ce685b5ad6481e24d4f87"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"input_readback":{"git_blob":"b56b012a62dec0973696b944979aef6b3fe65a55","bytes":1874,"sha256":"e5e14e247d9ee2ed68eaf2ba2ec4c1c3d3f0a18d72d27224a148b8715e297235"},"generation_result":{"bytes":2294,"sha256":"b16ee0faa0405e805d3f10fd904e756cf69e16753065fe14335460ac32e7333d","git_blob":"4517925ed06ef7c6dcb02a190336ed2cba76a9e1"},"cnf_custody":{"git_blob":"d86f6ac54f08dca4e2c7236522f3a68b50787feb","bytes":3227,"sha256":"6402677cce40a68f757f9181eb11e6bd4f76fb8ca52ee6890552b36e16a94474"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_root_cap.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121],[122,123,124,125,126],[127,128,129,130,131],[132,133,134,135,136],[137,138,139,140,141],[142,143,144,145,146],[147,148,149,150,151],[152,153,154,155,156],[157,158,159,160,161],[162,163,164,165,166],[167,168,169,170,171],[172,173,174,175,176]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":900,"wall_seconds":960},"lean_consumer":{"git_blob":"19dcdb4fb9271027e10d1f5d404f9959a9a091ca","bytes":3095,"sha256":"02803638ee53a5968507190a67f1aee12b700a776ace4a30fb04173c18db1c04"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b","n64_six_return_original":"615c960339f6d8e38a780abdd88850808df0df92","n64_exact_head_six_return_original":"beaf9386789c91e187323219b67298970870463b"},"preparation_artifact":{"status":"QUALIFIED_ORIGINAL_N69_ROOT_CAP_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n69-u0-r32-root-cap-inputs-original01","run_id":52849487458,"head_sha":"be396edfba2cb61949e52350a2f9bdc4a60228d6","artifact_id":18282235943,"artifact_name":"p196-root197-n69-rootcap-input01-52849487458-attempt-1","archive_pin":{"bytes":20732469,"sha256":"0fa055b57fdab63f4acb0cb78ed206b6f4350af4005acaa489d525f2467a71f8"},"exact_members":{"instance.cnf":{"member":"p196-n69-rootcap-input-generated01/outputs/instance.cnf","pin":{"git_blob":"7f4506efacde8521a117ffeed232c7210a2d4375","bytes":9920196,"sha256":"ddf59bba106b5d7ed7f0a7df465ec6031bdc9de1eb71b0c7b4a4e8f410b3a80e"}},"PREPARATION.json":{"member":"p196-n69-rootcap-input-generated01/outputs/PREPARATION.json","pin":{"git_blob":"95e24d3015328f55f9335754351c89a7de56554d","bytes":358626,"sha256":"2460cace579b912165047840c5ad2c1e8b555d5fabe37afc436d88dbe8d03d52"}},"encoder_root_cap.js":{"member":"p196-n69-rootcap-input-generated01/inputs/encoder_root_cap.js","pin":{"git_blob":"ac7295800d0c85c22f982ef7e7cef85fac55acbd","bytes":7931,"sha256":"2e6346d988e8f1cc676b720fab3dc2ac352f16b4859f9a1217029f462cb3240b"}},"original_compact_map.js":{"member":"p196-n69-rootcap-input-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"encoder_original.js":{"member":"p196-n69-rootcap-input-generated01/inputs/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"ENCODER_INVERSE.json":{"member":"p196-n69-rootcap-input-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"022c96d2722fa282be3b1cb0d88721eeb298b614","bytes":7060,"sha256":"90bdfd635512c272f9af74e85e0f05d7ddeb7f7bfe1ce685b5ad6481e24d4f87"}},"PORTS.json":{"member":"p196-n69-rootcap-input-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"INPUT_READBACK.json":{"member":"p196-n69-rootcap-input-generated01/outputs/INPUT_READBACK.json","pin":{"git_blob":"b56b012a62dec0973696b944979aef6b3fe65a55","bytes":1874,"sha256":"e5e14e247d9ee2ed68eaf2ba2ec4c1c3d3f0a18d72d27224a148b8715e297235"}},"GENERATION_RESULT.json":{"member":"p196-n69-rootcap-input-generated01/outputs/RESULT.json","pin":{"bytes":2294,"sha256":"b16ee0faa0405e805d3f10fd904e756cf69e16753065fe14335460ac32e7333d","git_blob":"4517925ed06ef7c6dcb02a190336ed2cba76a9e1"}},"CNF_CUSTODY.json":{"member":"p196-n69-rootcap-input-generated01/outputs/CNF_CUSTODY.json","pin":{"git_blob":"d86f6ac54f08dca4e2c7236522f3a68b50787feb","bytes":3227,"sha256":"6402677cce40a68f757f9181eb11e6bd4f76fb8ca52ee6890552b36e16a94474"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":{"git_blob":"2b166df12928599ffb4b9e4f0a47cee318e718bd","bytes":116160,"sha256":"19dfa7e8b53041c6337d5005b4631ca7c2d1cd36633cc0df55e9685df3db620c"}},"preparation_metadata_source":{"pin":{"git_blob":"95e24d3015328f55f9335754351c89a7de56554d","bytes":358626,"sha256":"2460cace579b912165047840c5ad2c1e8b555d5fabe37afc436d88dbe8d03d52"},"signed_lap_arrays":"generated_instance.lapHalves","clause_histogram":"generated_instance.clause_length_histogram","application_clauses":"generated_instance.application_clauses","no_regeneration":true,"signed_root_observations":"generated_instance.root_cap_application.observations","raw_root_units":"generated_instance.root_cap_application.unitLiterals","root_unit_clauses":"generated_instance.root_cap_application.unit_clauses"},"positive_filters":["fixed_r32_root_center_and_ports"],"transition_variables":143948,"transition_clauses":493931,"transition_only_cnf_pin":{"git_blob":"15fe3eb05423e7ee2b3de8aa5d69b178aba785cd","bytes":9897363,"sha256":"97131613fa06a8fc7665960e5e5bae007d6a38c4e62c0addd35fef88cdb06b19"},"original_complete_prefix":{"variables":143948,"clauses":494280,"cnf_pin":{"git_blob":"1b464460009337e73358c16dc4d06048f4854a7c","bytes":9902030,"sha256":"ae069b6e24861847913dcb45429c84a1b7ef8208822fec3d03ecdf5932a9459a"},"transition_variables":143948,"transition_clauses":493931,"transition_only_cnf_pin":{"git_blob":"15fe3eb05423e7ee2b3de8aa5d69b178aba785cd","bytes":9897363,"sha256":"97131613fa06a8fc7665960e5e5bae007d6a38c4e62c0addd35fef88cdb06b19"},"source_encoder":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"header":"p cnf 143948 494280\n","scope":"All80 original transitions and hard C80=C0 return; observed from the one distinct n69 generation, before root units."},"cap_width":32,"root_cap_constraints":{"cap_width":32,"center_rows":[[0,9,16,9,0],[10,6,6,10],[0,13,13,0],[10,4,8,4,10]],"root_ports":[[1,0,1],[0,1,0],[1,0,9],[0,1,0]],"observation_count":80,"signed_literals":true,"extra_sat_variables":0,"extra_arithmetic_nodes":0,"raw_pin_calls":{"coefficientBits":1800,"carryBits":160,"delayBits":160,"total":2120},"clause_count":2081,"clause_body_pin":{"git_blob":"d69528b7fef50943b83dc62a55c415846e339dba","bytes":18166,"sha256":"b586fab015a26a470ce7bcdbe14227a64f87da70d74ddc93cc70bba9f889eb65"},"original_prefix_nodes":143772}}''')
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
        normalization_carries = [carry]
        for coefficient in core:
            value = coefficient + carry
            digits.append(value % 10)
            carry = value // 10
            normalization_carries.append(carry)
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
        require(len(core) == [68, 68, 69, 69][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "normalization_carries": normalization_carries,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def decode_root_literal(lit, model):
    require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
            "invalid signed root observation literal")
    require(len(model) == FIXED["variables"] + 1 and model[abs(lit)] in (1, 2),
            "root observation has no complete assigned value")
    return int(model[abs(lit)] == (1 if lit > 0 else 2))


def decode_root_bits(bits, model, width):
    require(isinstance(bits, list) and len(bits) == width,
            "wrong signed root bit width")
    return sum(decode_root_literal(lit, model) << bit
               for bit, lit in enumerate(bits))


def validate_original_candidate(preparation, model):
    # One scalar80-step validation, only after complete SAT/CNF validation.
    require(preparation["selected_call"] ==
            {"n": 69, "u": 0, "laps": 1, "selectMassThreeCycle": False},
            "wrong original positive application")
    z = preparation["generated_instance"]
    require(z["hard_final_equality"] is True and
            z["closure_kind"] == "original_fixed_return_after_80_steps" and
            z["selectedFilters"] == [] and
            z["positive_filters"] == ["fixed_r32_root_center_and_ports"] and
            z["checkpoints"] == [0, 80],
            "wrong original return/filter contract")
    require(z["initialHalf"] == z["lapHalves"][0],
            "initial signed half is not the first original checkpoint")
    halves = [decode_half(bits, model, expected_count=35)
              for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h[:34])) for h in halves]
    require(len(boundaries) == 2 and all(len(c) == 69 for c in boundaries) and
            all(c == list(reversed(c)) for c in boundaries),
            "wrong original odd-width checkpoint rows")
    ports_binding = preparation["original_donor_binding"]
    require(ports_binding["ports_pin"] ==
            {"git_blob": "f11a3e71e70cce35020e5bf55aada6f1f578d31a",
             "bytes": 642,
             "sha256": "e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},
            "wrong exact original donor port binding")
    ports = ports_binding["selected_ports"]
    require(isinstance(ports, list) and len(ports) == 80 and
            all(isinstance(p, list) and len(p) == 3 and
                all(type(v) is int for v in p) and
                p[0] in (0, 1) and p[1] in (0, 1) and 0 <= p[2] <= 9
                for p in ports), "invalid original donor port table")
    mapped = compact_map_original_semantics(boundaries[0], ports, 0)
    require(mapped["ok"] and mapped["carryFailures"] == mapped["delayFailures"] == 0,
            "original80-step compact compatibility failed")
    require(mapped["C"] == boundaries[1] == boundaries[0],
            "original hard C80=C0 failed or encoded checkpoint disagrees")

    center_rows = [[0, 9, 16, 9, 0], [10, 6, 6, 10],
                   [0, 13, 13, 0], [10, 4, 8, 4, 10]]
    root_ports = [[1, 0, 1], [0, 1, 0], [1, 0, 9], [0, 1, 0]]
    rc = z["root_cap_application"]
    require(rc["schema"] == "p196.compact.n69.root-cap-observations.v1" and
            rc["capWidth"] == 32 and rc["centerRows"] == center_rows and
            rc["rootPorts"] == root_ports and
            rc["observedBeforeOriginalStep"] is True and
            rc["observedBeforeOriginalDigitEdit"] is True and
            rc["hardFinalEquality"] is True and rc["allMass"] is True and
            rc["addedVariables"] == 0 and rc["addedNodes"] == 0,
            "wrong frozen root observation contract")
    observations, trace = rc["observations"], mapped["trace"]
    require(len(observations) == len(trace) == 80,
            "incomplete original root observation history")
    checked_rows, raw_units = [], []
    coefficient_calls = carry_calls = delay_calls = 0
    for t, (observation, step) in enumerate(zip(observations, trace)):
        phase, width = t % 4, [69, 68, 68, 69][t % 4]
        left, right = 32, width - 32
        center, port = center_rows[phase], root_ports[phase]
        require(step["lap"] == 0 and step["step"] == step["global_step"] == t and
                step["port"] == ports[t] and len(step["input"]) == width and
                len(step["normalized"]) == width and
                len(step["normalization_carries"]) == width + 1 and
                observation["t"] == t and observation["phase"] == phase and
                observation["sourceWidth"] == width and
                observation["cuts"] == [left, right],
                "original pre-step root indices disagree at" + str(t))
        middle_bits = observation["middle"]
        middle = decode_half(middle_bits, model, expected_count=len(center))
        require(middle == step["input"][left:right] == center,
                "encoded/original/fixed center disagreement at" + str(t))
        carries_bits = observation["normalizationCarries"]
        require(isinstance(carries_bits, list) and len(carries_bits) == width + 1,
                "incomplete encoded normalization carries at" + str(t))
        carries = [decode_root_literal(lit, model) for lit in carries_bits]
        require(carries == step["normalization_carries"],
                "encoded/original full normalization carry disagreement at" + str(t))
        require(observation["carryLiterals"] ==
                [carries_bits[left], carries_bits[right]] and
                [carries[left], carries[right]] == port[:2],
                "actual two root interfaces disagree at" + str(t))
        for word, value in zip(middle_bits, center):
            for bit, lit in enumerate(word):
                raw_units.append(lit if (value >> bit) & 1 else -lit)
                coefficient_calls += 1
        for lit, value in zip(observation["carryLiterals"], port[:2]):
            raw_units.append(lit if value else -lit)
            carry_calls += 1
        delay = observation["delay"]
        if phase in (0, 2):
            index = left if phase == 0 else right
            require(delay["kind"] == "normalized_digit" and delay["index"] == index,
                    "wrong phase-specific pre-edit root delay index at" + str(t))
            delay_value = decode_root_bits(delay["literals"], model, 4)
            require(delay_value == step["normalized"][index] == port[2],
                    "encoded/original/fixed root delay disagreement at" + str(t))
            for bit, lit in enumerate(delay["literals"]):
                raw_units.append(lit if (port[2] >> bit) & 1 else -lit)
                delay_calls += 1
        else:
            require(delay == {"kind": "constant_zero", "index": None,
                              "literals": [], "value": 0} and port[2] == 0,
                    "odd-phase root delay is not exactly constant zero")
            delay_value = 0
        checked_rows.append({"t": t, "phase": phase, "source_width": width,
                             "cuts": [left, right], "middle": middle,
                             "normalization_carries": carries,
                             "root_port": [carries[left], carries[right], delay_value]})
    raw_calls = {"coefficientBits": coefficient_calls, "carryBits": carry_calls,
                 "delayBits": delay_calls, "total": len(raw_units)}
    require(raw_calls == {"coefficientBits": 1800, "carryBits": 160,
                          "delayBits": 160, "total": 2120} and
            rc["rawPinCalls"] == raw_calls and rc["unitLiterals"] == raw_units and
            all(decode_root_literal(lit, model) == 1 for lit in raw_units),
            "complete original signed root unit application disagrees")
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 69, "cap_width": 32, "laps": [mapped],
            "halves": halves, "rows": boundaries,
            "initial_coefficients": boundaries[0],
            "candidate_period": 1, "least_period_claim": False,
            "selected_mass_filters": [],
            "positive_filters": ["fixed_r32_root_center_and_ports"],
            "root_observations": checked_rows, "raw_root_pin_calls": raw_calls,
            "all80_original_flags": True, "all80_root_model_joins": True,
            "complete_actual_normalization_carries_validated": True,
            "complete_pre_edit_root_delay_digits_validated": True,
            "all2120_signed_root_units_validated": True,
            "hard_final_equality_required": True, "selected_exact_closure": True,
            "original_scalar_map_calls_after_complete_SAT": 1,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}


def lean_candidate(candidate):
    coefficients = candidate["initial_coefficients"]
    if (len(coefficients) != 69 or
        any(type(x) is not int or not 0 <= x <= 18 for x in coefficients) or
        coefficients != list(reversed(coefficients))):
        raise ValueError("The fixed n69 candidate must be symmetric with coefficients0..18")
    literal = json.dumps(coefficients, separators=(",", ":"))
    return """import CompactCheck

/- Computational candidate only. Original strict compilation, same-object replay,
   and full imported type/axiom audit remain pending. No literal196 entry claim. -/
namespace Rec0Rotation.FixedRootCapCandidate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def candidateCore : List Nat := """ + literal + """

theorem witness : Rec0Rotation.compactCheck 0 candidateCore = true := by
  decide +kernel

theorem seed (q : Nat) (hq : 1 ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter 80
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+1)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := by
  exact Rec0Rotation.compact_seed (u := 0) (C := candidateCore)
    (by decide) witness q hq

#print axioms witness
#print axioms seed
end Rec0Rotation.FixedRootCapCandidate
"""

def lean_candidate_audit():
    return """import Candidate

/- Imported full types; original candidate compilation must precede this audit. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Rec0Rotation.FixedRootCapCandidate

example : Rec0Rotation.compactCheck 0 candidateCore = true := witness
example (q : Nat) (hq : 1 ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter 80
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+1)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := seed q hq

#print Rec0Rotation.FixedRootCapCandidate.witness
#print Rec0Rotation.FixedRootCapCandidate.seed
#print axioms Rec0Rotation.FixedRootCapCandidate.witness
#print axioms Rec0Rotation.FixedRootCapCandidate.seed
"""

def validate_preparation(p):
    require(p["schema"] == "p196.n69-root-cap.preparation01.v1" and
            p["status"] == "GENERATED_AWAITING_INDEPENDENT_FILE_READBACK" and
            p["generation_attempt_id"] == FIXED["preparation_artifact"]["generation_attempt_id"] and
            p["solver_attempt_id"] == ATTEMPT, "wrong original preparation")
    require(p["selected_call"] == {"n": 69, "u": 0, "laps": 1,
                                   "selectMassThreeCycle": False}, "wrong prepared case")
    require(p["encoder"] == FIXED["input_pins"]["encoder"] and
            p["encoder_base"] == FIXED["input_pins"]["encoder_base"] and
            p["encoder_inverse"] == FIXED["input_pins"]["encoder_inverse"] and
            p["original_map"] == FIXED["input_pins"]["original_map"],
            "original source bindings changed")
    z = p["generated_instance"]
    require(z["initialHalf"] == FIXED["initialHalf"] and
            z["initialHalf"] == [[2 + 5*i + bit for bit in range(5)] for i in range(35)],
            "initial-half identifiers changed")
    require(len(z["lapHalves"]) == 2 and z["lapHalves"][0] == z["initialHalf"] and
            all(len(half) == 35 and all(len(bits) == 5 and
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
            z["positive_filters"] == FIXED["positive_filters"] ==
                ["fixed_r32_root_center_and_ports"],
            "unexpected positive or mass restriction")
    require(z["checkpoints"] == [0, 80] and len(z["stageMeta"]) == 80 and
            z["initial_half_coefficients"] == 35 and
            z["original_step_widths_period4"] == [68, 68, 69, 69] and
            z["original_source_widths_period4"] == [69, 68, 68, 69] and
            all(stage["t"] == i and stage["width"] == [68, 68, 69, 69][i % 4]
                for i, stage in enumerate(z["stageMeta"])),
            "prepared original-step schedule changed")
    require(z["transition_variables"] == FIXED["transition_variables"] ==
                z["stageMeta"][-1]["variables"] == FIXED["variables"] and
            z["transition_clauses"] == FIXED["transition_clauses"] ==
                z["stageMeta"][-1]["clauses"],
            "original transition dimensions changed")
    require(z["closure_kind"] == "original_fixed_return_after_80_steps" and
            z["hard_final_equality"] is True, "original hard return changed")
    application = []
    def append_original_normalized(clause):
        unique = list(dict.fromkeys(clause))
        if 1 in unique or any(-lit in unique for lit in unique):
            return
        application.append([lit for lit in unique if lit != -1])
    for initial_bits, target_bits in zip(z["initialHalf"], z["lapHalves"][1]):
        for initial, final in zip(initial_bits, target_bits):
            append_original_normalized([-initial, final])
            append_original_normalized([initial, -final])
    require(z["application_clauses"] == application and
            FIXED["original_complete_prefix"]["clauses"] == z["transition_clauses"] + len(application) and
            z["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"],
            "original hard-return suffix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "preparation entry accounting changed")

def validate_root_preparation(preparation):
    z = preparation["generated_instance"]
    rc = z["root_cap_application"]
    spec = FIXED["root_cap_constraints"]
    prior = FIXED["original_complete_prefix"]
    require(rc["schema"] == "p196.compact.n69.root-cap-observations.v1" and
            rc["capWidth"] == spec["cap_width"] == FIXED["cap_width"] == 32 and
            rc["centerRows"] == spec["center_rows"] ==
                [[0, 9, 16, 9, 0], [10, 6, 6, 10], [0, 13, 13, 0], [10, 4, 8, 4, 10]] and
            rc["rootPorts"] == spec["root_ports"] ==
                [[1, 0, 1], [0, 1, 0], [1, 0, 9], [0, 1, 0]],
            "fixed original root specification changed")
    require(rc["observedBeforeOriginalStep"] is True and
            rc["observedBeforeOriginalDigitEdit"] is True and
            rc["hardFinalEquality"] is True and rc["allMass"] is True and
            rc["addedVariables"] == spec["extra_sat_variables"] == 0 and
            rc["addedNodes"] == spec["extra_arithmetic_nodes"] == 0 and
            rc["original_prefix_hashed_before_suffix"] is True,
            "root observation or prefix-only semantics changed")
    require(rc["originalPrefix"] == {"variables": prior["variables"],
                "clauses": prior["clauses"], "nodes": spec["original_prefix_nodes"]} and
            prior["variables"] == FIXED["variables"] == FIXED["transition_variables"] and
            prior["transition_variables"] == FIXED["transition_variables"] and
            prior["transition_clauses"] == FIXED["transition_clauses"] and
            prior["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"] and
            z["original_complete_prefix_variables"] == prior["variables"] and
            z["original_complete_prefix_clauses"] == prior["clauses"] and
            z["original_complete_prefix_pin"] == prior["cnf_pin"] and
            z["original_complete_prefix_header"] == prior["header"] ==
                "p cnf " + str(prior["variables"]) + " " + str(prior["clauses"]) + "\n",
            "complete original transition/hard-return prefix differs")
    observations = rc["observations"]
    require(len(observations) == spec["observation_count"] == 80,
            "missing original pre-step root observations")
    units, clauses = [], []
    counts = {"coefficientBits": 0, "carryBits": 0, "delayBits": 0, "total": 0}
    def signed(lit):
        return type(lit) is int and 1 <= abs(lit) <= FIXED["transition_variables"]
    def append_unit(lit):
        require(signed(lit), "invalid signed original root unit")
        units.append(lit)
        unique = list(dict.fromkeys([lit]))
        if 1 in unique or any(-value in unique for value in unique):
            return
        clauses.append([value for value in unique if value != -1])
    for t, row in enumerate(observations):
        phase = t % 4
        width = [69, 68, 68, 69][phase]
        center, port = spec["center_rows"][phase], spec["root_ports"][phase]
        require(row["t"] == t and row["phase"] == phase and row["sourceWidth"] == width and
                row["cuts"] == [32, width - 32] and len(row["middle"]) == len(center) and
                all(len(bits) == 5 and all(signed(lit) for lit in bits) for bits in row["middle"]),
                "signed pre-step center geometry differs")
        carries = row["normalizationCarries"]
        require(len(carries) == width + 1 and all(signed(lit) for lit in carries) and
                carries[0] == (1 if FIXED["ports"][t][0] else -1) and
                row["carryLiterals"] == [carries[32], carries[width - 32]],
                "actual normalization carry/cut observations differ")
        for i, value in enumerate(center):
            for bit in range(5):
                lit = row["middle"][i][bit]
                append_unit(lit if value & (1 << bit) else -lit)
                counts["coefficientBits"] += 1
        for side in range(2):
            lit = row["carryLiterals"][side]
            append_unit(lit if port[side] else -lit)
            counts["carryBits"] += 1
        delay = row["delay"]
        if phase in (0, 2):
            require(delay["kind"] == "normalized_digit" and
                    delay["index"] == (32 if phase == 0 else width - 32) and
                    len(delay["literals"]) == 4 and all(signed(lit) for lit in delay["literals"]),
                    "pre-edit normalized delay observation differs")
            for bit in range(4):
                lit = delay["literals"][bit]
                append_unit(lit if port[2] & (1 << bit) else -lit)
                counts["delayBits"] += 1
        else:
            require(delay == {"kind": "constant_zero", "index": None, "literals": [], "value": 0} and
                    port[2] == 0, "odd phase constant-zero delay differs")
    initial_row = z["initialHalf"] + list(reversed(z["initialHalf"][:34]))
    require(observations[0]["middle"] == initial_row[32:37],
            "odd initial center does not join original variables")
    counts["total"] = len(units)
    raw = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses).encode("ascii")
    require(counts == rc["rawPinCalls"] == spec["raw_pin_calls"] ==
                {"coefficientBits": 1800, "carryBits": 160, "delayBits": 160, "total": 2120} and
            rc["unitLiterals"] == units and rc["unit_clauses"] == clauses and
            rc["simplifiedSuffixClauses"] == spec["clause_count"] == len(clauses) and
            rc["clause_body_pin"] == spec["clause_body_pin"] == pin_bytes(raw) and
            FIXED["clauses"] == prior["clauses"] + len(clauses),
            "complete original signed root-unit suffix differs")
    return {"signed_pre_step_root_observations": observations, "observation_count": 80,
            "raw_pin_calls": counts, "clause_count": len(clauses), "clause_body_pin": pin_bytes(raw),
            "original_complete_prefix_pin": prior["cnf_pin"], "cap_width": 32,
            "extra_root_variables": 0, "extra_root_nodes": 0,
            "hard_final_equality": True, "all_mass": True}

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(binding["status"] == "QUALIFIED_ORIGINAL_N69_ROOT_CAP_PREPARATION01_ARTIFACT",
            "HELD: new root-cap preparation artifact has not been fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n69-u0-r32-root-cap-inputs-original01",
            "wrong artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n69-rootcap-input01-" + str(binding["run_id"]) + "-attempt-1",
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
    require(type(FIXED["variables"]) is int and FIXED["variables"] >= 176 and
            type(FIXED["clauses"]) is int and FIXED["clauses"] > 0 and
            type(FIXED["literals"]) is int and FIXED["literals"] >= FIXED["clauses"] and
            type(FIXED["transition_variables"]) is int and
            FIXED["transition_variables"] == FIXED["variables"] and
            type(FIXED["transition_clauses"]) is int and
            0 < FIXED["transition_clauses"] <= FIXED["clauses"] and
            isinstance(FIXED["transition_only_cnf_pin"], dict),
            "unbound generated dimensions")
    suffix = FIXED["root_cap_constraints"]
    prior = FIXED["original_complete_prefix"]
    require(type(suffix["clause_count"]) is int and suffix["clause_count"] >= 0 and
            isinstance(suffix["clause_body_pin"], dict) and
            set(suffix["clause_body_pin"]) == {"git_blob", "bytes", "sha256"} and
            type(suffix["clause_body_pin"]["bytes"]) is int and suffix["clause_body_pin"]["bytes"] >= 0 and
            re.fullmatch(r"[0-9a-f]{40}", suffix["clause_body_pin"]["git_blob"]) is not None and
            re.fullmatch(r"[0-9a-f]{64}", suffix["clause_body_pin"]["sha256"]) is not None and
            type(suffix["original_prefix_nodes"]) is int and suffix["original_prefix_nodes"] >= 0 and
            suffix["raw_pin_calls"] ==
                {"coefficientBits": 1800, "carryBits": 160, "delayBits": 160, "total": 2120} and
            type(prior["clauses"]) is int and
            FIXED["transition_clauses"] <= prior["clauses"] <= FIXED["clauses"] and
            prior["variables"] == FIXED["variables"] and
            isinstance(prior["cnf_pin"], dict) and
            set(prior["cnf_pin"]) == {"git_blob", "bytes", "sha256"} and
            type(prior["cnf_pin"]["bytes"]) is int and prior["cnf_pin"]["bytes"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", prior["cnf_pin"]["git_blob"]) is not None and
            re.fullmatch(r"[0-9a-f]{64}", prior["cnf_pin"]["sha256"]) is not None and
            len(FIXED["input_names"]) == 10,
            "unbound exact original prefix/root suffix or ten-member contract")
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
            "new root-cap preparation original did not qualify")
    require(readback["preparation_pin"] == FIXED["input_pins"]["preparation"] and
            readback["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            readback["variables"] == FIXED["variables"] and
            readback["clauses"] == FIXED["clauses"] and
            readback["literals"] == FIXED["literals"] and
            readback["transition_variables"] == FIXED["transition_variables"] and
            readback["transition_clauses"] == FIXED["transition_clauses"] and
            readback["application_clause_count"] ==
                FIXED["original_complete_prefix"]["clauses"] - FIXED["transition_clauses"] and
            readback["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["all_mass"] is True and readback["hard_final_equality"] is True and
            readback["positive_filters"] == FIXED["positive_filters"] and
            readback["checkpoint_count"] == 2 and readback["initial_half_coefficients"] == 35 and
            readback["original_flag_count"] == 80 and
            readback["encoder_calls"] == 1 and readback["solver_calls"] == 0,
            "original input readback binding differs")
    require(readback["original_complete_prefix_pin"] == FIXED["original_complete_prefix"]["cnf_pin"] and
            readback["original_complete_prefix_variables"] == FIXED["original_complete_prefix"]["variables"] and
            readback["original_complete_prefix_clauses"] == FIXED["original_complete_prefix"]["clauses"] and
            readback["original_header_reconstructed"] is True and
            readback["root_clause_count"] == FIXED["root_cap_constraints"]["clause_count"] and
            readback["root_clause_body_pin"] == FIXED["root_cap_constraints"]["clause_body_pin"] and
            readback["root_observation_count"] == 80 and
            readback["raw_pin_calls"] == FIXED["root_cap_constraints"]["raw_pin_calls"] and
            readback["root_suffix_matches"] is True and
            readback["extra_root_variables"] == readback["extra_root_nodes"] == 0,
            "original complete-prefix/root-suffix readback binding differs")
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
        "schema": "p196.n69-root-cap-native-cadical-result.v1",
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
        root_validation = validate_root_preparation(prep)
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
            "transition_only_cnf_pin": FIXED["transition_only_cnf_pin"],
            "root_validation": root_validation,
            "positive_filters": FIXED["positive_filters"],
            "hard_final_equality_required": True,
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
                    "n": 69, "u": 0, "laps": 1, "cap_width": 32,
                    "hard_final_equality_required": True,
                    "selected_mass_filters": [],
                    "positive_filters": FIXED["positive_filters"],
                    "root_cap_constraints": FIXED["root_cap_constraints"],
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
            original_compatible_laps=1,
            original_validated_steps=80,
            original_validated_root_joins=80,
            validated_raw_root_units=2120,
            all_actual_root_constraints_validated=True,
            original_hard_return=True,
            candidate_period=candidate["candidate_period"],
            least_period_claim=False,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            candidate_imported_audit_pin=pin_file(work / "CandidateImportedAudit.lean"),
            hard_final_equality_required=True,
            selected_mass_filters=[],
            positive_filters=FIXED["positive_filters"],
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
