#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n64/u0, six laps, all mass classes,
with a selected original Ck=C0 return for1<=k<=6, exact480 pre-step heads,
and the new qualified original artifact.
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

FIXED = json.loads(r'''{"attempt_id":"n64-u0-six-return-exact-head-cadical-original01","n":64,"u":0,"laps":6,"variables":799139,"clauses":2749352,"literals":7337949,"input_pins":{"cnf":{"git_blob":"3a3c9967fa7d98a1deaac265359ca90ca0ed1034","bytes":59731787,"sha256":"acc594f43a4ace4384ba43732220d483bd12c9662b4dce65a9888bcc93089731"},"preparation":{"git_blob":"8ec94af8dc7accf9dbef0e1fc1996ad3031df892","bytes":465213,"sha256":"31be816ad51dfcff1a064580138b24f08c4ee60b2f74d0630ed98cee1f9dd2bb"},"encoder":{"git_blob":"52a0341988df09526950f70919333a2b4f9cf318","bytes":5597,"sha256":"cdce53817437fd7da34cb7643556a595c861fe7c4bbf9a9f85dc58ac265b7b7a"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"d7ca18986e653e7b44d54fec44a0dc2cd9bb0209","bytes":4512,"sha256":"ccf4717c3661f86e33039e2bf85f750d9d9cef05ff1380012c591c045d32ae0e"},"encoder_inverse":{"git_blob":"014d151979de27027b5686a945f9abb407d410e7","bytes":2679,"sha256":"37ef73dc56066d322d20dab6a73ce9f6acaa75f3db81856170d3ed53d145d93a"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"input_readback":{"git_blob":"4e8bb195a6eb52b5c31dab029cab852d0dbb8e18","bytes":2303,"sha256":"7fd85f8b5e40cb2114b0f9b8e279a1619e7f19a4f13930a61f16867b56f09956"},"generation_result":{"git_blob":"81041f06207a3b2a18a68fb5af6a09cf8ad97126","bytes":2783,"sha256":"3975368ab827b155dc5216e77ee8174eb582066d5490af8d4d20eba5440f4c9e"},"cnf_custody":{"git_blob":"39ed7625a714106933d6824dc911864a31e6ed1b","bytes":16483,"sha256":"230b2ce13a0b1e4f2966c0153fac8f65bba1106f5f5360f671d657561c54833a"},"head_metadata":{"git_blob":"a0b6cc7690cab537333b2ba5c83f558e04dac3b3","bytes":21044,"sha256":"95b56380d9b242afa2b8c2bc9b4cd336110c244b53d127a4fbbdd0ad1d1a062c"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_return_choice_heads.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json","head_metadata":"HEAD_CONSTRAINTS.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121],[122,123,124,125,126],[127,128,129,130,131],[132,133,134,135,136],[137,138,139,140,141],[142,143,144,145,146],[147,148,149,150,151],[152,153,154,155,156],[157,158,159,160,161]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":900,"wall_seconds":960},"lean_consumer":{"bytes":4793,"git_blob":"18f617062bf4b5ad52d143fd994a8631e40e5c27","sha256":"2e7ba6175a0e4f255748428bc616de081b3c2f0a8685182057db3011d3c0ed07"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b","n64_six_return_original":"615c960339f6d8e38a780abdd88850808df0df92"},"preparation_artifact":{"status":"QUALIFIED_ORIGINAL_N64_EXACT_HEAD_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n64-u0-six-return-exact-head-inputs-original01","run_id":52824335491,"head_sha":"b04947f0e1073f9e250fde1aef3e6f99508e8222","artifact_id":18271148882,"artifact_name":"p196-root197-n64-head-input01-52824335491-attempt-1","archive_pin":{"bytes":120152484,"sha256":"14ef2e913f84220eaa3f5bb4b2c7ec0abe6ac8b636efb3c767899167830bae82"},"exact_members":{"CNF_CUSTODY.json":{"member":"p196-n64-head-input-generated01/outputs/CNF_CUSTODY.json","pin":{"git_blob":"39ed7625a714106933d6824dc911864a31e6ed1b","bytes":16483,"sha256":"230b2ce13a0b1e4f2966c0153fac8f65bba1106f5f5360f671d657561c54833a"}},"ENCODER_INVERSE.json":{"member":"p196-n64-head-input-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"014d151979de27027b5686a945f9abb407d410e7","bytes":2679,"sha256":"37ef73dc56066d322d20dab6a73ce9f6acaa75f3db81856170d3ed53d145d93a"}},"GENERATION_RESULT.json":{"member":"p196-n64-head-input-generated01/outputs/RESULT.json","pin":{"git_blob":"81041f06207a3b2a18a68fb5af6a09cf8ad97126","bytes":2783,"sha256":"3975368ab827b155dc5216e77ee8174eb582066d5490af8d4d20eba5440f4c9e"}},"INPUT_READBACK.json":{"member":"p196-n64-head-input-generated01/outputs/INPUT_READBACK.json","pin":{"git_blob":"4e8bb195a6eb52b5c31dab029cab852d0dbb8e18","bytes":2303,"sha256":"7fd85f8b5e40cb2114b0f9b8e279a1619e7f19a4f13930a61f16867b56f09956"}},"PORTS.json":{"member":"p196-n64-head-input-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"PREPARATION.json":{"member":"p196-n64-head-input-generated01/outputs/PREPARATION.json","pin":{"git_blob":"8ec94af8dc7accf9dbef0e1fc1996ad3031df892","bytes":465213,"sha256":"31be816ad51dfcff1a064580138b24f08c4ee60b2f74d0630ed98cee1f9dd2bb"}},"encoder_return_choice_heads.js":{"member":"p196-n64-head-input-generated01/inputs/encoder_return_choice_heads.js","pin":{"git_blob":"52a0341988df09526950f70919333a2b4f9cf318","bytes":5597,"sha256":"cdce53817437fd7da34cb7643556a595c861fe7c4bbf9a9f85dc58ac265b7b7a"}},"encoder_original.js":{"member":"p196-n64-head-input-generated01/inputs/encoder_original.js","pin":{"git_blob":"d7ca18986e653e7b44d54fec44a0dc2cd9bb0209","bytes":4512,"sha256":"ccf4717c3661f86e33039e2bf85f750d9d9cef05ff1380012c591c045d32ae0e"}},"instance.cnf":{"member":"p196-n64-head-input-generated01/outputs/instance.cnf","pin":{"git_blob":"3a3c9967fa7d98a1deaac265359ca90ca0ed1034","bytes":59731787,"sha256":"acc594f43a4ace4384ba43732220d483bd12c9662b4dce65a9888bcc93089731"}},"original_compact_map.js":{"member":"p196-n64-head-input-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"HEAD_CONSTRAINTS.json":{"member":"p196-n64-head-input-generated01/inputs/HEAD_CONSTRAINTS.json","pin":{"git_blob":"a0b6cc7690cab537333b2ba5c83f558e04dac3b3","bytes":21044,"sha256":"95b56380d9b242afa2b8c2bc9b4cd336110c244b53d127a4fbbdd0ad1d1a062c"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":{"git_blob":"adf0729d60211be7b5755a60a199762cc0eb105c","bytes":134795,"sha256":"de4b89f9ac99b952cb72640c545eac4bae54073d23125f34e0248f3d2b49d063"}},"preparation_metadata_source":{"pin":{"git_blob":"8ec94af8dc7accf9dbef0e1fc1996ad3031df892","bytes":465213,"sha256":"31be816ad51dfcff1a064580138b24f08c4ee60b2f74d0630ed98cee1f9dd2bb"},"signed_lap_arrays":"generated_instance.lapHalves","clause_histogram":"generated_instance.clause_length_histogram","return_selectors":"generated_instance.returnSelectors","application_clauses":"generated_instance.application_clauses","no_regeneration":true,"signed_head_rows":"generated_instance.head_constraints.observations","allowed_heads":"generated_instance.head_constraints.allowed_heads","head_clauses":"generated_instance.head_constraints.clauses"},"positive_filters":[],"transition_variables":799133,"transition_clauses":2744437,"returnSelectors":[{"k":1,"selector":799134},{"k":2,"selector":799135},{"k":3,"selector":799136},{"k":4,"selector":799137},{"k":5,"selector":799138},{"k":6,"selector":799139}],"transition_only_cnf_pin":{"git_blob":"1a78c260280d4a151ea467183e6dcc2ca6384b42","bytes":59641785,"sha256":"771659d1395cdd77d9b1ea6650ca6660e342c26dfcab384e66e8acbd79ebb707"},"original_complete_prefix":{"variables":799139,"clauses":2746358,"literals":7332075,"cnf_pin":{"git_blob":"38da33b58c715e91723633a068b34cf2fff82991","bytes":59682797,"sha256":"d3e54b9a0eea24ff7bb6a6cd4eef2bab6586b73c49ed0dfef133642f564cd7a1"},"transition_variables":799133,"transition_clauses":2744437,"transition_only_cnf_pin":{"git_blob":"1a78c260280d4a151ea467183e6dcc2ca6384b42","bytes":59641785,"sha256":"771659d1395cdd77d9b1ea6650ca6660e342c26dfcab384e66e8acbd79ebb707"},"returnSelectors":[{"k":1,"selector":799134},{"k":2,"selector":799135},{"k":3,"selector":799136},{"k":4,"selector":799137},{"k":5,"selector":799138},{"k":6,"selector":799139}],"return_selector_clause":[799134,799135,799136,799137,799138,799139],"source_encoder":{"git_blob":"d7ca18986e653e7b44d54fec44a0dc2cd9bb0209","bytes":4512,"sha256":"ccf4717c3661f86e33039e2bf85f750d9d9cef05ff1380012c591c045d32ae0e"},"original_input_readback":{"git_blob":"45c42083c9c187ff839f79f97eecc329ce7dffee","bytes":1454,"sha256":"a0fc252651f88c8c635390e74f499cf950f2a1c3969a101642768d503cbe4280"},"header":"p cnf 799139 2746358\n","custody":"Expected exact original artifact-file identity, reconstructed with its original header before head suffix. No old CNF fetch, reexecution, or new ordinary Git object claim."},"head_constraints":{"metadata":{"git_blob":"a0b6cc7690cab537333b2ba5c83f558e04dac3b3","bytes":21044,"sha256":"95b56380d9b242afa2b8c2bc9b4cd336110c244b53d127a4fbbdd0ad1d1a062c"},"observation_count":480,"coefficient_index":0,"bits_per_coefficient":5,"signed_literals":true,"exception_phases":[25,26,27,45],"retain_all_alternatives":true,"extra_sat_variables":0,"clause_count":2994,"clause_body_pin":{"git_blob":"58e07a7231e8f3a5343761f71cd6388ba3442661","bytes":48990,"sha256":"f5d3ccf277d422eb58d6c16f19c9094a2316a288656209e5e0bca5ce1b760440"}}}''')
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
    observations = z["head_constraints"]["observations"]
    encoded_heads = [decode_half([row["bits"]], model, expected_count=1)[0]
                     for row in observations]
    trace = [step for result in laps for step in result["trace"]]
    require(len(trace) == len(encoded_heads) == 480 and
            all(step["global_step"] == t and step["input"] and
                step["input"][0] == encoded_heads[t] and
                encoded_heads[t] in z["head_constraints"]["allowed_heads"][t % 80]
                for t, step in enumerate(trace)),
            "model/head-specification/original-scalar head mismatch")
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
            "head_specification": FIXED["input_pins"]["head_metadata"],
            "encoded_heads": encoded_heads,
            "actual_heads": [step["input"][0] for step in trace],
            "all480_head_model_joins": True, "all480_allowed_head_sets": True,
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
    require(p["schema"] == "p196.n64-exact-head.preparation01.v1" and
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
            "unexpected mass or selected-branch restriction")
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
            FIXED["original_complete_prefix"]["clauses"] == z["transition_clauses"] + len(application) and
            z["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"],
            "guarded return suffix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "preparation entry accounting changed")

def validate_head_preparation(preparation, specification):
    z = preparation["generated_instance"]
    head = z["head_constraints"]
    prior = FIXED["original_complete_prefix"]
    require(preparation["head_specification"] == head["specification"] ==
                FIXED["input_pins"]["head_metadata"] == FIXED["head_constraints"]["metadata"],
            "exact head specification binding differs")
    require(specification["canonical_source_pin"] == FIXED["input_pins"]["encoder"] and
            head["canonical_heads"] == specification["canonical_heads"] and
            head["allowed_heads"] == specification["allowed_heads"] and
            len(head["canonical_heads"]) == len(head["allowed_heads"]) == 80,
            "exact eighty-phase head specification differs")
    exceptions = FIXED["head_constraints"]["exception_phases"]
    require(exceptions == [25, 26, 27, 45] and
            all(len(allowed) == (2 if t in exceptions else 1) and
                len(set(allowed)) == len(allowed) and
                all(type(v) is int and 0 <= v <= 18 for v in allowed)
                for t, allowed in enumerate(head["allowed_heads"])),
            "head alternatives or coefficient domain changed")
    observations = head["observations"]
    require(len(observations) == FIXED["head_constraints"]["observation_count"] == 480 and
            all(type(row["t"]) is int and row["t"] == t and len(row["bits"]) == 5 and
                all(type(lit) is int and 1 <= abs(lit) <= FIXED["transition_variables"]
                    for lit in row["bits"]) for t, row in enumerate(observations)),
            "invalid signed pre-step head observations")
    require(all(observations[80*j]["bits"] == z["lapHalves"][j][0] for j in range(6)),
            "signed lap/head checkpoint join differs")
    require(prior["variables"] == FIXED["variables"] == 799139 and
            prior["clauses"] == 2746358 and
            prior["transition_variables"] == FIXED["transition_variables"] and
            prior["transition_clauses"] == FIXED["transition_clauses"] and
            prior["returnSelectors"] == FIXED["returnSelectors"] and
            prior["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"],
            "original transition and complete-prefix identities changed")
    require(z["original_complete_prefix_pin"] == prior["cnf_pin"] and
            z["original_complete_prefix_variables"] == prior["variables"] and
            z["original_complete_prefix_clauses"] == prior["clauses"] and
            z["original_complete_prefix_header"] ==
                "p cnf " + str(prior["variables"]) + " " + str(prior["clauses"]) + "\n" and
            head["start"] == {"variables": prior["variables"], "clauses": prior["clauses"]} and
            head["end"] == {"variables": FIXED["variables"], "clauses": FIXED["clauses"]} and
            head["extra_sat_variables"] == FIXED["head_constraints"]["extra_sat_variables"] == 0 and
            head["original_prefix_verified_before_suffix"] is True,
            "original complete prefix or head-only boundary differs")
    clauses = []
    def append_original_normalized(clause):
        unique = list(dict.fromkeys(clause))
        if 1 in unique or any(-lit in unique for lit in unique):
            return
        clauses.append([lit for lit in unique if lit != -1])
    offered = 0
    for row in observations:
        bits = row["bits"]
        allowed = head["allowed_heads"][row["t"] % 80]
        if len(allowed) == 1:
            for bit in range(5):
                offered += 1
                append_original_normalized([bits[bit] if allowed[0] & (1 << bit) else -bits[bit]])
        else:
            for value in range(32):
                if value in allowed:
                    continue
                offered += 1
                append_original_normalized([-lit if value & (1 << bit) else lit
                                            for bit, lit in enumerate(bits)])
    raw = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses).encode("ascii")
    require(offered == head["offered_clause_calls"] == 3000 and
            head["clauses"] == clauses and
            head["clause_count"] == FIXED["head_constraints"]["clause_count"] == len(clauses) and
            head["clause_body_pin"] == FIXED["head_constraints"]["clause_body_pin"] == pin_bytes(raw) and
            FIXED["clauses"] == prior["clauses"] + len(clauses),
            "complete appended head-clause metadata differs")
    return {"metadata": FIXED["input_pins"]["head_metadata"],
            "signed_pre_step_head_observations": observations,
            "allowed_heads": head["allowed_heads"], "observation_count": 480,
            "clause_count": len(clauses), "clause_body_pin": pin_bytes(raw),
            "original_complete_prefix_pin": prior["cnf_pin"],
            "extra_head_variables": 0}

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(binding["status"] == "QUALIFIED_ORIGINAL_N64_EXACT_HEAD_PREPARATION01_ARTIFACT",
            "HELD: new exact-head preparation artifact has not been fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n64-u0-six-return-exact-head-inputs-original01",
            "wrong artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n64-head-input01-" + str(binding["run_id"]) + "-attempt-1",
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
    suffix = FIXED["head_constraints"]
    require(type(suffix["clause_count"]) is int and suffix["clause_count"] >= 0 and
            isinstance(suffix["clause_body_pin"], dict) and
            set(suffix["clause_body_pin"]) == {"git_blob", "bytes", "sha256"} and
            type(suffix["clause_body_pin"]["bytes"]) is int and suffix["clause_body_pin"]["bytes"] >= 0 and
            re.fullmatch(r"[0-9a-f]{40}", suffix["clause_body_pin"]["git_blob"]) is not None and
            re.fullmatch(r"[0-9a-f]{64}", suffix["clause_body_pin"]["sha256"]) is not None and
            suffix["metadata"] == FIXED["input_pins"]["head_metadata"] and
            len(FIXED["input_names"]) == 11,
            "unbound exact head suffix or eleven-member contract")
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
            "new exact-head preparation original did not qualify")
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
                FIXED["original_complete_prefix"]["clauses"] - FIXED["transition_clauses"] and
            readback["transition_only_cnf_pin"] == FIXED["transition_only_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["all_mass"] is True and readback["hard_final_equality"] is False and
            readback["checkpoint_count"] == 7 and readback["original_flag_count"] == 480 and
            readback["encoder_calls"] == 1 and readback["solver_calls"] == 0,
            "original input readback binding differs")
    require(readback["original_complete_prefix_pin"] == FIXED["original_complete_prefix"]["cnf_pin"] and
            readback["original_complete_prefix_variables"] == FIXED["original_complete_prefix"]["variables"] and
            readback["original_complete_prefix_clauses"] == FIXED["original_complete_prefix"]["clauses"] and
            readback["original_header_reconstructed"] is True and
            readback["head_clause_count"] == FIXED["head_constraints"]["clause_count"] and
            readback["head_clause_body_pin"] == FIXED["head_constraints"]["clause_body_pin"] and
            readback["head_observation_count"] == 480 and
            readback["head_specification"] == FIXED["input_pins"]["head_metadata"] and
            readback["head_suffix_matches"] is True and readback["extra_head_variables"] == 0,
            "original complete-prefix/head-suffix readback binding differs")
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
        "schema": "p196.n64-exact-head-native-cadical-result.v1",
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
        head_specification = load_json(inputs / FIXED["input_names"]["head_metadata"])
        head_validation = validate_head_preparation(prep, head_specification)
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
            "head_validation": head_validation,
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
                    "head_constraints": FIXED["head_constraints"],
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
            original_validated_head_joins=480,
            all_allowed_head_sets_validated=True,
            head_specification=FIXED["input_pins"]["head_metadata"],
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
