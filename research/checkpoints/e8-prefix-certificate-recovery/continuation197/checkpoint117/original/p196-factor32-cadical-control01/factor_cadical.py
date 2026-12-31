#!/usr/bin/env python3
"""One fresh Factor32 CaDiCaL call, original total-model decoder, three original maps,
and at most one literal certificate renderer. No encoder or Lean invocation.
All generated data and process ceilings require a separate fresh Root binding.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse, hashlib, json, os, re, resource, shutil, signal, stat, subprocess, sys, time, traceback

SPEC = json.loads(r'''{"schema":"p196.local-factor.solver-spec.v1","attempt_id":"r32-u0-t240-terminal12-family-local-factor-cadical-original01","generation_attempt_id":"r32-u0-t240-terminal12-family-local-factor-inputs-original01","configuration":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"},"scope":{"depth":32,"u":0,"period":240,"initial_width":66,"width_schedule":[66,65,65,66],"all_mass_classes":true,"head_filter":null,"lap_distinctness_filter":null,"terminal_family":{"git_blob":"b8d72ecad630187dce7d0ad5412ad4e48847555d","bytes":6612,"sha256":"42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"},"all_240_terminal_bits_retained":true,"all_60_fin16_codes_per_layer":true,"canonical_pruning":false},"sources":{"encoder":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"},"validator":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"},"renderer":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"},"mapChecker":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"suppliers":{"originalEncoder":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"originalMap":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"donorPorts":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"transfer112":{"git_blob":"7fedbfc765179d34d5cfc79f588f02b4148b89b3","bytes":20941,"sha256":"7f18eba3f70d5c8db97215e96b71fdaa58ded36610990ed71702cd05befb2ed2"},"groups113":{"git_blob":"bb53672c1b07626091f6b36a367bc625e2d9e890","bytes":18164,"sha256":"4d2e9b8294504c09f9b7e24ab3174aa6d5a115f050ad05250cf243ac4fb399af"},"recurrence115":{"git_blob":"86be1eab703c065825400a4e743263fec69409c1","bytes":9344,"sha256":"d7f96b1cfff967d9c3dff5680c43349aec1e77f2e8694c518f84856d529d1d3c"},"finiteCycle":{"git_blob":"6d0bc0b84341673c4cecc8a0c10949d0c720fc88","bytes":7751,"sha256":"e1c053381286c89e948fae204cebb89cd584671f914c69366bcdfa002d3dcb8b"},"terminalPorts":{"git_blob":"b8d72ecad630187dce7d0ad5412ad4e48847555d","bytes":6612,"sha256":"42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"},"terminalInner":{"git_blob":"1d8613b45d594a9cb5b038012754b1d46a15867c","bytes":8854,"sha256":"6b9150b7df647353f953db1e8b6d74d603c3f57228d41e7e6847756bfcbc3984"},"compactCheck":{"git_blob":"19dcdb4fb9271027e10d1f5d404f9959a9a091ca","bytes":3095,"sha256":"02803638ee53a5968507190a67f1aee12b700a776ace4a30fb04173c18db1c04"},"originalStep":{"git_blob":"d2c888cec5a9411b836893703f92c9a27cf2b0f2","bytes":4820,"sha256":"ece11bd7ad2b56e7d148554a22bb16d006280de7c55a4e7231d06c7b759964f4"},"originalPort":{"git_blob":"8f3609eb62cc4fafe97bfe652914bc92d337d4fd","bytes":3565,"sha256":"33c236ea7c75c95deb8aed399ca1999705a7c11aa21a404d74d8f650652ff976"}},"static_inputs":{"encoder":{"name":"local_factor_cnf.cjs","pin":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"}},"validator":{"name":"local_factor_validate.py","pin":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"}},"map_checker":{"name":"local_factor_original_map_check.cjs","pin":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"renderer":{"name":"local_factor_certificate.py","pin":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"}},"config":{"name":"CONFIG.json","pin":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"}},"scope":{"name":"SCOPE.json","pin":{"git_blob":"e30d2f8f43db1837599df1e48be3ba0196ab3387","bytes":35125,"sha256":"60885db9047c315c7f08446d67c9f8330f1102eb1354657416a52c5549d6e596"}},"source_author":{"name":"SOURCE_AUTHOR.json","pin":{"git_blob":"f9ea5fed3e5559d71aa4534adbd361d8d4298644","bytes":278211,"sha256":"355553cd4da0479e2d7ed47882057f3cbf3d7e67f3be4d45132aad49f942c27b"}},"contract_template":{"name":"CONTRACT_TEMPLATE.json","pin":{"git_blob":"1f6fde3400213882fb260e638832e5ea57007883","bytes":7638,"sha256":"797344ce72529ab58c96d8b7960be3fcaa34760d8cafab40e63d7f3f350ddd0d"}},"recurrence_receipt":{"name":"RECURRENCE115_RECEIPT.json","pin":{"git_blob":"de2217a96873cdcf8bd6fd8a9851a219d3c508c7","bytes":34976,"sha256":"c4dd2cccd88fbae35e32d37f4d01d54726a9a8ac8b5974c6548d686ac6909bd4"}},"registry":{"name":"REGISTRY115.json","pin":{"git_blob":"7e31a29a329778d193a6198cf2704e63a601f4a6","bytes":13835,"sha256":"59848c8b12bf9e264949071754ba9935413c910d51b2b6847a131d46be41d025"}}},"application_peer":{"git_blob":"ccec14f6e9460a518f75801abde538821eef0ed9","bytes":29965,"sha256":"b5033cb805b230af749b0500ef097bdb26502f2b2f287cfb6cd6357ee7546f6a"},"generation_wrapper_peer":{"git_blob":"bd48c44b2d2244a31c1d3a54b2650719fcfda5a8","bytes":53690,"sha256":"ec52fb3ddd9fc543b6f3c41fd29318f986a277df9ce3ee3b11bd198b916ee51a"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Existing exact tools-only runtime custody; its old grants are consumed and supply no new execution authority."},"calls":{"maximum_solver_calls":1,"maximum_decoder_calls":1,"maximum_map_checker_calls":1,"maximum_original80_map_calls":3,"maximum_renderer_calls":1,"maximum_encoder_calls":0,"maximum_native_proof_calls":0},"runtime_policy":{"same_generation_node_python_bytes":true,"solver_version_probes":0,"lean_version_probes":0,"provider_builds":0,"provider_replays":0},"selected_filters":[],"scope_claim":"Fixed depth32/u0/Time240/full terminal family only; no global exclusion or least-period claim."}''')
INPUT_NAMES = json.loads(r'''{"encoder":"local_factor_cnf.cjs","validator":"local_factor_validate.py","map_checker":"local_factor_original_map_check.cjs","renderer":"local_factor_certificate.py","config":"CONFIG.json","scope":"SCOPE.json","source_author":"SOURCE_AUTHOR.json","contract_template":"CONTRACT_TEMPLATE.json","recurrence_receipt":"RECURRENCE115_RECEIPT.json","registry":"REGISTRY115.json","cnf":"INPUT.cnf","encoding":"ENCODING.json","readback":"READBACK.json","preparation":"PREPARATION.json","data_custody":"DATA_CUSTODY.json","encoder_result":"ENCODER_RESULT.json","generation_result":"GENERATION_RESULT.json","qualified_contract":"QUALIFIED_CONTRACT.json","generation_control":"GENERATION_CONTROL.json","generation_peer":"GENERATION_PEER.json","generation_runtime":"GENERATION_RUNTIME.json","generation_manifest":"GENERATION_OUTPUT_MANIFEST.json","node_binary":"node.original","python_binary":"python.original"}''')
ATTEMPT = SPEC["attempt_id"]
FIXED = None
class InvalidEvidence(ValueError):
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

def child_limits(cpu):
    os.setsid()
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (FIXED["limits"]["as_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (FIXED["limits"]["cpu_seconds"],) * 2)


def valid_pin(p):
    return isinstance(p, dict) and set(p) == {"git_blob", "bytes", "sha256"} and \
        type(p["bytes"]) is int and p["bytes"] >= 0 and \
        isinstance(p["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", p["git_blob"]) is not None and \
        isinstance(p["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", p["sha256"]) is not None

def strict_pin(actual, expected, label):
    require(valid_pin(expected) and actual == expected, "exact identity: " + label)

def bounded_json(path, maximum=8388608):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= maximum,
            "bounded ordinary JSON: " + str(path))
    return load_json(path)

def validate_limits(value, label):
    require(isinstance(value, dict) and set(value) == {"cpus", "as_bytes", "cpu_seconds", "wall_seconds"},
            "HELD: " + label + " limit fields")
    require(value["cpus"] == 1 and value["as_bytes"] == 8589934592,
            "one CPU/eight GiB limits")
    require(type(value["cpu_seconds"]) is int and type(value["wall_seconds"]) is int and
            0 < value["cpu_seconds"] <= value["wall_seconds"], "HELD: actual " + label + " ceiling")

def verify_authority(cfg, auth, descriptor_pin, runner_pin, controls):
    require(cfg["schema"] == "p196.local-factor.solver-descriptor.v1" and
            cfg["status"] == "QUALIFIED_EXACT_FACTOR32_SINGLE_SOLVER", "HELD: descriptor")
    require(cfg["attempt_id"] == ATTEMPT and cfg["fixed"] == SPEC and
            cfg["input_names"] == INPUT_NAMES and cfg["maximum_solver_calls"] == 1,
            "exact source/application descriptor")
    strict_pin(runner_pin, cfg["runner"]["pin"], "runner")
    require(auth["schema"] == "p196.local-factor.solver-entry-authorization.v1" and
            auth["status"] == "AUTHORIZED_SINGLE_FACTOR32_ATTEMPT" and auth["owner"] == "/root" and
            auth["attempt_id"] == ATTEMPT and isinstance(auth["grant_ref"], str) and
            bool(auth["grant_ref"].strip()), "HELD: fresh Root authorization")
    require(auth["descriptor_pin"] == descriptor_pin and auth["runner_pin"] == runner_pin and
            auth["call_limits"] == SPEC["calls"] and auth["input_artifact"] == cfg["input_artifact"] and
            auth["input_pins"] == cfg["input_pins"] and auth["counts"] == cfg["counts"] and
            auth["solver_sha256"] == SPEC["solver"]["manifest_row"]["sha256"],
            "grant exact input/runner/solver/counts")
    require(set(cfg["input_pins"]) == set(INPUT_NAMES) and
            all(valid_pin(p) for p in cfg["input_pins"].values()), "HELD: actual input identities")
    for role, row in SPEC["static_inputs"].items():
        require(cfg["input_pins"][role] == row["pin"], "fixed source input: " + role)
    counts = cfg["counts"]
    require(isinstance(counts, dict) and set(counts) == {"variables", "clauses", "literals", "histogram"} and
            all(type(counts[k]) is int and counts[k] > 0 for k in ("variables", "clauses", "literals")),
            "HELD: measured complete original counts")
    require(isinstance(counts["histogram"], dict) and
            all(re.fullmatch(r"0|[1-9][0-9]*", k) and type(v) is int and v > 0
                for k, v in counts["histogram"].items()) and
            sum(counts["histogram"].values()) == counts["clauses"] and
            sum(int(k) * v for k, v in counts["histogram"].items()) == counts["literals"],
            "exact measured histogram")
    require(set(cfg["process_limits"]) == {"solver", "decode", "maps", "render"},
            "four bounded original process stages")
    for key, value in cfg["process_limits"].items():
        validate_limits(value, key)
    require(auth["process_limits"] == cfg["process_limits"], "grant exact process ceilings")
    require(isinstance(cfg["preparation_parent"], str) and
            re.fullmatch(r"[0-9a-f]{40}", cfg["preparation_parent"]) is not None and
            auth["preparation_parent"] == cfg["preparation_parent"], "HELD: actual parent")
    for role, filename in (("budget_before", "BUDGET_BEFORE.json"), ("reservation", "RESERVATION.json"),
                           ("source_peer", "SOLVER_SOURCE_PEER.json"),
                           ("generation_intake", "GENERATION_INTAKE.json")):
        require(auth[role] == cfg[role], "grant exact " + role)
        strict_pin(pin_file(controls / filename), cfg[role], role)
    budget = bounded_json(controls / "BUDGET_BEFORE.json")
    reservation = bounded_json(controls / "RESERVATION.json")
    require(budget["original_seconds"] == 19800 and budget["reserved_unmeasured_seconds"] == 1281 and
            budget["active_original_reservations"] == [], "original ledger and prior holds")
    require(type(budget["next_remaining_seconds"]) is int and budget["next_remaining_seconds"] > 0 and
            cfg["reserved_seconds"] == auth["reserved_seconds"] == budget["next_remaining_seconds"],
            "actual unchanged remaining allowance")
    ceiling = cfg["workflow_ceiling"]
    require(set(ceiling) == {"main_minutes", "solver_step_minutes", "cleanup_minutes",
                            "timestamp_seconds", "sum_without_queue_gaps", "positive_native_reserve_seconds"},
            "complete workflow ceiling fields")
    require(all(type(ceiling[k]) is int and ceiling[k] > 0 for k in ceiling),
            "HELD: actual workflow ceiling and positive proof reserve")
    require(ceiling["cleanup_minutes"] == 10 and ceiling["timestamp_seconds"] == 1 and
            ceiling["sum_without_queue_gaps"] == 60*(ceiling["main_minutes"]+10)+1 and
            ceiling["main_minutes"] > ceiling["solver_step_minutes"],
            "main plus separate cleanup ceiling")
    stage_walls = sum(v["wall_seconds"] + 10 for v in cfg["process_limits"].values())
    require(60*ceiling["solver_step_minutes"] >= stage_walls + 60,
            "solver step includes all positive processes and reap/headroom")
    require(ceiling["positive_native_reserve_seconds"] >= 3780 and
            ceiling["sum_without_queue_gaps"] + ceiling["positive_native_reserve_seconds"] <=
            cfg["reserved_seconds"], "leave at least 3780 original seconds for positive Lean plus Root-bound pending proof allowance")
    require(auth["workflow_ceiling"] == ceiling, "grant exact workflow budget")
    require(reservation["schema"] == "p196.local-factor.original-solver-reservation.v1" and
            reservation["status"] == "RESERVED_FOR_ONE_ORIGINAL_ATTEMPT" and
            reservation["owner"] == "/root" and reservation["attempt_id"] == ATTEMPT and
            reservation["parent_checkpoint"] == cfg["preparation_parent"] and
            reservation["budget_before"] == cfg["budget_before"] and
            reservation["total_reserved_seconds"] == cfg["reserved_seconds"] and
            reservation["workflow_ceiling"] == ceiling and
            reservation["no_other_native_entries_while_active"] is True and
            reservation["queue_gap_is_unconditionally_bounded"] is False,
            "same original reservation; no budget reset")
    artifact = cfg["input_artifact"]
    require(artifact["status"] == "QUALIFIED_EXACT_FACTOR32_GENERATION_ARTIFACT" and
            artifact["repository"] == "taco-jpg/p196-algorithm" and
            artifact["generation_attempt_id"] == SPEC["generation_attempt_id"] and
            type(artifact["artifact_id"]) is int and artifact["artifact_id"] > 0 and
            type(artifact["run_id"]) is int and artifact["run_id"] > 0 and
            isinstance(artifact["head_sha"], str) and
            re.fullmatch(r"[0-9a-f]{40}", artifact["head_sha"]) is not None and
            artifact["artifact_name"] == "root197-factor32-inputs-"+str(artifact["run_id"])+"-attempt-1",
            "fresh original Factor32 artifact identity")
    require(set(artifact["exact_members"]) == set(INPUT_NAMES.values()), "all selected original roles")
    require(len({r["member"] for r in artifact["exact_members"].values()}) == len(INPUT_NAMES),
            "unique original member selection")
    for role, filename in INPUT_NAMES.items():
        require(artifact["exact_members"][filename]["pin"] == cfg["input_pins"][role],
                "original member role " + role)
    require(cfg["input_transport"]["pin"] == auth["input_transport"] and
            cfg["runtime_bootstrap"]["pin"] == auth["runtime_bootstrap"],
            "same exact data transport and runtime restorer")

def verify_inputs(cfg, inputs, evidence, work):
    staged = {}
    for role, filename in INPUT_NAMES.items():
        staged[role] = stage_exact(inputs / filename, work / "inputs" / filename, cfg["input_pins"][role])
        strict_pin(staged[role], cfg["input_pins"][role], role)
    def inp(role):
        return work / "inputs" / INPUT_NAMES[role]
    prep = bounded_json(inp("preparation"))
    readback = bounded_json(inp("readback"))
    generated = bounded_json(inp("encoder_result"))
    wrapper = bounded_json(inp("generation_result"))
    qualified = bounded_json(inp("qualified_contract"))
    template = bounded_json(inp("contract_template"))
    control = bounded_json(inp("generation_control"))
    config = bounded_json(inp("config"))
    require(prep["schema"] == "p196.local-factor.preparation.v1" and
            prep["status"] == wrapper["status"] == "PREPARED_EXACT_LOCAL_FACTOR_INPUTS_NO_SOLVER" and
            prep["generation_attempt_id"] == SPEC["generation_attempt_id"], "original preparation success")
    require(prep["encoder_calls"] == prep["validator_calls"] == prep["runtime_version_process_calls"] == 1 and
            prep["solver_calls"] == prep["map_calls"] == prep["renderer_calls"] == prep["native_proof_calls"] == 0,
            "one original generation/readback; no prior solver")
    file_pins = {k:staged[k] for k in ("cnf", "encoding", "config")}
    require(prep["input_files"] == readback["files"] == generated["files"] == wrapper["input_files"] == file_pins and
            prep["counts"] == readback["counts"] == generated["counts"] == wrapper["counts"] == cfg["counts"],
            "same immutable measured data and counts")
    require(prep["readback"] == wrapper["readback"] == staged["readback"] and
            prep["original_encoder_result"] == staged["encoder_result"] and
            prep["custody"] == wrapper["custody"] == staged["data_custody"] and
            wrapper["preparation"] == staged["preparation"] and prep["runtime"] == staged["generation_runtime"],
            "original preparation/readback/custody joins")
    require(prep["qualified_contract"] == readback["contract"] == staged["qualified_contract"] and
            prep["control"] == staged["generation_control"] and
            prep["source_peer"] == staged["generation_peer"] and
            prep["source_files"] == SPEC["static_inputs"] and prep["configuration"] == config,
            "actual source/control/configuration joins")
    require(generated["schema"] == "p196.local-factor.generation-result.v1" and
            generated["status"] == "GENERATED_AWAITING_INDEPENDENT_READBACK" and
            generated["attempt_id"] == SPEC["generation_attempt_id"] and
            generated["encoder_calls"] == 1 and generated["solver_calls"] == generated["native_calls"] == 0,
            "original encoder result")
    require(readback["schema"] == "p196.local-factor.readback.v1" and
            readback["status"] == "EXACT_ORIGINAL_STEP_FULL_PROFILE_CNF" and
            readback["attempt_id"] == SPEC["generation_attempt_id"] and
            readback["sourceFiles"] == SPEC["sources"] and readback["sourcePins"] == SPEC["suppliers"] and
            readback["encoder_calls_in_readback"] == readback["solver_calls"] == readback["native_calls"] == 0 and
            readback["contains_empty_clause"] == (cfg["counts"]["histogram"].get("0",0) > 0),
            "original complete independent readback")
    require(qualified["status"] == "QUALIFIED_INPUT_SOURCE" and
            qualified["sources"] == SPEC["sources"] and qualified["suppliers"] == SPEC["suppliers"] and
            qualified["configuration"] == staged["config"] and qualified["scope"] == SPEC["scope"],
            "selected original qualified source contract")
    restored = json.loads(json.dumps(qualified))
    restored["status"] = template["status"]
    for key in ("source_peer", "parent_commit", "input_control"):
        restored["binding"][key] = template["binding"][key]
    require(restored == template, "only four original source-contract qualification leaves")
    require(qualified["binding"]["source_peer"] == staged["generation_peer"] and
            qualified["binding"]["input_control"] == staged["generation_control"] and
            qualified["binding"]["parent_commit"] == control["preparation_parent"] and
            control["source_peer"] == staged["generation_peer"] and
            control["generation_attempt_id"] == SPEC["generation_attempt_id"] and
            control["inputs"] == SPEC["static_inputs"], "exact generation qualification")
    require(config["depth"] == 32 and config["u"] == 0 and config["period"] == 240 and
            config["attempt_id"] == SPEC["generation_attempt_id"], "Factor32 exact selected configuration")
    transport_path = evidence / "INPUT_TRANSPORT.json"
    metadata_path = evidence / "ARTIFACT_METADATA.json"
    transport = bounded_json(transport_path)
    metadata = bounded_json(metadata_path)
    artifact = cfg["input_artifact"]
    require(transport["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
            transport["binding"] == artifact and transport["descriptor_pin"] == pin_file(work / "DESCRIPTOR.json") and
            transport["transport_source_pin"] == cfg["input_transport"]["pin"] and
            transport["extracted_files"] == {INPUT_NAMES[k]:v for k,v in staged.items()} and
            transport["metadata_pin"] == pin_file(metadata_path) and
            transport["source_archive_retained"] is True and
            transport["storage_request_authorization_header"] is False and
            transport["encoder_calls"] == transport["solver_calls"] == 0,
            "original data-only transport")
    require(metadata["id"] == artifact["artifact_id"] and metadata["name"] == artifact["artifact_name"] and
            metadata["expired"] is False and metadata["size_in_bytes"] == artifact["archive_pin"]["bytes"] and
            metadata["digest"] == "sha256:"+artifact["archive_pin"]["sha256"] and
            metadata["workflow_run"]["id"] == artifact["run_id"] and
            metadata["workflow_run"]["head_sha"] == artifact["head_sha"], "original artifact API metadata")
    archive_pin = pin_file(evidence / "input-artifact.zip")
    require(exact_pin(archive_pin, artifact["archive_pin"]) and
            transport["archive_pin"] == archive_pin, "complete retained generation archive")
    for source, filename in ((transport_path,"INPUT_TRANSPORT.json"),(metadata_path,"ARTIFACT_METADATA.json")):
        stage_exact(source, work / filename, pin_file(source))
    stage_exact(inp("readback"), work / "ORIGINAL_INPUT_READBACK.json", staged["readback"])
    save_json(work / "INPUT_VALIDATION.json", {
        "schema":"p196.local-factor.solver-input-custody.v1", "status":"EXACT_IMMUTABLE_ORIGINAL_INPUTS",
        "input_pins":staged,"counts":cfg["counts"],"artifact":artifact,
        "original_input_readback":staged["readback"],"qualified_contract":staged["qualified_contract"],
        "original_generation_preparation":staged["preparation"],"original_archive":archive_pin,
        "sourceFiles":SPEC["sources"],"sourcePins":SPEC["suppliers"],
        "encoder_calls":0,"map_calls":0,"decoder_calls_before_SAT":0,"native_calls":0})
    return staged, inp

def verify_runtime(cfg, inputs, evidence, tools_root, work):
    runtime_path = evidence / "runtime.json"
    runtime = bounded_json(runtime_path)
    require(runtime["schema"] == "p196.local-factor.exact-tool-artifact-restoration.v1" and
            runtime["status"] == "PASSED" and runtime["artifact"]["id"] == SPEC["solver"]["artifact_id"] and
            runtime["artifact"]["run_id"] == SPEC["solver"]["original_run_id"] and
            runtime["tool_builds"] == runtime["provider_compilations"] == runtime["provider_replays"] == 0 and
            runtime["compiler_version_calls"] == runtime["solver_version_calls"] == runtime["native_proof_calls"] == 0 and
            runtime["host_library_substitution"] is False, "exact data-only tools restoration")
    manifest_path = evidence / "runtime-originals" / "runtime_manifest.json"
    strict_pin(pin_file(manifest_path), SPEC["solver"]["manifest"], "original full runtime manifest")
    manifest = bounded_json(manifest_path)
    selected = [r for r in manifest["files"] if r["path"] == SPEC["solver"]["manifest_row"]["path"]]
    require(len(selected) == 1, "one original solver row")
    row = selected[0]
    require(row["type"] == "file" and all(row[k] == SPEC["solver"]["manifest_row"][k]
            for k in ("path","mode","bytes","sha256")), "original solver manifest row")
    tools_root = tools_root.resolve()
    tool_path = tools_root / row["path"]
    require(tool_path.is_file() and not tool_path.is_symlink(), "ordinary original solver")
    solver = tool_path.resolve(strict=True)
    require(solver.is_relative_to(tools_root) and stat.S_IMODE(solver.stat().st_mode) == row["mode"],
            "original solver path/mode")
    solver_pin = pin_file(solver)
    require(solver_pin["sha256"] == row["sha256"] and solver_pin["bytes"] == row["bytes"],
            "original solver bytes")
    generation_runtime = bounded_json(inputs("generation_runtime"))
    python = Path(sys.executable).resolve(strict=True)
    node = work / "runtime" / "node.original"
    node.parent.mkdir(exist_ok=False)
    stage_exact(inputs("node_binary"), node, cfg["input_pins"]["node_binary"])
    node.chmod(0o555)
    runtime_pins = {"solver":solver_pin,"python":pin_file(python),"node":pin_file(node)}
    require(runtime_pins["python"] == generation_runtime["python"]["pin"] ==
            cfg["input_pins"]["python_binary"] and
            runtime_pins["node"] == generation_runtime["node"]["pin"] ==
            cfg["input_pins"]["node_binary"], "same original generation Python/Node executable bytes")
    require(all(p.is_file() and not p.is_symlink() and os.access(p,os.X_OK) for p in (python,node,solver)),
            "ordinary executable identities")
    require(generation_runtime["binary_copies_full_readback"] is True and
            generation_runtime["runtime_downloads"] == generation_runtime["provider_downloads"] ==
            generation_runtime["provider_calls"] == 0, "generation runtime custody")
    stage_exact(runtime_path, work/"RUNTIME_RECEIPT.json", pin_file(runtime_path))
    stage_exact(manifest_path, work/"ORIGINAL_RUNTIME_MANIFEST.json", pin_file(manifest_path))
    save_json(work/"TOOL_CUSTODY.json", {
        "schema":"p196.local-factor.solver-tool-custody.v1","status":"EXACT_ORIGINAL_EXECUTABLES",
        "original_manifest":pin_file(manifest_path),"original_manifest_row":row,
        "runtime_receipt":pin_file(runtime_path),"generation_runtime":cfg["input_pins"]["generation_runtime"],
        "runtime_pins":runtime_pins,"paths":{"solver":str(solver),"python":str(python),"node":str(node)},
        "node_execution_origin":"EXACT_ARCHIVED_GENERATION_BINARY_COPY",
        "node_original_generation_path":generation_runtime["node"]["path"],
        "solver_version_probes":0,"Lean_calls":0,"provider_builds":0,"provider_replays":0})
    return {"solver":solver,"python":python,"node":node}, runtime_pins

def terminal_status(path, returncode):
    statuses = []
    model_lines = 0
    with Path(path).open("r", encoding="ascii", errors="strict") as stream:
        for line in stream:
            words = line.split()
            if not words:
                continue
            if words[0] == "s":
                statuses.append(" ".join(words[1:]))
            elif words[0] == "v":
                model_lines += 1
            else:
                require(words[0] == "c", "unexpected original solver output line")
    if returncode == 20:
        require(statuses == ["UNSATISFIABLE"] and model_lines == 0,
                "exit20 requires one original UNSAT status without model")
        return "UNSAT"
    require(returncode == 10 and statuses == ["SATISFIABLE"] and model_lines > 0,
            "exit10 requires one original SAT status and model stream")
    return "SAT"

def main():
    global FIXED
    parser = argparse.ArgumentParser()
    for name in ("descriptor","authorization","inputs-dir","input-artifact-evidence","tools-root",
                 "runtime-evidence","work-base","control-dir"):
        parser.add_argument("--"+name, required=True)
    args = parser.parse_args()
    base = Path(args.work_base).resolve()
    base.mkdir(parents=True, exist_ok=True)
    work = base / ATTEMPT
    work.mkdir(exist_ok=False)
    (work/"inputs").mkdir()
    result = {"schema":"p196.local-factor.native-cadical-result.v1","attempt_id":ATTEMPT,
        "status":"PRECHECK_STARTED_NO_SOLVER_ENTRY","solver_calls":0,"solver_process_spawned":False,
        "decoder_calls":0,"map_checker_calls":0,"original_map_calls":0,"renderer_calls":0,
        "encoder_calls":0,"native_proof_calls":0,"formal_Lean_acceptance":False,
        "formal_witness_available":False,"formal_exclusion":False,"candidate_status":"ABSENT",
        "started_utc":datetime.now(timezone.utc).isoformat(),"processes":[]}
    save_json(work/"RESULT.json",result)
    proc = None
    try:
        def interrupted(signum, _frame):
            raise InterruptedError("interrupted signal "+str(signum)+"; preserve original evidence")
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        controls = Path(args.control_dir).resolve()
        descriptor_path, authorization_path = Path(args.descriptor).resolve(), Path(args.authorization).resolve()
        cfg, auth = bounded_json(descriptor_path), bounded_json(authorization_path)
        descriptor_pin, authorization_pin = pin_file(descriptor_path), pin_file(authorization_path)
        runner_pin = pin_file(Path(__file__).resolve())
        verify_authority(cfg,auth,descriptor_pin,runner_pin,controls)
        for path,name,p in ((descriptor_path,"DESCRIPTOR.json",descriptor_pin),
                            (authorization_path,"AUTHORIZATION.json",authorization_pin)):
            stage_exact(path,work/name,p)
        for name in ("BUDGET_BEFORE.json","RESERVATION.json","SOLVER_SOURCE_PEER.json","GENERATION_INTAKE.json"):
            stage_exact(controls/name,work/name,pin_file(controls/name))
        staged, inp = verify_inputs(cfg,Path(args.inputs_dir).resolve(),
                                   Path(args.input_artifact_evidence).resolve(),work)
        binaries, binary_pins = verify_runtime(cfg,inp,Path(args.runtime_evidence).resolve(),
                                               Path(args.tools_root).resolve(),work)
        cpus = sorted(os.sched_getaffinity(0))
        require(bool(cpus),"one available CPU")
        cpu = cpus[0]
        result["limits"] = cfg["process_limits"]
        result["input_pins"] = staged
        result["counts"] = cfg["counts"]
        result["descriptor"] = descriptor_pin
        result["authorization"] = authorization_pin
        result["input_artifact"] = cfg["input_artifact"]
        result["budget_before"] = cfg["budget_before"]
        result["reservation"] = cfg["reservation"]
        result["reserved_seconds"] = cfg["reserved_seconds"]

        def stable():
            for key, path in binaries.items():
                strict_pin(pin_file(path),binary_pins[key],"unchanged runtime "+key)
            for role, filename in INPUT_NAMES.items():
                strict_pin(pin_file(work/"inputs"/filename),staged[role],"unchanged input "+role)

        def run_original(name, argv, env, limit_key):
            nonlocal proc
            global FIXED
            require(name in ("SOLVER","DECODE","MAPS","RENDER"),"only four allowed process stages")
            stable()
            selected_limits = cfg["process_limits"][limit_key]
            FIXED = {"limits":selected_limits}
            entry = {"schema":"p196.local-factor.original-process-start.v1","attempt_id":ATTEMPT,
                "stage":name,"status":"ENTRY_RESERVED_OUTCOME_UNKNOWN","entry_time_utc":datetime.now(timezone.utc).isoformat(),
                "descriptor_pin":descriptor_pin,"authorization_pin":authorization_pin,"grant_ref":auth["grant_ref"],
                "runner_pin":runner_pin,"input_pins":staged,"runtime_pins":binary_pins,"argv":argv,
                "cwd":str(work),"environment":env,"limits":selected_limits,"cpu_affinity":[cpu],
                "maximum_stage_calls":1,"retry_policy":"NONE"}
            save_json(work/(name+"_ENTRY_LATCH.json"),entry,exclusive=True)
            if name == "SOLVER":
                save_json(work/"ENTRY_LATCH.json",entry,exclusive=True)
                save_json(work/"START.json",entry,exclusive=True)
                result.update(status="SOLVER_ENTRY_REQUESTED_UNKNOWN",solver_calls=1)
            else:
                result[name.lower()+"_process_calls"] = 1
                if name == "DECODE": result["decoder_calls"] = None
                elif name == "MAPS":
                    result["map_checker_calls"] = None
                    result["original_map_calls"] = None
                else: result["renderer_calls"] = None
            save_json(work/"RESULT.json",result)
            prefix = "solver" if name == "SOLVER" else name.lower()
            stdout_path,stderr_path = work/(prefix+".stdout"),work/(prefix+".stderr")
            started = time.monotonic()
            before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            timed_out = False
            error = None
            proc = None
            try:
                with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
                    try:
                        proc = subprocess.Popen(argv,cwd=str(work),env=env,stdin=subprocess.DEVNULL,
                                                stdout=stdout,stderr=stderr,preexec_fn=lambda:child_limits(cpu))
                        if name == "SOLVER": result["solver_process_spawned"] = True
                        save_json(work/(name+"_PROCESS_ENTERED.json"),dict(entry,pid=proc.pid),exclusive=True)
                        remaining = max(0.0,selected_limits["wall_seconds"]-(time.monotonic()-started))
                        try:
                            proc.wait(timeout=remaining)
                        except subprocess.TimeoutExpired:
                            timed_out = True
                            os.killpg(proc.pid,signal.SIGKILL)
                            proc.wait(timeout=10)
                    finally:
                        if proc is not None and proc.poll() is None:
                            try: os.killpg(proc.pid,signal.SIGKILL)
                            except ProcessLookupError: pass
                            proc.wait(timeout=10)
                        stdout.flush();os.fsync(stdout.fileno())
                        stderr.flush();os.fsync(stderr.fileno())
            except BaseException as exc:
                error = {"type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()}
                raise
            finally:
                after_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
                terminal = {"schema":"p196.local-factor.original-process-terminal.v1","attempt_id":ATTEMPT,
                    "stage":name,"status":"INTERRUPTED_OR_LAUNCH_FAILURE_UNKNOWN" if error else
                        ("TIMEOUT_UNKNOWN" if timed_out else "PROCESS_TERMINATED"),
                    "process_spawned":proc is not None,"exit_code":proc.returncode if proc is not None else None,
                    "wall_seconds":time.monotonic()-started,
                    "cpu_user_seconds":after_usage.ru_utime-before_usage.ru_utime,
                    "cpu_system_seconds":after_usage.ru_stime-before_usage.ru_stime,
                    "maxrss_kib_cumulative_children":after_usage.ru_maxrss,
                    "stdout":pin_file(stdout_path) if stdout_path.exists() else None,
                    "stderr":pin_file(stderr_path) if stderr_path.exists() else None,
                    "original_argv":argv,"original_cwd":str(work),"environment":env,
                    "limits":selected_limits,"entry_latch":pin_file(work/(name+"_ENTRY_LATCH.json")),
                    "error":error,"automatic_retry":False}
                save_json(work/(name+"_TERMINAL.json"),terminal,exclusive=True)
                result["processes"].append({"stage":name,"terminal":pin_file(work/(name+"_TERMINAL.json")),
                                            "exit_code":terminal["exit_code"],"status":terminal["status"]})
                if name == "SOLVER": result["solver_terminal"] = terminal
                save_json(work/"RESULT.json",result)
            stable()
            return terminal

        solver_env = {"LANG":"C","LC_ALL":"C","PATH":"/usr/bin:/bin"}
        terminal = run_original("SOLVER",[str(binaries["solver"]),str(inp("cnf"))],solver_env,"solver")
        if terminal["status"] != "PROCESS_TERMINATED" or terminal["exit_code"] not in (10,20):
            result.update(status="UNKNOWN_NO_EXCLUSION_NO_CANDIDATE",reason="timeout_or_nonterminal_exit")
            return 2
        kind = terminal_status(work/"solver.stdout",terminal["exit_code"])
        result["solver_status"] = kind
        if kind == "UNSAT":
            result.update(status="COMPUTATIONAL_RESTRICTED_UNSAT_UNCERTIFIED_NO_CANDIDATE",
                          restriction_scope=SPEC["scope"],proof_certificate=None,formal_exclusion=False)
            return 0
        positive = {"schema":"p196.local-factor.positive-return.v1","attempt_id":ATTEMPT,
            "solver_calls":1,"returncode":10,"status":"SAT","input_receipt":staged["readback"],
            "cnf":staged["cnf"],"model":pin_file(work/"solver.stdout"),
            "solver_terminal":pin_file(work/"SOLVER_TERMINAL.json"),"authorization":authorization_pin,
            "solver_binary":binary_pins["solver"]}
        positive_pin = save_json(work/"ORIGINAL_POSITIVE_RETURN.json",positive,exclusive=True)
        env = {"PATH":"/usr/bin:/bin","LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TZ":"UTC","UV_THREADPOOL_SIZE":"1"}
        candidate_dir = work/"decoded"
        decoder = [str(binaries["python"]),"-I","-B",str(inp("validator")),"decode",
            "--cnf",str(inp("cnf")),"--encoding",str(inp("encoding")),"--config",str(inp("config")),
            "--contract",str(inp("qualified_contract")),"--encoder-source",str(inp("encoder")),
            "--renderer-source",str(inp("renderer")),"--map-checker-source",str(inp("map_checker")),
            "--receipt",str(inp("readback")),"--positive-return",str(work/"ORIGINAL_POSITIVE_RETURN.json"),
            "--model",str(work/"solver.stdout"),"--solver-attempt",ATTEMPT,"--out",str(candidate_dir)]
        dec = run_original("DECODE",decoder,env,"decode")
        require(dec["status"] == "PROCESS_TERMINATED" and dec["exit_code"] == 0,
                "original independent decoder rejected or interrupted")
        candidate_path, validation_path = candidate_dir/"CANDIDATE.json",candidate_dir/"MODEL_VALIDATION.json"
        validation = bounded_json(validation_path)
        candidate_pin, validation_pin = pin_file(candidate_path),pin_file(validation_path)
        require(validation["schema"] == "p196.local-factor.model-validation.v1" and
                validation["status"] == "TOTAL_MODEL_EVERY_CLAUSE_FULL_LINKS_SCALAR_TRACE_PASS" and
                validation["candidate"] == candidate_pin and validation["contract"] == staged["qualified_contract"] and
                validation["input_receipt"] == staged["readback"] and validation["positive_return"] == positive_pin and
                validation["model"] == positive["model"] and validation["files"] == {k:staged[k] for k in ("cnf","encoding","config")} and
                validation["variables"] == cfg["counts"]["variables"] and
                validation["clauses_checked"] == cfg["counts"]["clauses"] and
                validation["original_steps_checked"] == 7680 and validation["group_codes_checked"] == 1920 and
                validation["scalar_steps_checked"] == 240 and validation["checkpoint_times"] == [0,80,160,240] and
                validation["sourceFiles"] == SPEC["sources"] and
                validation["original_javascript_map_calls"] == validation["solver_calls_in_decoder"] == validation["native_calls"] == 0,
                "complete decoder receipt identities and all original checks")
        result.update(decoder_calls=1,candidate_status="DECODED_PENDING_ORIGINAL_MAP_READBACK",
                      model_validation=validation_pin,candidate=candidate_pin)
        map_path = work/"MAP_READBACK.json"
        maps = run_original("MAPS",[str(binaries["node"]),str(inp("map_checker")),str(candidate_path),
                                    str(validation_path),str(inp("qualified_contract")),str(map_path)],env,"maps")
        require(maps["status"] == "PROCESS_TERMINATED" and maps["exit_code"] == 0,
                "three original maps rejected or interrupted")
        map_readback = bounded_json(map_path)
        require(map_readback["schema"] == "p196.local-factor.original-map-readback.v1" and
                map_readback["status"] == "THREE_ORIGINAL80_MAPS_MATCH" and
                map_readback["candidate"] == candidate_pin and map_readback["model_validation"] == validation_pin and
                map_readback["contract"] == staged["qualified_contract"] and
                map_readback["original_map"] == SPEC["suppliers"]["originalMap"] and
                map_readback["map_checker_source"] == SPEC["sources"]["mapChecker"] and
                map_readback["original_map_calls"] == 3 and len(map_readback["calls"]) == 3 and
                map_readback["solver_calls"] == map_readback["native_calls"] == 0,
                "exact three-call original map receipt")
        result.update(map_checker_calls=1,original_map_calls=3,map_readback=pin_file(map_path),
                      candidate_status="VALIDATED_PENDING_LITERAL_SOURCE")
        render_dir = work/"rendered"
        rend = run_original("RENDER",[str(binaries["python"]),"-I","-B",str(inp("renderer")),
            "--candidate",str(candidate_path),"--validation",str(validation_path),
            "--map-readback",str(map_path),"--contract",str(inp("qualified_contract")),"--out",str(render_dir)],env,"render")
        require(rend["status"] == "PROCESS_TERMINATED" and rend["exit_code"] == 0,
                "original literal renderer rejected or interrupted")
        rendered = bounded_json(render_dir/"RENDERED.json")
        require(rendered["schema"] == "p196.local-factor.literal-certificate.v1" and
                rendered["status"] == "LITERAL_SOURCE_ONLY_NATIVE_PENDING" and
                rendered["module"] == "Root197LocalFactorR32U0Candidate" and
                rendered["inputs"] == {"candidate":candidate_pin,"validation":validation_pin,
                                      "map_readback":pin_file(map_path),"contract":staged["qualified_contract"]} and
                rendered["recurrence_supplier"] == SPEC["suppliers"]["recurrence115"] and
                rendered["all_group_codes"] == 1920 and rendered["all_terminal_bits"] == 240 and
                rendered["renderer_calls"] == 1 and
                rendered["solver_calls"] == rendered["map_calls"] == rendered["native_calls"] == 0,
                "exact literal renderer receipt")
        source_path = render_dir/(rendered["module"]+".lean")
        audit_path = render_dir/(rendered["module"]+"Audit.lean")
        strict_pin(pin_file(source_path),rendered["source"],"original literal certificate")
        strict_pin(pin_file(audit_path),rendered["audit"],"original full imported audit")
        require([x["name"].split(".")[-1] for x in rendered["endpoints"]] ==
                ["arithmetic_certificate","joined","physical","witness","core_data","seed"],
                "six accepted115/FiniteCycle endpoint names")
        strict_pin(pin_file(candidate_path),candidate_pin,"unchanged decoded candidate")
        strict_pin(pin_file(validation_path),validation_pin,"unchanged decoder report")
        strict_pin(pin_file(work/"solver.stdout"),positive["model"],"unchanged original model stream")
        stable()
        result.update(status="SAT_VALIDATED_LOCAL_FACTOR_CANDIDATE_LEAN_PENDING",renderer_calls=1,
            candidate_status="VALIDATED_LITERAL_SOURCE_NATIVE_PENDING",candidate_lean=rendered["source"],
            candidate_imported_audit=rendered["audit"],rendered=pin_file(render_dir/"RENDERED.json"),
            original_compatible_laps=3,original_validated_steps=240,all_state_rows_validated=241,
            all_original_links_validated=7680,all_group_codes_validated=1920,all_terminal_bits_retained=240,
            initial_width=66,width_schedule=[66,65,65,66],lower_period_returns_allowed=True,
            least_period_claim=False,formal_exclusion=False,formal_Lean_acceptance=False)
        return 0
    except BaseException as error:
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid,signal.SIGKILL)
                proc.wait(timeout=10)
            except BaseException as cleanup_error:
                result["child_cleanup_error"] = repr(cleanup_error)
        result.update(status="UNKNOWN_NO_EXCLUSION_NO_CANDIDATE" if result["solver_calls"] else
                      "PRECHECK_BLOCKED_NO_SOLVER_ENTRY",
                      candidate_status="UNRELEASED_OR_ABSENT",
                      error={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()},
                      formal_exclusion=False)
        return 2
    finally:
        result["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            outputs = []
            for path in sorted(work.rglob("*")):
                if path.is_file() and path.name not in ("RESULT.json","OUTPUT_MANIFEST.json") and \
                        not path.name.endswith(".tmp"):
                    require(not path.is_symlink(),"unexpected output symlink")
                    outputs.append({"relative_path":path.relative_to(work).as_posix(),
                                    "original_local_path":str(path),"pin":pin_file(path)})
            result["output_manifest_pin"] = save_json(work/"OUTPUT_MANIFEST.json",{
                "schema":"p196.local-factor.original-solver-output-manifest.v1","attempt_id":ATTEMPT,
                "outputs":outputs,"original_receipt_paths_rewritten":False,"cleanup_performed":False})
        except BaseException as export_error:
            result["output_manifest_error"] = repr(export_error)
            result["status"] = "UNKNOWN_NO_EXCLUSION_NO_CANDIDATE" if result["solver_calls"] else "PRECHECK_BLOCKED_NO_SOLVER_ENTRY"
            result["candidate_status"] = "UNRELEASED_OR_ABSENT"
        save_json(work/"RESULT.json",result)
        print(json.dumps({"attempt_id":ATTEMPT,"status":result["status"],"solver_calls":result["solver_calls"],
                          "result_path":str(work/"RESULT.json"),"result_pin":pin_file(work/"RESULT.json")},
                         sort_keys=True),flush=True)
        if "output_manifest_error" in result:
            return 2

if __name__ == "__main__":
    sys.exit(main())
