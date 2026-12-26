#!/usr/bin/env python3
"""Stage one authentic three-action TARGET_ONLY contract; invoke no proof tool.

prepare performs three metadata GETs and one exact Git-blob GET through the
unchanged supplied reader. validate is offline and read-only. Both return
binding (dict), source/object (staged Path), and receipt (dict). The caller
alone may copy the returned source/object into its exclusive native payload.
"""
import base64
import binascii
import hashlib
import json
import os
import re
import stat
import sys
import tarfile
from pathlib import Path, PurePosixPath

sys.dont_write_bytecode = True
CFG_CANONICAL_SHA256 = "14d6bde8738ae8a1599c6e850144a44767280bf7539baecb3f985743f8ef0495"
MODULE = "P196.Direct196Overflow.AZeroFullHighTrap"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm"
CHUNK = 1024 * 1024
API_NAMES = ("artifact", "run", "job")
ARCHIVE_NAME = "archive.original.tar.gz"
BLOB_NAME = "git-blob-binding.json"
RECEIPT_NAME = "receipt.json"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")


def dump(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False,
                       allow_nan=False) + "\n").encode("utf-8")


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "duplicate JSON key")
        value[key] = item
    return value


def parse_json(raw, limit):
    need(type(raw) is bytes and len(raw) <= limit, "bounded JSON bytes")
    def bad_constant(value):
        raise ValueError("non-finite JSON number: " + value)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                      parse_constant=bad_constant)


def check_config(cfg):
    need(type(cfg) is dict and sha(canonical(cfg)) == CFG_CANONICAL_SHA256,
         "exact reviewed FullHighTrap configuration")
    need(cfg["module"] == MODULE and cfg["verification_scope"] == "TARGET_ONLY" and
         cfg["original_actions"] == 3 and cfg["original_full_type_assertions"] == 1,
         "one original three-action TARGET_ONLY contract")


def regular_file(path, maximum):
    path = Path(path)
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and not path.is_symlink() and
         0 <= info.st_size <= maximum, "bounded regular file: " + str(path))
    return info


def file_hash(path, maximum):
    regular_file(path, maximum)
    digest = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for block in iter(lambda: handle.read(CHUNK), b""):
            digest.update(block)
    return digest.hexdigest()


def pinned_bytes(path, pin):
    info = regular_file(path, pin["bytes"])
    need(info.st_size == pin["bytes"], "exact file size: " + str(path))
    raw = Path(path).read_bytes()
    need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
         "exact file bytes: " + str(path))
    return raw


def protected_helpers(root, cfg, utility, reader=None):
    root = Path(root).resolve(strict=True)
    controls = cfg["protected_helpers"]
    for kind, module in (("reader", reader), ("utility", utility)):
        path = root / controls[kind + "_path"]
        need(file_hash(path, CHUNK) == controls[kind + "_sha256"],
             "unchanged protected " + kind)
        if module is not None:
            need(Path(module.__file__).resolve(strict=True) == path.resolve(strict=True),
                 "supplied module is the pinned " + kind)
    need(callable(utility.audit_axioms) and callable(utility.imports),
         "original utility API")
    if reader is not None:
        need(callable(reader.get), "original authenticated reader API")


def check_runtime(runtime, cfg):
    need(type(runtime) is dict and runtime.get("status") == "passed" and
         runtime.get("compiler_sha256") == cfg["runtime"]["compiler"]["files"]["bin/lean"] and
         runtime.get("checker_sha256") == cfg["runtime"]["checker"]["executable_sha256"],
         "same authenticated compiler and official checker")


def current_dependencies(current_inputs, cfg):
    need(type(current_inputs) is dict and len(current_inputs) == 314 and
         MODULE not in current_inputs, "exact pre-existing 314-input map")
    matched = {}
    for name, pin in cfg["dependencies"].items():
        need(name in current_inputs, "original dependency present: " + name)
        row = current_inputs[name]
        need(row["source_sha256"] == pin["source_sha256"] and
             row["object_sha256"] == pin["object_sha256"] and
             row.get("new_compilation") is False and row.get("new_replay") is False,
             "same original dependency source/object: " + name)
        matched[name] = dict(pin)
    need(len(matched) == 7, "exact original seven-dependency closure")
    return matched


def api_urls(cfg):
    original = cfg["original"]
    return {
        "artifact": API + "/actions/artifacts/" + str(original["artifact_id"]),
        "run": API + "/actions/runs/" + str(original["run_id"]),
        "job": API + "/actions/jobs/" + str(original["job_id"]),
    }


def check_api(records, cfg):
    need(set(records) == set(API_NAMES), "three original API records")
    a, r, j = (records[k] for k in API_NAMES)
    o = cfg["original"]
    need(a["id"] == o["artifact_id"] and a["name"] == o["artifact_name"] and
         a["size_in_bytes"] == o["artifact_bytes"] and
         a["digest"] == "sha256:" + o["artifact_sha256"] and a["expired"] is False and
         a["workflow_run"]["id"] == o["run_id"] and
         a["workflow_run"]["head_sha"] == o["source_commit"] and
         a["workflow_run"]["head_branch"] == o["branch"],
         "exact original Actions artifact metadata")
    need(r["id"] == o["run_id"] and r["head_sha"] == o["source_commit"] and
         r["run_attempt"] == o["attempt"] and r["status"] == "completed" and
         r["conclusion"] == "success" and r["head_branch"] == o["branch"] and
         r["repository"]["full_name"] == cfg["repository"],
         "exact successful original run")
    need(j["id"] == o["job_id"] and j["run_id"] == o["run_id"] and
         j["status"] == "completed" and j["conclusion"] == "success",
         "exact successful original job")


def decode_git_blob(response, cfg):
    pin = cfg["blob"]
    record = parse_json(response, pin["json_max_bytes"])
    need(type(record) is dict and record["encoding"] == "base64" and
         record["sha"] == pin["git_blob"] and record["size"] == pin["bytes"] and
         record["url"] == pin["url"] and type(record["content"]) is str,
         "exact normal Git-blob JSON metadata")
    encoded = record["content"].encode("ascii")
    need(len(encoded) <= pin["wrapped_base64_max_chars"], "bounded encoded Git blob")
    compact = encoded.replace(b"\n", b"").replace(b"\r", b"")
    need(len(compact) == pin["base64_chars"], "exact base64 encoded length")
    try:
        raw = base64.b64decode(compact, validate=True)
    except (binascii.Error, ValueError) as error:
        raise ValueError("invalid Git-blob base64") from error
    need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
         "exact published tar bytes and SHA256")
    git_identity = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    need(git_identity == pin["git_blob"], "exact Git blob object identity")
    binding = {
        "schema": "p196.single-normal-git-blob-acquisition.v1",
        "url": pin["url"], "git_blob": pin["git_blob"],
        "archive_bytes": len(raw), "archive_sha256": sha(raw),
        "response_bytes": len(response), "response_sha256": sha(response),
        "normal_get_requests": 1, "fallback_requests": 0,
    }
    return raw, binding


def check_blob_binding(binding, cfg):
    pin = cfg["blob"]
    need(set(binding) == {
        "schema", "url", "git_blob", "archive_bytes", "archive_sha256",
        "response_bytes", "response_sha256", "normal_get_requests", "fallback_requests"},
        "exact saved Git-blob acquisition fields")
    need(binding["schema"] == "p196.single-normal-git-blob-acquisition.v1" and
         binding["url"] == pin["url"] and binding["git_blob"] == pin["git_blob"] and
         binding["archive_bytes"] == pin["bytes"] and
         binding["archive_sha256"] == pin["sha256"] and
         type(binding["response_bytes"]) is int and
         pin["base64_chars"] <= binding["response_bytes"] <= pin["json_max_bytes"] and
         re.fullmatch(r"[0-9a-f]{64}", binding["response_sha256"]) is not None and
         binding["normal_get_requests"] == 1 and binding["fallback_requests"] == 0,
         "one authenticated fixed Git tar acquisition")


def checked_name(name):
    need(type(name) is str and 0 < len(name) <= 1024 and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None,
         "bounded ASCII member name")
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.as_posix() == name and
         all(part not in ("", ".", "..") for part in name.split("/")),
         "canonical contained member path")
    return path


def member_pin(info, cfg, seen):
    checked_name(info.name)
    need(info.name not in seen, "duplicate tar member")
    need(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and info.isfile() and
         info.linkname == "" and getattr(info, "sparse", None) is None and
         not any(key.startswith("GNU.sparse") for key in info.pax_headers),
         "regular non-link non-sparse tar member")
    pin = (cfg["inventory_pin"] if info.name == "SHA256SUMS.json" else
           cfg["inventory"].get(info.name))
    need(pin is not None and type(info.size) is int and info.size == pin["bytes"],
         "exact declared tar member and size")
    need(len(seen) < cfg["regular_members"], "fixed tar member count")
    return pin


def read_archive(archive, cfg):
    info = regular_file(archive, cfg["blob"]["bytes"])
    need(info.st_size == cfg["blob"]["bytes"] and
         file_hash(archive, cfg["blob"]["bytes"]) == cfg["blob"]["sha256"],
         "same fixed published tar container")
    wanted = set(cfg["selected_members"]) | {"SHA256SUMS.json"}
    expected = set(cfg["inventory"]) | {"SHA256SUMS.json"}
    seen, selected, total = set(), {}, 0
    with tarfile.open(archive, mode="r:gz") as handle:
        for item in handle:
            pin = member_pin(item, cfg, seen)
            seen.add(item.name)
            total += item.size
            need(total <= cfg["total_member_bytes"], "bounded exact tar expansion")
            stream = handle.extractfile(item)
            need(stream is not None, "regular tar member stream")
            remaining = item.size
            digest = hashlib.sha256()
            saved = [] if item.name in wanted else None
            with stream:
                while remaining:
                    block = stream.read(min(CHUNK, remaining))
                    need(type(block) is bytes and 0 < len(block) <= remaining,
                         "complete bounded member stream")
                    remaining -= len(block)
                    digest.update(block)
                    if saved is not None:
                        saved.append(block)
                need(stream.read(1) == b"", "member stream has exact declared length")
            need(digest.hexdigest() == pin["sha256"], "authentic member digest: " + item.name)
            if saved is not None:
                selected[item.name] = b"".join(saved)
    need(seen == expected and len(seen) == cfg["regular_members"] and
         total == cfg["total_member_bytes"], "complete 120 files plus original inventory")
    need(set(selected) == wanted, "only fixed selected evidence retained")
    original_inventory = parse_json(selected["SHA256SUMS.json"], cfg["inventory_pin"]["bytes"])
    need(original_inventory == cfg["inventory"] and
         len(original_inventory) == cfg["inventory_entries"],
         "exact original 120-file SHA256SUMS inventory")
    need(file_hash(archive, cfg["blob"]["bytes"]) == cfg["blob"]["sha256"],
         "fixed container unchanged after member validation")
    return selected


def original_record(data, name, cfg):
    pin = cfg["inventory"][name]
    raw = data[name]
    need(type(raw) is bytes and len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
         "exact selected original record: " + name)
    return parse_json(raw, pin["bytes"])


def check_semantics(data, runtime, current_inputs, cfg, utility):
    check_runtime(runtime, cfg)
    matched = current_dependencies(current_inputs, cfg)
    acceptance = original_record(data, "acceptance-AZeroFullHighTrap.json", cfg)
    need(acceptance == cfg["acceptance"], "exact original individual acceptance")
    need(acceptance["status"] == "passed" and
         acceptance["verification_scope"] == "TARGET_ONLY" and
         acceptance["canonical_accepted_module_key"] is None and
         acceptance["target_lake_trace"] is None and
         acceptance["same_object_preserved"] is True and
         acceptance["accepted_dependency_rebuilds"] == 0 and
         acceptance["accepted_dependency_replays"] == 0,
         "original TARGET_ONLY scope and genuine null identities")
    need(acceptance["module"] == MODULE and
         acceptance["source_commit"] == cfg["original"]["source_commit"] and
         acceptance["run_id"] == str(cfg["original"]["run_id"]) and
         acceptance["attempt"] == "1", "individual acceptance origin")
    source_pin = cfg["inventory"][cfg["selected_source_member"]]
    object_pin = cfg["inventory"][cfg["selected_object_member"]]
    audit_pin = cfg["inventory"][cfg["selected_audit_member"]]
    audit_object_pin = cfg["inventory"][cfg["selected_audit_object_member"]]
    need(acceptance["source"]["sha256"] == source_pin["sha256"] and
         acceptance["source"]["bytes"] == source_pin["bytes"] and
         acceptance["object"] == object_pin and
         acceptance["imported_audit_source"]["sha256"] == audit_pin["sha256"] and
         acceptance["imported_audit_source"]["bytes"] == audit_pin["bytes"] and
         acceptance["audit_object"] == audit_object_pin,
         "same source, original object, full audit and audit object")
    need(acceptance["endpoints"] == cfg["endpoints"] and
         acceptance["observed_axioms"] == cfg["observed_axioms"],
         "same full public assertion and original axiom result")
    need(utility.imports(data[cfg["selected_source_member"]]) == cfg["source_imports"],
         "same two direct imports")

    compiler = original_record(data, "runtime-identity.json", cfg)
    checker = original_record(data, "official-checker-identity.json", cfg)
    need(compiler == cfg["runtime"]["compiler"] and checker == cfg["runtime"]["checker"] and
         acceptance["official_checker"] == checker, "same original runtime identities")
    intake = original_record(data, "selected-dependency-intake.json", cfg)
    expected = cfg["dependency_intake"]
    need(intake["status"] == expected["status"] and
         intake["selected_modules"] == expected["selected_modules"] and
         intake["requested_roots"] == expected["requested_roots"] and
         intake["toolchain_imports"] == expected["toolchain_imports"] and
         intake["accepted_dependency_rebuilds"] == 0 and
         intake["accepted_dependency_replays"] == 0 and
         intake["replay_ledger_written"] is False and
         set(intake["module_bindings"]) == set(cfg["dependencies"]),
         "exact seven-dependency original intake without replay")
    need(acceptance["original_dependency_intake_sha256"] ==
         cfg["inventory"]["selected-dependency-intake.json"]["sha256"],
         "acceptance binds this original dependency intake")
    for name, pin in cfg["dependencies"].items():
        old = intake["module_bindings"][name]
        need(old["source"]["sha256"] == pin["source_sha256"] and
             old["source"]["bytes"] == pin["source_bytes"] and
             old["object"]["sha256"] == pin["object_sha256"] and
             old["object"]["bytes"] == pin["object_bytes"] and
             old["source_recompiled"] is False and old["object_replayed"] is False,
             "original dependency identity and no replay: " + name)
    postcheck = original_record(data, "import-postcheck.json", cfg)
    need(postcheck == cfg["postcheck"] and postcheck["status"] == "passed" and
         postcheck["verification_scope"] == "TARGET_ONLY" and
         postcheck["canonical_active_tree_changed"] is False and
         postcheck["selected_modules"] == expected["selected_modules"],
         "unchanged original dependency postcheck")

    need([row["kind"] for row in cfg["stages"]] ==
         ["compile", "official-replay", "imported-type-audit"],
         "exact three original action kinds")
    receipt_files = {}
    for stage in cfg["stages"]:
        record = original_record(data, stage["receipt"], cfg)
        log_pin = cfg["inventory"][stage["log"]]
        log = data[stage["log"]]
        need(len(log) == log_pin["bytes"] and sha(log) == log_pin["sha256"],
             "exact original action log")
        need(record["status"] == "passed" and type(record["returncode"]) is int and
             record["returncode"] == 0 and
             record["command"] == stage["command"] and
             record["cwd"] == stage["cwd"] and record["lean_path"] == stage["lean_path"] and
             record["wall_seconds_limit"] == stage["wall_seconds_limit"] and
             record["address_space_bytes"] == stage["address_space_bytes"] and
             record["stack_bytes"] == stage["stack_bytes"] and
             record["cpu_affinity"] == stage["cpu_affinity"] and
             type(record["elapsed_seconds"]) in (int, float) and
             0 <= record["elapsed_seconds"] <= stage["wall_seconds_limit"] and
             record["log_bytes"] == log_pin["bytes"] and
             record["log_sha256"] == log_pin["sha256"],
             "successful exact original action: " + stage["kind"])
        receipt_files[stage["receipt"]] = cfg["inventory"][stage["receipt"]]
        receipt_files[stage["log"]] = log_pin
    need(acceptance["actual_stage_receipts"] == receipt_files,
         "individual acceptance binds exactly three receipts and three logs")
    audit_log = data["imported-type-audit-AZeroFullHighTrap.log"].decode("utf-8")
    observed = utility.audit_axioms(audit_log, cfg["endpoints"])
    need(observed == cfg["observed_axioms"], "unchanged original full-type axiom audit")
    raw = cfg["original_provider_row"]
    need(raw["module"] == MODULE and raw["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and
         raw["trace"] is None and raw["replay_key"] is None and raw["report_id"] is None and
         raw["status"] == "ORIGINAL_NATIVE_PASS_CURRENT_TARGET_ONLY_NO_CANONICAL_KEY",
         "retain the complete raw provider row and genuine nulls")
    return matched


def native_binding(cfg):
    stem = MODULE.replace(".", "/")
    raw = json.loads(canonical(cfg["original_provider_row"]))
    return {
        "source": "sources/" + stem + ".lean",
        "object": "lib/" + stem + ".olean",
        "source_sha256": cfg["inventory"][cfg["selected_source_member"]]["sha256"],
        "object_sha256": cfg["inventory"][cfg["selected_object_member"]]["sha256"],
        "imports": list(cfg["source_imports"]),
        "acceptance_source": "original_FullHighTrap_TARGET_ONLY_contract",
        "acceptance_kind": "RAW_OFFICIAL_CHECKER_RECEIPTS",
        "verification_scope": "TARGET_ONLY",
        "original_proof_report_sha256": cfg["inventory"]["acceptance-AZeroFullHighTrap.json"]["sha256"],
        "original_target_receipt_sha256": cfg["inventory"]["acceptance-AZeroFullHighTrap.json"]["sha256"],
        "original_full_type_audit_sha256": cfg["inventory"][cfg["selected_audit_member"]]["sha256"],
        "original_actions": 3, "original_full_type_assertions": 1,
        "original_run_id": cfg["original"]["run_id"],
        "original_job_id": cfg["original"]["job_id"],
        "original_source_commit": cfg["original"]["source_commit"],
        "canonical_accepted_module_key": None, "target_lake_trace": None,
        "trace": None, "replay_key": None, "report_id": None,
        "original_provider_row": raw,
        "new_compilation": False, "new_replay": False,
    }


def expected_stage_files(cfg):
    return ({ARCHIVE_NAME, BLOB_NAME, RECEIPT_NAME} |
            {"api/" + name + ".json" for name in API_NAMES} |
            {"selected/" + name for name in cfg["selected_members"]} |
            {"selected/SHA256SUMS.json"})


def stage_directory(out):
    out = Path(out)
    need(out.is_dir() and not out.is_symlink(), "existing owned output directory")
    return out / "full_high_original"


def check_stage_tree(stage, cfg):
    need(stage.is_dir() and not stage.is_symlink(), "original stage directory")
    files = set()
    for path in stage.rglob("*"):
        info = path.lstat()
        need(not path.is_symlink() and
             (stat.S_ISDIR(info.st_mode) or stat.S_ISREG(info.st_mode)),
             "only regular staged files and directories")
        if stat.S_ISREG(info.st_mode):
            files.add(path.relative_to(stage).as_posix())
    need(files == expected_stage_files(cfg), "exact stage inventory; no payload copies or extra object")


def write_new(stage, relative, raw):
    checked_name(relative)
    need(type(raw) is bytes, "byte-exact stage write")
    target = stage / relative
    parent = stage
    for component in PurePosixPath(relative).parts[:-1]:
        parent = parent / component
        if parent.exists() or parent.is_symlink():
            need(parent.is_dir() and not parent.is_symlink(), "non-symlink stage parents")
        else:
            parent.mkdir(mode=0o700)
    need(target.parent.resolve().is_relative_to(stage.resolve()), "contained stage directory")
    descriptor = os.open(target, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as handle:
        handle.write(raw)
    need(target.read_bytes() == raw, "exact staged write readback")
    target.chmod(0o444)


def saved_receipt(cfg, api_raw, blob_binding, matched):
    members = {name: cfg["inventory"][name] for name in cfg["selected_members"]}
    members["SHA256SUMS.json"] = cfg["inventory_pin"]
    return {
        "schema": "p196.full-high-original-target-only-restoration.v1",
        "status": "EXACT_ORIGINAL_TARGET_ONLY_STAGED_NO_NEW_ACTIONS",
        "module": MODULE, "verification_scope": "TARGET_ONLY",
        "configuration_canonical_sha256": CFG_CANONICAL_SHA256,
        "original": dict(cfg["original"]),
        "original_actions": 3, "original_full_type_assertions": 1,
        "canonical_accepted_module_key": None, "target_lake_trace": None,
        "trace": None, "replay_key": None, "report_id": None,
        "source_recompiled": False, "object_replayed": False,
        "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
        "native_ledger_entries_created": False, "new_proof_acceptance": None,
        "archive": {
            "file": ARCHIVE_NAME, "bytes": cfg["blob"]["bytes"],
            "sha256": cfg["blob"]["sha256"], "git_blob": cfg["blob"]["git_blob"],
            "regular_members": cfg["regular_members"],
            "inventory_entries": cfg["inventory_entries"],
            "inventory_sha256": cfg["inventory_pin"]["sha256"],
            "total_member_bytes": cfg["total_member_bytes"],
        },
        "api_records": {
            name: {"bytes": len(api_raw[name]), "sha256": sha(api_raw[name])}
            for name in API_NAMES
        },
        "git_blob_binding": dict(blob_binding),
        "selected_members": members,
        "original_dependency_matches": matched,
        "binding": native_binding(cfg),
        "provider_review": dict(cfg["provider_review"]),
    }


def result(stage, cfg, receipt):
    return {
        "binding": native_binding(cfg),
        "source": stage / "selected" / cfg["selected_source_member"],
        "object": stage / "selected" / cfg["selected_object_member"],
        "receipt": receipt,
    }


def prepare(root, out, cfg, runtime, current_inputs, reader, utility):
    """Acquire the fixed original tar once, stage selected evidence, copy no payload."""
    check_config(cfg)
    protected_helpers(root, cfg, utility, reader)
    check_runtime(runtime, cfg)
    current_dependencies(current_inputs, cfg)
    stage = stage_directory(out)
    need(not stage.exists() and not stage.is_symlink(), "fresh original-only stage")
    stage.mkdir(mode=0o700)

    urls = api_urls(cfg)
    api_raw, records = {}, {}
    for name in API_NAMES:
        raw = reader.get(urls[name])
        records[name] = parse_json(raw, cfg["api_json_max_bytes"])
        api_raw[name] = raw
    check_api(records, cfg)
    for name in API_NAMES:
        write_new(stage, "api/" + name + ".json", api_raw[name])

    # This is the sole archive request. The Actions ZIP is authenticated only
    # as provenance metadata; it is never acquired and is not substituted here.
    response = reader.get(cfg["blob"]["url"])
    archive_raw, blob_binding = decode_git_blob(response, cfg)
    write_new(stage, ARCHIVE_NAME, archive_raw)
    write_new(stage, BLOB_NAME, dump(blob_binding))
    data = read_archive(stage / ARCHIVE_NAME, cfg)
    matched = check_semantics(data, runtime, current_inputs, cfg, utility)
    for name in sorted(data):
        write_new(stage, "selected/" + name, data[name])
    receipt = saved_receipt(cfg, api_raw, blob_binding, matched)
    write_new(stage, RECEIPT_NAME, dump(receipt))
    return validate(root, out, cfg, runtime, current_inputs, utility)


def validate(root, out, cfg, runtime, current_inputs, utility):
    """Reauthenticate the saved stage offline; write and execute nothing."""
    check_config(cfg)
    protected_helpers(root, cfg, utility)
    check_runtime(runtime, cfg)
    current_dependencies(current_inputs, cfg)
    stage = stage_directory(out)
    check_stage_tree(stage, cfg)
    api_raw, records = {}, {}
    for name in API_NAMES:
        path = stage / "api" / (name + ".json")
        regular_file(path, cfg["api_json_max_bytes"])
        raw = path.read_bytes()
        api_raw[name] = raw
        records[name] = parse_json(raw, cfg["api_json_max_bytes"])
    check_api(records, cfg)
    regular_file(stage / BLOB_NAME, cfg["receipt_max_bytes"])
    blob_binding = parse_json((stage / BLOB_NAME).read_bytes(), cfg["receipt_max_bytes"])
    check_blob_binding(blob_binding, cfg)
    data = read_archive(stage / ARCHIVE_NAME, cfg)
    for name, raw in data.items():
        pin = cfg["inventory_pin"] if name == "SHA256SUMS.json" else cfg["inventory"][name]
        need(pinned_bytes(stage / "selected" / name, pin) == raw,
             "staged selected bytes match the authenticated original tar")
    matched = check_semantics(data, runtime, current_inputs, cfg, utility)
    expected = saved_receipt(cfg, api_raw, blob_binding, matched)
    regular_file(stage / RECEIPT_NAME, cfg["receipt_max_bytes"])
    raw_receipt = (stage / RECEIPT_NAME).read_bytes()
    need(raw_receipt == dump(expected), "unchanged exact original-only restoration receipt")
    return result(stage, cfg, expected)
