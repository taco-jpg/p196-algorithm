#!/usr/bin/env python3
"""Exact reviewed historical record-validation helpers; no proof entry point."""
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import stat

HERE = Path(__file__).resolve().parent
HELPER_SHA = "e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4"

def load_helpers():
    path = HERE/"reuse235_runner.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != HELPER_SHA:
        raise ValueError("Exact reviewed helper differs")
    spec = importlib.util.spec_from_file_location("p196_repaired16_helpers",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

helpers = load_helpers()
original = helpers.original
sha, digest, require, pinned = helpers.sha, helpers.digest, helpers.require, helpers.pinned
put, atomic_json, timestamp = helpers.put, helpers.atomic_json, helpers.timestamp
exact_zip_bytes, validate_imports = helpers.exact_zip_bytes, helpers.validate_imports
parse_axioms, ALLOWED_AXIOMS = helpers.parse_axioms, helpers.ALLOWED_AXIOMS
LEAN_SHA, CHECKER_SHA = helpers.LEAN_SHA, helpers.CHECKER_SHA
BUILD_SHA, PARSER_SHA, LIMITS = helpers.BUILD_SHA, helpers.PARSER_SHA, helpers.LIMITS

def history(work, cohort):
    return work/("prior_"+cohort["label"])

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def validate_zip(archive):
    names = archive.namelist()
    require(len(names) == len(set(names)), "Duplicate original artifact member")
    for info in archive.infolist():
        path = PurePosixPath(info.filename)
        require(not path.is_absolute() and ".." not in path.parts
                and not stat.S_ISLNK(info.external_attr >> 16), "Unsafe original artifact member")

def copy_cohort_history(archive, work, cohort):
    directory = history(work, cohort)
    for name, pin in cohort["files"].items():
        put(directory/name, exact_zip_bytes(archive, pin["member"], pin["sha256"]))
    plan = json_pin(directory/"plan.json", cohort["files"]["plan.json"]["sha256"])
    gate = json_pin(directory/"gate_receipt.json", cohort["files"]["gate_receipt.json"]["sha256"])
    require(len(plan["new_targets"]) == len(gate["targets"]) == cohort["new_modules"],
            "Original cohort record count differs")
    for row, record in zip(plan["new_targets"], gate["targets"]):
        require(row["module"] == record["module"], "Original cohort order differs")
        target = directory/"records"/row["module"].replace(".", "_")
        source = exact_zip_bytes(archive, "lean/"+row["target_source_path"], row["source_sha256"])
        require(len(source) == row["source_utf8_bytes"], "Original cohort source size differs")
        put(target/"source.lean", source)
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Attempted original target lacks its receipt")
            continue
        rel = helpers.relative_to_prior(record["builder_receipt"], plan["work"])
        raw = exact_zip_bytes(archive, rel, record["builder_receipt_sha256"])
        put(target/"receipt.json", raw)
        built = json.loads(raw)
        rel = helpers.relative_to_prior(built["source_snapshot"], plan["work"])
        require(exact_zip_bytes(archive, rel, row["source_sha256"]) == source,
                "Original cohort source snapshot differs")
        for step in built["steps"]:
            rel = helpers.relative_to_prior(step["log"], plan["work"])
            put(target/(step["name"]+".log"), exact_zip_bytes(archive, rel, step["log_sha256"]))
        if record["status"] == "PASSED":
            audit = record["imported_endpoint_audit"]
            expected = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            rel = helpers.relative_to_prior(audit["command"][-1], plan["work"])
            put(target/"imported_audit.lean", exact_zip_bytes(archive, rel, digest(expected)))
            rel = helpers.relative_to_prior(audit["log"], plan["work"])
            put(target/"imported_audit.log", exact_zip_bytes(archive, rel, audit["log_sha256"]))
        elif record.get("quarantined_object"):
            old = record["quarantined_object"]
            rel = helpers.relative_to_prior(old["path"], plan["work"])
            put(target/"failed_object_NOT_ACCEPTED.olean", exact_zip_bytes(archive, rel, old["sha256"]))

def validate_record(work, cohort, row, record):
    directory = history(work, cohort)/"records"/row["module"].replace(".", "_")
    source = pinned(directory/"source.lean", row["source_sha256"])
    require(len(source) == row["source_utf8_bytes"], "Retained source size differs")
    if record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
        require("builder_receipt" not in record, "Blocked target has an unexpected attempt")
        return
    built = json_pin(directory/"receipt.json", record["builder_receipt_sha256"])
    require(built["module"] == row["module"] and built["source_unchanged"] is True
            and built["source_sha256"] == row["source_sha256"]
            and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA,
            "Original target source/tool receipt differs")
    for step in built["steps"]:
        pinned(directory/(step["name"]+".log"), step["log_sha256"])
    if record["status"] == "FAILED_NOT_ACCEPTED":
        require(built["passed"] is False, "Original failed target status differs")
        if record.get("quarantined_object"):
            pinned(directory/"failed_object_NOT_ACCEPTED.olean", record["quarantined_object"]["sha256"])
        return
    require(record["status"] == "PASSED" and built["passed"] is True
            and built["axiom_audit_passed"] is True
            and built["olean_sha256"] == record["object_sha256"]
            and [s["name"] for s in built["steps"]] == ["compile", "official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in built["steps"])
            and set(built["axioms"]) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in built["axioms"].values())
            and parse_axioms((directory/"compile.log").read_text(encoding="utf-8")) == built["axioms"],
            "Original accepted source/object/replay/axiom evidence differs")
    audit = record["imported_endpoint_audit"]
    expected = ("import "+row["module"]+"\n"+
        "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
    pinned(directory/"imported_audit.lean", digest(expected))
    observed = parse_axioms(pinned(directory/"imported_audit.log", audit["log_sha256"]).decode())
    require(audit["exit_code"] == 0 and audit["error_class"] is None
            and observed == record["imported_endpoint_axioms"]
            and set(observed) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in observed.values()),
            "Original imported endpoint audit differs")
