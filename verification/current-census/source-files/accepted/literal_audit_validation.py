#!/usr/bin/env python3
"""Bind exact historical literals and four fresh current-source literal audits.

Historical literal-type evidence gives no compiler-policy build/replay credit.
The complete canonical FULL gates must freshly cover all current inputs.
"""
from __future__ import annotations

import datetime
import hashlib
import json
import os
from pathlib import Path
import re

from compiler_policy_transition import PACKAGE, parse, read_file, require

SOURCE_AFTER = {"bytes": 4334612,
                "sha256": "097c57ea0ce00b782475ff83814ab48bbc0b9fafc231cef45bae1e47b440fc89",
                "git_blob": "c5223184a63432e0b0bafdf7665f66cfc30e6ea6"}
INDEPENDENT_ACCEPTANCE = {"bytes": 24951,
                          "sha256": "7d62e0d8fd6e4a9f30127e2a6112e4ad9586da0ef469789405e9635dd7189d37",
                          "git_blob": "2ff70e2c42c8af9c2120aaa532deb612b229850c"}
ROOT_ACCEPTANCE = {"bytes": 66748,
                   "sha256": "027c8ab4bc78f02bb47883880ca680e1c0f6e9af4d7d5945d719cd5ff7634527",
                   "git_blob": "35e24bf63e5fbe05dd99a0378cf8b0fe44757d10"}
ONE_LOW_CONTRACT = {"bytes": 13265,
                    "sha256": "07357985050b688475fca2815fdc469ac28bc3ddceb0d986c6674d161a863088",
                    "git_blob": "531d4d6b207e2fe1d1e22c5e230eda876cf42249"}
PRIOR_CANDIDATE = {"commit": "badc7a32f1e20860b3ca2c35be668d8f91749ce8",
                   "tree": "351689419f45d064a5f1949cdfd8d71e0a2d10e4"}
PRIOR_RUN = "52004372980"
PHASE = "one-low-full-type-audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def bound_data(name, expected):
    path = PACKAGE / "inputs/literal-audits" / name
    observed, raw = read_file(path, 16 * 1024 * 1024, True)
    require(observed == expected, "Pinned literal-audit original differs: " + name)
    return raw


def tuple_matches(source, expected):
    return source == {"mode": expected["mode"], "blob": expected["identity"]["git_blob"],
                      "bytes": expected["identity"]["bytes"],
                      "sha256": expected["identity"]["sha256"]}


def original_native_tuple(value):
    return {"mode": value["mode"], "blob": value["git_blob"],
            "bytes": value["bytes"], "sha256": value["sha256"]}


def retain(directory, name, raw):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    require(directory.is_dir() and not directory.is_symlink(), "Invalid original-audit custody directory")
    path = directory / name
    expected = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    if path.exists() or path.is_symlink():
        require(read_file(path, 16 * 1024 * 1024)[0] == expected,
                "Retained literal-audit original changed")
    else:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        require(read_file(path, 16 * 1024 * 1024)[0] == expected,
                "Retained literal-audit original readback differs")
    return expected


def observed_axioms(raw, endpoints):
    text = raw.decode("utf-8", errors="strict")
    require(not re.search(r"\b(?:warning|error):", text, re.I),
            "Literal audit emitted a warning or error")
    rows = list(AXIOMS.finditer(text))
    require(len(rows) == len(endpoints) and {row.group(1) for row in rows} == set(endpoints),
            "Literal audit omitted, duplicated or added an endpoint")
    result = {}
    for row in rows:
        axioms = [value.strip() for value in (row.group(2) or "").split(",") if value.strip()]
        require(set(axioms) <= ALLOWED, "Literal audit used a nonstandard axiom")
        result[row.group(1)] = axioms
    return result


def passed_phase(value, log_pin, expected_phase, expected_argv, expected_cwd, candidate, run):
    require(value.get("schema_version") == 1 and value.get("status") == "passed"
            and value.get("phase") == expected_phase and value.get("argv_exact") is True
            and value.get("argv") == expected_argv and value.get("cwd") == expected_cwd
            and type(value.get("returncode")) is int and value["returncode"] == 0
            and type(value.get("runner_exit_code")) is int and value["runner_exit_code"] == 0
            and value.get("interruption_signal") is None
            and value.get("timeout_seconds") == 270
            and value.get("run") == run
            and value.get("source", {}).get("commit") == candidate["commit"]
            and value.get("source", {}).get("tree") == candidate["tree"]
            and not value.get("evidence_error") and not value.get("error"),
            "Literal audit does not have complete actual zero command evidence")
    log = value.get("log", {})
    require(log.get("path") == expected_phase + ".log"
            and log.get("bytes") == log_pin["bytes"] and log.get("sha256") == log_pin["sha256"]
            and log.get("stream_bytes") == log_pin["bytes"]
            and log.get("stream_sha256") == log_pin["sha256"]
            and log.get("file_fsync_succeeded") is True and log.get("finalization") == "completed",
            "Literal-audit raw output is not complete and durable")


def before(root, binding, evidence):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    require(not evidence.is_relative_to(root), "Literal evidence must be outside the candidate")
    source_raw = bound_data("prior-source-after.json", SOURCE_AFTER)
    source = parse(source_raw)
    independent_raw = bound_data("independent-acceptance.json", INDEPENDENT_ACCEPTANCE)
    independent = parse(independent_raw)
    root_raw = bound_data("root-acceptance.json", ROOT_ACCEPTANCE)
    accepted = parse(root_raw)
    contract_raw = bound_data("one-low-contract.json", ONE_LOW_CONTRACT)
    contract = parse(contract_raw)
    require(source.get("status") == "changed-native-passed" and source.get("action") == "after"
            and source.get("candidate") == PRIOR_CANDIDATE
            and source.get("run", {}).get("GITHUB_RUN_ID") == PRIOR_RUN
            and source.get("run", {}).get("GITHUB_RUN_ATTEMPT") == "1"
            and source.get("full_union_acceptance") is False,
            "Historical fresh46 source-after identity differs")
    require(independent.get("schema") == "p196.independent-native46.actual-acceptance.v1"
            and independent.get("status") == "PASS_EXACT_NEW_NATIVE_DELTA_ORIGINAL_EVIDENCE"
            and independent.get("source_commit") == PRIOR_CANDIDATE["commit"]
            and independent.get("source_tree") == PRIOR_CANDIDATE["tree"]
            and accepted.get("schema") == "p196.root-fresh46-original-acceptance.v1"
            and accepted.get("status") == "ACCEPTED_EXACT_FRESH46_DELTA_ONLY",
            "Original independent and Root delta acceptances differ")
    current = binding["source"]
    prior_native = source["source"]["native_files"]
    require(all(name in current["native_inputs"] for name in prior_native),
            "A complete historical literal source path is absent from the final source")
    prior_native_changes = [
        {"path": name, "before": original_native_tuple(value),
         "after": current["native_inputs"][name]}
        for name, value in sorted(prior_native.items())
        if current["native_inputs"][name] != original_native_tuple(value)]
    prior_audits = [source["full_type_audit"], *source["additional_full_type_audits"]]
    require(len(prior_audits) == 3, "Exactly three genuine prior literal audits are required")
    originals = {"prior-source-after.json": source_raw,
                 "independent-acceptance.json": independent_raw,
                 "root-acceptance.json": root_raw, "one-low-contract.json": contract_raw}
    audit_rows = []

    for name, audit in zip(("incoming", "twelve", "fourteen"), prior_audits):
        source_spec = audit["source"]
        require(tuple_matches(current["tracked_inventory"].get(source_spec["path"]), source_spec),
                "A prior literal audit body changed; a new literal audit is required")
        phase_raw = bound_data(name + "-phase.json", audit["phase"]["receipt"])
        log_raw = bound_data(name + ".log", audit["phase"]["log"])
        phase = parse(phase_raw)
        require(phase == audit["phase"]["original"]
                and phase["run"]["GITHUB_RUN_ID"] == PRIOR_RUN
                and phase["run"]["GITHUB_RUN_ATTEMPT"] == "1"
                and phase["run"]["GITHUB_SHA"] == source["run"]["GITHUB_SHA"],
                "Historical literal phase/provider correspondence differs")
        passed_phase(phase, audit["phase"]["log"], source_spec["phase"],
                     phase["argv"], phase["cwd"], PRIOR_CANDIDATE, phase["run"])
        axioms = observed_axioms(log_raw, [source_spec["endpoint"]])
        require(set(axioms[source_spec["endpoint"]]) == set(audit["observed_axioms"]),
                "Historical literal axiom observation differs")
        originals[name + "-phase.json"] = phase_raw
        originals[name + ".log"] = log_raw
        audit_rows.append({"source": source_spec, "phase": audit["phase"]["receipt"],
                           "log": audit["phase"]["log"], "observed_axioms": axioms,
                           "reuse_scope": "Historical complete type and dependency evidence only; fresh current execution is mandatory",
                           "new_compiler_policy_replay_credit": 0})
    require(contract.get("schema") == "p196.one-low-two-back-boundary.verification-contract.v1",
            "Pinned OneLow literal contract differs")
    one = contract["literal_full_type_audit"]
    for expected in [contract["source"], contract["registry"], *contract["dependencies"], one]:
        require(tuple_matches(current["tracked_inventory"].get(expected["path"]), expected),
                "OneLow source, dependency, registry or literal audit differs")
    require(one["command"] == ["lake", "env", "lean", "$ROOT/" + one["path"]]
            and one["cwd"] == "$ROOT/lean" and one["full_endpoint_count"] == 6
            and one["argument_counts"] == [17, 10, 9, 15, 12, 23]
            and sum(one["argument_counts"]) == 86
            and len(one["complete_original_types"]) == 6
            and one["anonymous_examples_required"] == 6 and one["axiom_queries_required"] == 6
            and len(one["endpoints"]) == len(set(one["endpoints"])) == 6
            and set(one["allowed_axioms"]) == ALLOWED
            and one["warning_or_error_acceptance"] is False,
            "Complete six-type OneLow literal contract differs")
    preserved = {name: retain(evidence / "literal-audit-originals", name, raw)
                 for name, raw in originals.items()}
    receipt = {
        "schema": "p196.compiler-policy.literal-audits.before.v1",
        "status": "EXACT_HISTORICAL_LITERALS_AND_FOUR_FRESH_AUDIT_SOURCES_BOUND",
        "candidate": {"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]},
        "prior_source_after": SOURCE_AFTER, "root_acceptance": ROOT_ACCEPTANCE,
        "independent_acceptance": INDEPENDENT_ACCEPTANCE,
        "prior_native_tuples_unchanged": len(prior_native) - len(prior_native_changes),
        "prior_native_changes": prior_native_changes,
        "prior_native_source": {"historical_source_after": SOURCE_AFTER,
                                "current_binding_source_sha256": hashlib.sha256(
                                    json.dumps(current, sort_keys=True, separators=(",", ":")).encode()).hexdigest()},
        "prior_literal_audits": audit_rows, "preserved_originals": preserved,
        "new_literal_contract": ONE_LOW_CONTRACT, "new_literal_audit": one,
        "new_literal_phase": PHASE, "new_literal_timeout_seconds": 270,
        "current_native_acceptance": False, "new_compiler_policy_replay_credit": 0,
    }
    raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
    retain(evidence, "literal-audits-before.json", raw)
    return receipt


def fresh_prior_after(root, evidence, provider, candidate, receipt,
                      canonical_finished_at, one_low_started_at):
    """Require all three exact historical full types to run freshly in the current source."""
    require(len(receipt["prior_literal_audits"]) == 3,
            "Exactly three retained full-type audits must be freshly executed")
    previous = datetime.datetime.fromisoformat(canonical_finished_at)
    limit = datetime.datetime.fromisoformat(one_low_started_at)
    rows = []
    for name, audit in zip(("incoming", "twelve", "fourteen"), receipt["prior_literal_audits"]):
        spec = audit["source"]
        phase_name = "fresh-" + name + "-full-type-audit"
        # The reviewed compiler wrapper supplies the sole -j1; preserve every other original flag.
        argv = [token.replace("$ROOT/", str(root) + "/")
                for token in spec["command"] if token != "-j1"]
        phase_pin, phase_raw = read_file(evidence / (phase_name + ".json"), 1024 * 1024, True)
        log_pin, log_raw = read_file(evidence / (phase_name + ".log"), 1024 * 1024, True)
        phase = parse(phase_raw)
        passed_phase(phase, log_pin, phase_name, argv, str(root / "lean"), candidate, provider)
        started = datetime.datetime.fromisoformat(phase["started_at"])
        finished = datetime.datetime.fromisoformat(phase["finished_at"])
        require(previous <= started <= finished <= limit,
                "Fresh literal phases do not follow canonical verification in the exact current order")
        previous = finished
        axioms = observed_axioms(log_raw, [spec["endpoint"]])
        rows.append({"source": spec, "phase": phase_pin, "log": log_pin,
                     "observed_axioms": axioms, "argv": argv,
                     "compiler_thread_option": "sole wrapper -j1; duplicate historical -j1 removed",
                     "source_commit": candidate["commit"], "source_tree": candidate["tree"],
                     "fresh_execution": True, "new_compiler_policy_replay_credit": 0})
    return rows


def after(root, binding, evidence, provider):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    original_before, _ = read_file(evidence / "literal-audits-before.json", 1024 * 1024, True)
    receipt = before(root, binding, evidence)
    require(read_file(evidence / "literal-audits-before.json", 1024 * 1024)[0] == original_before,
            "Literal audit source/evidence changed")
    spec = receipt["new_literal_audit"]
    phase_pin, phase_raw = read_file(evidence / (PHASE + ".json"), 1024 * 1024, True)
    log_pin, log_raw = read_file(evidence / (PHASE + ".log"), 1024 * 1024, True)
    phase = parse(phase_raw)
    expected_argv = ["lake", "env", "lean", str(root / spec["path"])]
    candidate = {"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]}
    passed_phase(phase, log_pin, PHASE, expected_argv, str(root / "lean"), candidate, provider)
    canonical = parse(read_file(evidence / "canonical-verification.json", 1024 * 1024, True)[1])
    require(datetime.datetime.fromisoformat(phase["started_at"]) >=
            datetime.datetime.fromisoformat(canonical["finished_at"]),
            "The new literal audit did not follow the complete canonical phase")
    axioms = observed_axioms(log_raw, spec["endpoints"])
    fresh_prior = fresh_prior_after(root, evidence, provider, candidate, receipt,
                                    canonical["finished_at"], phase["started_at"])
    return {
        "schema": "p196.compiler-policy.literal-audits.after.v1",
        "status": "FOUR_FRESH_LITERAL_AUDITS_PASSED_WITH_EXACT_HISTORICAL_ORIGINALS",
        "source_before": original_before, "prior_literal_audits": receipt["prior_literal_audits"],
        "fresh_prior_literal_audits": fresh_prior,
        "prior_native_changes": receipt["prior_native_changes"],
        "preserved_originals": receipt["preserved_originals"],
        "new_literal_contract": ONE_LOW_CONTRACT, "new_literal_audit": spec,
        "actual_new_phase": phase_pin, "actual_new_log": log_pin,
        "observed_axioms": axioms, "complete_type_argument_count": 86,
        "new_compiler_policy_replay_credit": 0,
        "scope": "Literal statement obligations only; full-current build/replay/axioms remain separate",
    }
