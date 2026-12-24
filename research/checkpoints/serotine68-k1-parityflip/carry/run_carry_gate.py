#!/usr/bin/env python3
"""Finite, serialized K1 carry gate; activation is owned by the root agent."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import zipfile

BASE = "a820aaed07e4bd31dfc903f1cc07e55c4c4ee275"
CHECKPOINT = "research/checkpoints/serotine68-k1-parityflip"
CARRY = CHECKPOINT + "/carry"
PROJECT = "K1SteadyComplement"
HELPER_SHA = "e6e08d105cdba4de54ee568013a282907296bddfd4beb8957789e7bf46dc5d2a"
CENTRE_HELPER_SHA = "2ef40f66fbc1eb7647a1b89c8ab2085386ab498d6c74563dd0da798f8c76b38e"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
SUPPORT_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
MANIFEST_SHA = "5bc69e45cef3f9b9874783198b155e536ef26b910a8f0c23e140078a6ccd3fdd"
ORIGINAL_SELECTION_SHA = "24156ed382243bcae6b89f0e62dcc2c8cb5305fde711a1c62ae60a4df74e07ad"
ORIGINAL_REPORT_SHA = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
REGISTRY_SHA = "8d26806206d8c01b22571c8582398ce3b1630d71ca887527bcf01f6654fa6c62"
CORE_ZIP_SHA = "42f7cbe4097edef9a8430179164011ffe1d136747b49208fd1a4eae91ff0b1c1"
CORE_ZIP_BYTES = 1762638
CORE_RECOVERY_SHA = "e2eef5c08bc6e132b7bcb9140e87c2c28a0b49541e89cc2558e99d5d6e673da0"
CORE_RUN_SHA = "22fba357cf465b788b04d26e6bacbaf126d04ad6431f1348969f7c056b7a95ba"
CORE_CANONICAL_SHA = "003c53473452f83f1baccfdb9ea926c70bc195edddb513ababccbf22bb344b88"
DEPENDENCY_ZIP_SHA = "315fef7cd43e90ca984cdab3358ca7e6ddb177d1fe5ed43f28533a646516f044"
DEPENDENCY_ZIP_BYTES = 9653252
DEPENDENCY_SELECTION_SHA = "04ae45dc33ac500c98e0f46af2e81a20f547faae62a4ba3783231202ee54c6b4"
PEER57_ARTIFACT_SHA = "ef8fa03dfdec0ac6d47d28b34b6e81575d6d816b34a6ae95586f08de54ce8bdc"
PEER17_ARTIFACT_SHA = "73d9c459edfeeadc4026b168752ceab4b3977fd04ae4a963a64b8ee6fa201195"
PROGRESS = "lean/.lake/serotine68-carry-prerequisites"
CHECKER_BINARY_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
NEW = ["P196.K1Finite.PeriodicComplementCarries", "P196.K1Finite.StoredComplementCarries"]
CORE = ["P196.K1Finite." + name for name in (
    "K1Twist", "ParityFlipReduction", "ParityFlipScan", "ParityFlipClassification",
    "ParityFlipRows", "CentreDisplacement")]
SOURCE_SHA = {
    NEW[0]: "014db90887404bee201f6cb09ce28fecafc216ccaf52f85adc32823cd76071a1",
    NEW[1]: "cb9ce728fe55069d9957cccea04198ffd3965a604619e08abcc6558108d13c30",
}
AUDITS = {
    NEW[0]: ("AuditPeriodicComplementCarries.lean", "7493819bed0874633d61270dcc5de24a36493f72829aadf5164e1a52943adf47", 9),
    NEW[1]: ("AuditStoredComplementCarries.lean", "5d1cb4c7d322003967a11217f139aa83d462388a90430c70f435aed38b5fef33", 10),
}
ENDPOINTS = {
    NEW[0]: ["K1Twist." + n for n in (
        "decimal_threshold_eq_quotient", "shifted_complementary_left_fields", "twoPassCarry_bit",
        "twoPassCarry_threshold_step", "twoPassCarry_cycle", "twoPassCarry_eq_left",
        "periodic_left_nat_mod", "twoPassCarry_complement_of_pointwise")],
    NEW[1]: ["K1Twist." + n for n in (
        "rec0_row_reset", "rec1_row_reset", "rec2_row_reset", "p12m9_row_reset",
        "rec0_even_advance_preserves_overflow", "rec1_even_advance_preserves_overflow",
        "rec0_centre_steadyComplement_all_d_iff", "rec1_centre_steadyComplement_all_d_iff",
        "rec2_no_centre_steadyComplement_all_d", "p12m9_no_centre_steadyComplement_all_d")],
}
FACETS = (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".c", ".c.hash")
STAGES = ["01_rules", "02_accepted_freshness", "03_prerequisite_reconstruction",
          "04_all_dependency_freshness", "05_build_new", "05a_periodic_strict", "05b_stored_strict", "06_canonical",
          "07_periodic_types", "08_stored_types"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_frozen(path, pin, name):
    require(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == pin,
            "Frozen helper changed: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def controls(repo):
    gate = load_frozen(repo / CHECKPOINT / "run_gate.py", HELPER_SHA, "carry_original_controls")
    centre = load_frozen(repo / CHECKPOINT / "centre_run_gate.py", CENTRE_HELPER_SHA, "carry_centre_controls")
    require(gate.LIMIT == 1200 and gate.AS_LIMIT == 8 * 1024**3, "Native limits differ")
    return gate, centre


def read_json(path, gate, pin=None, maximum=16 << 20):
    raw = gate.checked_read(path, maximum)
    require(pin is None or sha(raw) == pin, "Pinned JSON differs: " + str(path))
    return json.loads(raw)


def source_manifest(repo, gate):
    data = read_json(repo / CARRY / "source_manifest.json", gate, MANIFEST_SHA)
    order = data["topological_order"]
    rows = {row["module"]: row for row in data["modules"]}
    require(data["roots"] == NEW and data["p196_count"] == len(order) == len(rows) == 51
            and set(order) == set(rows) and set(CORE + NEW) <= set(rows), "Wrong source closure")
    visited = set()
    for module in order:
        row = rows[module]
        require(row["path"] == "lean/" + module.replace(".", "/") + ".lean", "Wrong source path")
        require({m for m in row["imports"] if m.startswith("P196.")} <= visited,
                "Not a closed topological ordering: " + module)
        visited.add(module)
    return order, rows


def source_hashes(repo, rows, gate):
    result = {}
    for module, pin in rows.items():
        raw = gate.checked_read(repo / pin["path"])
        require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Source pin differs: " + module)
        result[module] = sha(raw)
    return result


def facet_path(repo, module, suffix):
    directory = "lean/.lake/build/ir" if suffix in (".c", ".c.hash") else "lean/.lake/build/lib/lean"
    return repo / directory / (module.replace(".", "/") + suffix)


def facets(repo, modules, gate):
    result = {}
    for module in modules:
        result[module] = {}
        for suffix in FACETS:
            path = facet_path(repo, module, suffix)
            if path.is_file():
                raw = gate.checked_read(path)
                result[module][suffix] = {"sha256": sha(raw), "bytes": len(raw)}
    return result


def unchanged(before, after):
    for module, items in before.items():
        for suffix, pin in items.items():
            require(after.get(module, {}).get(suffix) == pin,
                    "Retained accepted facet changed: " + module + suffix)


def safe_member(name):
    return isinstance(name, str) and name and not name.startswith("/") and ".." not in Path(name).parts and "\\" not in name


def read_zip(path, gate, pin, maximum=128 << 20):
    raw = gate.checked_read(path, maximum)
    require(sha(raw) == pin, "Actual artifact differs: " + str(path))
    members = {}
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(len({i.filename for i in infos}) == len(infos), "Duplicate artifact members")
        require(sum(i.file_size for i in infos) <= 512 << 20, "Oversized artifact expansion")
        for item in infos:
            require(safe_member(item.filename) and item.file_size <= 64 << 20, "Invalid artifact member")
            if not item.is_dir():
                members[item.filename] = archive.read(item)
    return raw, members


def assemble(repo, manifest_path, output, gate, expected_hash, expected_size):
    manifest = read_json(repo / manifest_path, gate)
    require(manifest["archive_sha256"] == expected_hash and manifest["archive_bytes"] == expected_size,
            "Wrong permanent artifact manifest")
    require(0 < len(manifest["parts"]) <= 64, "Invalid part count")
    seen = set()
    with output.open("wb") as stream:
        for part in manifest["parts"]:
            name = part["path"]
            require(safe_member(name) and name.startswith(CHECKPOINT + "/") and name not in seen,
                    "Invalid artifact part")
            seen.add(name)
            raw = gate.checked_read(repo / name, 1 << 20)
            require(len(raw) == part["bytes"] and sha(raw) == part["sha256"], "Part binding differs")
            stream.write(raw)
    require(output.stat().st_size == expected_size, "Assembled artifact size differs")
    return read_zip(output, gate, expected_hash)[1]


def preflight(repo, receipt, gate):
    require(gate.git_bytes(repo, "rev-parse", BASE + "^{commit}").decode().strip() == BASE,
            "Exact accepted source baseline is unavailable")
    receipt["source_commit"] = gate.git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    protected = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain", "lean/lakefile.toml",
                 "lean/registry.json", ".github/workflows/verify.yml", "lean/registry.d/K1ParityFlip.json",
                 "lean/registry.d/K1CentreAlignment.json"]
    for relative in protected:
        require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                "Accepted canonical input changed: " + relative)
    for relative in ("lean/lakefile.lean", "lean/lake-manifest.json"):
        listed = gate.git_bytes(repo, "ls-tree", "--name-only", BASE, "--", relative).strip()
        require((repo / relative).is_file() == bool(listed), "Optional canonical input changed")
        if listed:
            require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                    "Optional canonical input content changed")
    require(sha(gate.checked_read(repo / "tools/verify.py")) == VERIFY_SHA
            and sha(gate.checked_read(repo / "tools/lean_source.py")) == SUPPORT_SHA
            and (repo / "lean/lean-toolchain").read_text().strip() == gate.TOOLCHAIN,
            "Canonical verifier, support or toolchain differs")
    for directory, expected in (("lean/P196", {"lean/" + m.replace(".", "/") + ".lean" for m in NEW}),
                                ("lean/registry.d", {"lean/registry.d/" + PROJECT + ".json"})):
        changed = set(gate.git_bytes(repo, "diff", "--name-only", "--no-renames", BASE, "--", directory).decode().splitlines())
        untracked = set(gate.git_bytes(repo, "ls-files", "--others", "--exclude-standard", "--", directory).decode().splitlines())
        require(changed | untracked == expected, "Unexpected active changed-input scope: " + directory)
    order, rows = source_manifest(repo, gate)
    receipt["source_sha256"] = source_hashes(repo, rows, gate)
    require(all(receipt["source_sha256"][m] == SOURCE_SHA[m] for m in NEW), "New source changed")
    registry = read_json(repo / ("lean/registry.d/" + PROJECT + ".json"), gate, REGISTRY_SHA)
    require(registry == {PROJECT: {"modules": NEW, "roots": NEW,
                                   "endpoints": [e for m in NEW for e in ENDPOINTS[m]]}}, "Wrong eighteen-endpoint scope")
    sys.path.insert(0, str(repo / "tools"))
    import lean_source
    for module, row in rows.items():
        source = gate.checked_read(repo / row["path"]).decode()
        require(list(lean_source.imports(source)) == row["imports"], "Direct imports changed: " + module)
    for path in (repo / "lean/P196").rglob("*.lean"):
        module = str(path.relative_to(repo / "lean"))[:-5].replace("/", ".")
        if module not in NEW:
            require(not (set(lean_source.imports(gate.checked_read(path).decode())) & set(NEW)),
                    "Existing reverse importer widens canonical scope: " + module)
    for module, (name, pin, example_count) in AUDITS.items():
        raw = gate.checked_read(repo / CARRY / name)
        require(sha(raw) == pin, "Explicit type contract changed: " + name)
        stripped = lean_source.strip(raw.decode())
        require(not list(lean_source.banned_matches(stripped)) and not list(lean_source.meta_matches(stripped)),
                "Forbidden imported-audit construct")
        require(list(lean_source.imports(stripped)) == [module]
                and re.findall(r"^\s*#print\s+axioms\s+(\S+)", stripped, re.M) == ENDPOINTS[module]
                and len(re.findall(r"^\s*example\b", stripped, re.M)) == example_count,
                "Explicit contracts changed")
        source = lean_source.strip(gate.checked_read(repo / rows[module]["path"]).decode())
        require(re.findall(r"^\s*#print\s+axioms\s+(\S+)", source, re.M) == ENDPOINTS[module],
                "New endpoint list changed")
    receipt["audit_sha256"] = {name: pin for name, pin, _ in AUDITS.values()}
    receipt["registry_fragment_sha256"] = REGISTRY_SHA
    return order, rows


def original_acceptance(repo, rows, gate, members):
    selected = read_json(repo / CARRY / "original_dependency_acceptance.json", gate, ORIGINAL_SELECTION_SHA)
    raw = members["provenance/original_92af_verification.json"]
    require(sha(raw) == ORIGINAL_REPORT_SHA == selected["report_sha256"], "Actual original report differs")
    report = json.loads(raw)
    require(report["status"] == "passed" and not report["errors"]
            and report["source_commit"] == selected["original_commit"]
            and report["toolchain"] == gate.TOOLCHAIN and report["compiler_version"] == gate.COMPILER_VERSION
            and report["verification_script_sha256"] == VERIFY_SHA
            and report["verification_support_sha256"] == {"lean_source.py": SUPPORT_SHA},
            "Original acceptance contract differs")
    keys = report["phases"]["kernel_replay"]["accepted_module_keys"]
    known = {}
    for row in selected["old_modules"]:
        module = row["module"]
        require(row["source_sha256"] == rows[module]["sha256"] == report["source_modules_sha256"][module]
                and row["accepted_key"] == keys[module], "Historical source/key binding differs")
        known[module] = {row["accepted_key"]: {"kind": "original-official-acceptance", "run": selected["run_id"],
                                             "report_sha256": ORIGINAL_REPORT_SHA}}
    require(set(known) == set(rows) - set(NEW) - set(CORE[1:]), "Wrong historical dependency scope")
    return known


def restore_file(repo, relative, raw, gate):
    require(safe_member(relative), "Unsafe restoration path")
    path = repo / relative
    if path.exists():
        require(gate.checked_read(path) == raw, "Existing retained product differs: " + relative)
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)


def core_intake(repo, output, receipt, gate, centre, rows):
    members = assemble(repo, CHECKPOINT + "/accepted/products/PARTS.json", output / "accepted-core.zip",
                       gate, CORE_ZIP_SHA, CORE_ZIP_BYTES)
    for name, pin in (("recovery.json", CORE_RECOVERY_SHA), ("original/run.json", CORE_RUN_SHA),
                      ("original/canonical.json", CORE_CANONICAL_SHA)):
        require(sha(members[name]) == pin, "Actual core acceptance receipt differs")
    recovery, old, canonical = (json.loads(members[name]) for name in
                                ("recovery.json", "original/run.json", "original/canonical.json"))
    require(recovery["status"] == old["status"] == canonical["status"] == "passed"
            and recovery["original_run"] == 51660873981 and recovery["original_source_commit"] == old["source_commit"] == BASE
            and recovery["new_lean_builds"] == recovery["new_kernel_replays"] == 0
            and old["checker_source_commit"] == gate.CHECKER_COMMIT, "Invalid six-module acceptance chain")
    keys = dict(old["dependency_acceptance"]["accepted_module_keys"])
    keys.update(canonical["phases"]["kernel_replay"]["accepted_module_keys"])
    require(keys == recovery["accepted_module_keys"] and set(keys) == set(CORE), "Wrong accepted core scope")
    allowed = {str(facet_path(repo, m, ext).relative_to(repo)) for m in CORE for ext in FACETS}
    count = 0
    for relative, pin in recovery["files"].items():
        raw = members[pin["artifact_path"]]
        require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Core product binding differs")
        if relative.startswith("lean/.lake/build/"):
            require(relative in allowed, "Unexpected native core artifact")
            restore_file(repo, relative, raw, gate)
            count += 1
        elif relative != "lean/.lake/kernel-replay-ok.json":
            require(gate.checked_read(repo / relative) == raw, "Accepted source/config differs: " + relative)
    require(count == 42 and all(set(v) == set(FACETS) for v in facets(repo, CORE, gate).values()), "Incomplete six-module products")
    require(all(centre.key(repo, m, gate) == key for m, key in keys.items()), "Core same-object key differs")
    require(centre.snapshot(repo, CORE, gate) == old["objects_after_canonical"] == old["objects_at_end"],
            "Core objects differ from actual accepted objects")
    require(all(old["source_sha256"][m] == rows[m]["sha256"] for m in CORE), "Core source receipt differs")
    receipt["core_acceptance"] = {"accepted_module_keys": keys, "archive_sha256": CORE_ZIP_SHA,
                                  "actual_run": 51660873981, "actual_product_recovery_run": 51661715647}
    return keys


def recovered_provenance(module, info, members, rows, known, gate):
    key = info["accepted_key"]
    obj = members[str(facet_path(Path(), module, ".olean"))]
    trace = members[str(facet_path(Path(), module, ".trace"))]
    require(sha(gate.TOOLCHAIN.encode() + obj + trace) == key and info["source_sha256"] == rows[module]["sha256"],
            "Recovered source/object/trace binding differs")
    if info["acceptance_run"] == 51653028348:
        record = json.loads(members["provenance/peer57/receipts/" + module + ".json"])
        runtime = json.loads(members["provenance/peer57/evidence/runtime-receipt.json"])
        replay = record["replay"]
        log = members["provenance/peer57/logs/" + module + ".replay.log"]
        require(info["acceptance_artifact"] == 17795473441
                and record["status"] == "FRESH_OBJECT_OFFICIALLY_REPLAYED" and record["fresh_kernel_key"] == key
                and record["source_sha256"] == info["source_sha256"]
                and record["object_sha256"] == sha(obj) and record["trace_sha256"] == sha(trace)
                and record["checker_source_commit"] == runtime["checker_source_commit"] == gate.CHECKER_COMMIT
                and record["checker_binary_sha256"] == runtime["checker_binary"]["sha256"]
                and runtime["workflow_run_id"] == "51653028348"
                and runtime["install_provenance"]["actual_lean_version"] == gate.COMPILER_VERSION
                and replay["status"] == "PASSED" and replay["returncode"] == 0
                and not replay["timed_out"] and not replay["interrupted"]
                and replay["log_sha256"] == sha(log) and replay["log_bytes"] == len(log),
                "Actual peer57 official acceptance binding differs")
        require(replay["command"] == [runtime["lean_binary"]["path"].rsplit("/", 1)[0] + "/lake", "env",
                                      runtime["checker_binary"]["path"], "--verbose", module], "Unexpected peer57 replay command")
        known[module][key] = {"kind": "actual-fresh-official-replay", "run": 51653028348,
                              "artifact_id": 17795473441, "artifact_sha256": PEER57_ARTIFACT_SHA}
    else:
        require(key in known[module], "Partial product lacks actual historical acceptance")
    if module == "P196.Foundations.IncomingCarry":
        c = json.loads(members["provenance/peer17/existing-c-companions.json"])
        binding = json.loads(members["provenance/peer17/c-companion-independent-binding.json"])
        artifact = json.loads(members["provenance/peer17/artifact-binding.json"])
        row = c["records"][module]
        require(c["native_commands"] == binding["native_commands"] == 0
                and binding["status"] == "ALL_NINE_EXISTING_SETS_BYTE_MATCH" and module in binding["modules"]
                and c["archive_sha256"] == binding["archive_sha256"]
                and row["complete"] and row["accepted_source_object_reused"]
                and row["canonical_replay_key"] == row["expected_accepted_replay_key"] == key
                and row["source_sha256"] == row["expected_source_sha256"] == info["source_sha256"]
                and row["object_sha256"] == sha(obj) and row["trace_sha256"] == sha(trace)
                and artifact["artifact_id"] == 17798288321 and artifact["artifact_sha256"] == PEER17_ARTIFACT_SHA,
                "IncomingCarry accepted C companion binding differs")
        for relative, pin in row["files"].items():
            require(info["files"][relative] == pin, "IncomingCarry C export differs from selected facet")


def progress_record(repo, module, rows, known, gate, centre):
    path = repo / PROGRESS / "receipts" / (module + ".json")
    if not path.exists():
        return None
    record = read_json(path, gate)
    current = facets(repo, [module], gate)[module]
    require(record["schema"] == "r68-carry-prerequisite-v1" and record["module"] == module
            and record["toolchain"] == gate.TOOLCHAIN and record["source_sha256"] == rows[module]["sha256"]
            and set(current) == set(FACETS) and record["facets"] == current
            and record["key"] == centre.key(repo, module, gate), "Prior prerequisite products changed")
    build = record["build"]
    if build["status"] != "not-required":
        raw = gate.checked_read(repo / PROGRESS / "logs" / build["log"], 16 << 20)
        require(build["status"] == "passed" and build["returncode"] == 0
                and not build["timed_out"] and not build["interrupted"]
                and build["command"] == ["lake", "build", module]
                and sha(raw) == build["log_sha256"] and len(raw) == build["log_bytes"],
                "Prior prerequisite build lacks its actual successful log")
    acceptance = record.get("acceptance")
    if acceptance:
        require(acceptance["key"] == record["key"], "Prior prerequisite key differs")
        if acceptance["kind"] == "historical-key-reuse":
            require(record["key"] in known[module], "Prior prerequisite historical key was not accepted")
        else:
            require(acceptance["kind"] == "one-official-same-object-replay", "Unknown acceptance kind")
            replay = record["replay"]
            raw = gate.checked_read(repo / PROGRESS / "logs" / replay["log"], 16 << 20)
            command = replay["command"]
            require(replay["status"] == "passed" and replay["returncode"] == 0
                    and not replay["timed_out"] and not replay["interrupted"]
                    and sha(raw) == replay["log_sha256"] and len(raw) == replay["log_bytes"]
                    and len(command) == 5 and command[:2] == ["lake", "env"] and command[-2:] == ["--verbose", module]
                    and record["checker_source_commit"] == gate.CHECKER_COMMIT
                    and record["checker_binary_sha256"] == CHECKER_BINARY_SHA
                    and record["before_replay"] == record["after_replay"] == current,
                    "Prior official same-object replay lacks its exact actual receipt")
    return record


def dependency_intake(repo, output, receipt, gate, centre, order, rows, core_keys):
    selected = read_json(repo / CARRY / "recovered_dependency_inputs.json", gate, DEPENDENCY_SELECTION_SHA)
    require(selected["schema"] == "r68-carry-accepted-dependency-inputs-v1"
            and selected["new_native_commands"] == 0
            and selected["archive_sha256"] == DEPENDENCY_ZIP_SHA and selected["archive_bytes"] == DEPENDENCY_ZIP_BYTES
            and selected["original_report_sha256"] == ORIGINAL_REPORT_SHA
            and selected["peer57_artifact_sha256"] == PEER57_ARTIFACT_SHA
            and selected["peer17_artifact_sha256"] == PEER17_ARTIFACT_SHA, "Wrong dependency intake")
    old = [m for m in order if m not in NEW + CORE]
    complete, partial, absent = (set(selected[k + "_modules"]) for k in ("complete", "partial", "absent"))
    require(len(complete) == 11 and len(partial) == 5 and len(absent) == 27
            and len(complete | partial | absent) == 43 and complete | partial | absent == set(old)
            and set(selected["modules"]) == complete | partial, "Dependency partition differs")
    members = assemble(repo, CARRY + "/inputs/PARTS.json", output / "accepted-dependencies.zip",
                       gate, DEPENDENCY_ZIP_SHA, DEPENDENCY_ZIP_BYTES)
    known = original_acceptance(repo, rows, gate, members)
    for m, k in core_keys.items():
        known.setdefault(m, {})[k] = {"kind": "accepted-six-module-core", "run": 51660873981,
                                      "archive_sha256": CORE_ZIP_SHA}
    for module, info in selected["modules"].items():
        expected = {str(facet_path(repo, module, ext).relative_to(repo)) for ext in FACETS}
        require(set(info["files"]) <= expected and (info["status"] == "complete") == (module in complete),
                "Recovered facet scope differs")
        if module in complete:
            require(set(info["files"]) == expected, "Complete dependency is missing a facet")
        for relative, pin in info["files"].items():
            raw = members[relative]
            require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Recovered artifact facet differs")
        recovered_provenance(module, info, members, rows, known, gate)
    protected_keys = dict(core_keys)
    prior = {}
    for module in old:
        record = progress_record(repo, module, rows, known, gate, centre) if module not in complete else None
        current = facets(repo, [module], gate)[module]
        current_key = centre.key(repo, module, gate)
        reusable_full = set(current) == set(FACETS) and current_key in known[module]
        if module in complete:
            info = selected["modules"][module]
            for relative in info["files"]:
                restore_file(repo, relative, members[relative], gate)
            require(centre.key(repo, module, gate) == info["accepted_key"], "Complete accepted dependency key differs")
            protected_keys[module] = info["accepted_key"]
        elif record:
            prior[module] = record
            if record.get("acceptance"):
                protected_keys[module] = record["key"]
        elif reusable_full:
            protected_keys[module] = current_key
        elif module in partial:
            for relative in selected["modules"][module]["files"]:
                restore_file(repo, relative, members[relative], gate)
        else:
            require(not current, "Unbound pre-existing dependency products; retain them for explicit review: " + module)
    dependencies = [m for m in order if m not in NEW]
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = read_json(ledger_path, gate) if ledger_path.exists() else {}
    # New-module cache intake below handles actual prior canonical acceptances separately.
    for module in dependencies:
        ledger.pop(module, None)
    ledger.update(protected_keys)
    gate.dump(ledger_path, ledger)
    receipt["dependency_intake"] = {
        "archive_sha256": DEPENDENCY_ZIP_SHA, "selection_sha256": DEPENDENCY_SELECTION_SHA,
        "complete_carrier_modules": sorted(complete), "partial_carrier_modules": sorted(partial),
        "absent_carrier_modules": sorted(absent), "protected_module_keys": protected_keys,
        "reused_prior_build_receipts": list(prior), "known_accepted_keys": known,
        "protected_facets": facets(repo, protected_keys, gate), "reconstruction_order": [m for m in old if m not in protected_keys],
    }
    return dependencies



def prerequisite_worker(repo, output, gate, centre):
    """Runs only as an original-caps stage; descendants retain its process group."""
    order, rows = source_manifest(repo, gate)
    parent = read_json(output / "run.json", gate)
    intake = parent["dependency_intake"]
    protected = dict(intake["protected_facets"])
    keys = dict(intake["protected_module_keys"])
    known = intake["known_accepted_keys"]
    progress = repo / PROGRESS
    logs = output / "prerequisites/logs"
    logs.mkdir(parents=True, exist_ok=True)
    (progress / "logs").mkdir(parents=True, exist_ok=True)
    state = {"schema": "r68-carry-prerequisite-reconstruction-v1", "status": "running",
             "mathematical_credit": "none; prerequisite product recovery only", "started_at": gate.utc(),
             "protected_module_keys": dict(keys), "modules": {}, "commands": {}, "accepted_module_keys": {}}
    started = time.monotonic()
    env = dict(os.environ)
    def persist():
        gate.dump(output / "prerequisite_reconstruction.json", state)
    def run(label, command, cwd):
        require(label not in state["commands"], "A prerequisite command must run at most once")
        row = {"status": "running", "command": command, "cwd": str(cwd), "started_at": gate.utc(),
               "log": label + ".log", "timed_out": False, "interrupted": False}
        state["commands"][label] = row
        persist()
        proc = None
        before = time.monotonic()
        try:
            with (logs / row["log"]).open("wb") as stream:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
                proc.wait(timeout=max(1, gate.LIMIT - (time.monotonic() - started) - 5))
        except subprocess.TimeoutExpired:
            row["timed_out"] = True
            if proc is not None:
                proc.kill()
                proc.wait(timeout=3)
        except BaseException:
            row["interrupted"] = True
            if proc is not None:
                proc.kill()
                proc.wait(timeout=3)
            raise
        finally:
            raw = gate.checked_read(logs / row["log"], 16 << 20)
            row.update(returncode=proc.returncode if proc is not None else None,
                       wall_seconds=time.monotonic() - before, finished_at=gate.utc(),
                       log_sha256=sha(raw), log_bytes=len(raw))
            row["status"] = "passed" if row["returncode"] == 0 and not row["timed_out"] and not row["interrupted"] else "failed"
            (progress / "logs" / row["log"]).write_bytes(raw)
            persist()
        require(row["status"] == "passed", "Prerequisite command failed: " + label)
        unchanged(protected, facets(repo, protected, gate))
        return dict(row)
    def save_record(module, record):
        gate.dump(progress / "receipts" / (module + ".json"), record)
        gate.dump(output / "prerequisites/receipts" / (module + ".json"), record)
        state["modules"][module] = record
        persist()
    checker_prefix = None
    def official_checker():
        nonlocal checker_prefix
        if checker_prefix is not None:
            return checker_prefix
        directory = repo / "lean/.lake/lean4checker"
        if not directory.is_dir():
            run("checker_clone", ["git", "-c", "advice.detachedHead=false", "clone", "-q", "--depth", "1",
                                  "--branch", "v4.19.0", "https://github.com/leanprover/lean4checker", str(directory)], repo)
        centre.checker_identity(repo, state, gate)
        run("checker_library", ["lake", "build", "Lean4Checker"], directory)
        run("checker_binary", ["lake", "build", "lean4checker"], directory)
        centre.checker_identity(repo, state, gate)
        require(state.get("checker_binary_sha256") == CHECKER_BINARY_SHA, "Official checker binary differs from accepted runtime")
        binary = directory / ".lake/build/bin/lean4checker"
        checker_prefix = ["lake", "env", str(binary), "--verbose"]
        run("checker_smoke", ["lake", "env", str(binary), "Init.Prelude"], repo / "lean")
        return checker_prefix
    try:
        version = run("runtime_version", ["lean", "--version"], repo / "lean")
        require((logs / version["log"]).read_text().strip() == gate.COMPILER_VERSION, "Actual runtime differs")
        for module in intake["reconstruction_order"]:
            require(module not in NEW + CORE and module not in protected, "Protected or new target entered prerequisite build scope")
            require(source_hashes(repo, rows, gate) == parent["source_sha256"], "Source changed during reconstruction")
            direct = [m for m in rows[module]["imports"] if m.startswith("P196.")]
            require(set(direct) <= set(keys), "Dependency lacks prior acceptance: " + module)
            if direct:
                run(module + ".imports", ["lake", "--no-build", "build", *direct], repo / "lean")
            record = progress_record(repo, module, rows, known, gate, centre)
            if record is not None:
                run(module + ".resumed_freshness", ["lake", "--no-build", "build", module], repo / "lean")
            if record is None:
                before = facets(repo, [module], gate)[module]
                build = run(module + ".build", ["lake", "build", module], repo / "lean")
                current = facets(repo, [module], gate)[module]
                require(set(current) == set(FACETS), "Successful reconstruction lacks actual Lake facets")
                record = {"schema": "r68-carry-prerequisite-v1", "module": module, "toolchain": gate.TOOLCHAIN,
                          "source_sha256": rows[module]["sha256"], "build": build, "facets_before_build": before,
                          "facets": current, "key": centre.key(repo, module, gate), "acceptance": None}
                save_record(module, record)
            require(not record.get("replay") or record.get("acceptance"), "Prior replay attempt needs explicit investigation: " + module)
            current_key = record["key"]
            if current_key in known[module]:
                record["acceptance"] = {"kind": "historical-key-reuse", "key": current_key,
                                         "provenance": known[module][current_key]}
            elif not record.get("acceptance"):
                prefix = official_checker()
                record["checker_source_commit"] = state["checker_source_commit"]
                record["checker_binary_sha256"] = state["checker_binary_sha256"]
                record["before_replay"] = facets(repo, [module], gate)[module]
                record["replay"] = {"status": "starting", "command": prefix + [module]}
                save_record(module, record)
                try:
                    record["replay"] = run(module + ".replay", prefix + [module], repo / "lean")
                except BaseException:
                    record["replay"] = state["commands"].get(module + ".replay", record["replay"])
                    save_record(module, record)
                    raise
                record["after_replay"] = facets(repo, [module], gate)[module]
                require(record["before_replay"] == record["after_replay"] == record["facets"]
                        and centre.key(repo, module, gate) == current_key
                        and source_hashes(repo, rows, gate) == parent["source_sha256"], "Replay changed source/object/trace/facet")
                record["acceptance"] = {"kind": "one-official-same-object-replay", "key": current_key}
            save_record(module, record)
            ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
            ledger = read_json(ledger_path, gate)
            ledger[module] = current_key
            gate.dump(ledger_path, ledger)
            keys[module] = current_key
            protected[module] = record["facets"]
            state["accepted_module_keys"][module] = current_key
            persist()
        require(set(keys) == set(order) - set(NEW), "Prerequisite acceptance is incomplete")
        unchanged(protected, facets(repo, protected, gate))
        state.update(status="passed", all_dependency_keys=keys, all_dependency_facets=protected)
    except BaseException as exc:
        state.update(status="failed", error=type(exc).__name__ + ": " + str(exc))
    finally:
        state["finished_at"] = gate.utc()
        persist()
    print(json.dumps({"status": state["status"], "accepted_reconstructed_modules": len(state["accepted_module_keys"])}))
    return 0 if state["status"] == "passed" else 1


def report_contract(report, gate):
    require(report["mode"] == "changed" and report["base"] == BASE
            and report["compiler_version"] == gate.COMPILER_VERSION and report["toolchain"] == gate.TOOLCHAIN
            and report["verification_script_sha256"] == VERIFY_SHA
            and report["verification_support_sha256"] == {"lean_source.py": SUPPORT_SHA}
            and set(report["allowed_axioms"]) == gate.ALLOWED,
            "Canonical verification contract differs")
    require(set(report["requested_build_modules"]) == set(NEW)
            and report["requested_audit_projects"] == [PROJECT]
            and report["phases"]["rules"]["status"] == "passed"
            and report["phases"]["build"]["status"] == "passed", "Canonical scope/build differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 2 and replay["batch_size"] == 1
            and set(replay["accepted_module_keys"]) <= set(NEW), "Unexpected canonical replay scope")


def guard_dependencies(repo, receipt, gate, centre):
    unchanged(receipt["all_dependency_facets"], facets(repo, receipt["all_dependency_facets"], gate))
    ledger = read_json(repo / "lean/.lake/kernel-replay-ok.json", gate)
    require(all(centre.key(repo, m, gate) == key == ledger.get(m)
                for m, key in receipt["all_dependency_keys"].items()), "Dependency acceptance key changed")


def prepare_new_cache(repo, output, receipt, gate, centre):
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = read_json(ledger_path, gate)
    cache = repo / "lean/.lake/serotine68-carry-progress"
    valid, reason = {}, "No prior actual carry canonical acceptance"
    try:
        manifest = read_json(cache / "manifest.json", gate)
        require(set(manifest["files"]) == {"canonical.json", "canonical.log", "run.json"}, "Wrong cached evidence files")
        for name, pin in manifest["files"].items():
            raw = gate.checked_read(cache / name, 16 << 20)
            require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Cached actual evidence changed")
        old = read_json(cache / "run.json", gate)
        report = read_json(cache / "canonical.json", gate)
        report_contract(report, gate)
        require(report["source_commit"] == old["source_commit"]
                and old["checker_source_commit"] == gate.CHECKER_COMMIT
                and old["checker_binary_sha256"] == CHECKER_BINARY_SHA
                and old["stages"]["05_build_new"]["status"] == "passed"
                and old["stages"]["05a_periodic_strict"]["status"] == "passed"
                and old["stages"]["05b_stored_strict"]["status"] == "passed"
                and sha(gate.checked_read(cache / "canonical.log", 16 << 20)) == old["stages"]["06_canonical"]["log_sha256"],
                "Prior cache lacks actual build/checker/log bindings")
        for module, key in report["phases"]["kernel_replay"]["accepted_module_keys"].items():
            if (report["source_modules_sha256"].get(module) == old["source_sha256"].get(module) == SOURCE_SHA[module]
                    and centre.key(repo, module, gate) == key
                    and old["facets_at_end"].get(module) == facets(repo, [module], gate)[module]):
                valid[module] = key
        prior = output / "prior-canonical-evidence"
        prior.mkdir()
        for name in ["manifest.json", *manifest["files"]]:
            (prior / name).write_bytes(gate.checked_read(cache / name, 16 << 20))
        reason = "Exact same-source same-object actual prior canonical acceptances only"
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        valid = {}
        reason = type(exc).__name__ + ": " + str(exc)
    unbound_current = [m for m in NEW if m in ledger and m not in valid and ledger[m] == centre.key(repo, m, gate)]
    require(not unbound_current, "Current new-module ledger keys need preserved actual evidence before any retry: " + str(unbound_current))
    removed = [m for m in NEW if m in ledger and m not in valid]
    for module in NEW:
        ledger.pop(module, None)
    ledger.update(valid)
    gate.dump(ledger_path, ledger)
    receipt["new_cache_intake"] = {"accepted_module_keys": valid, "removed_unbound_keys": removed, "evidence": reason}


def validate_canonical(repo, output, receipt, gate, centre):
    report = read_json(output / "canonical.json", gate)
    report_contract(report, gate)
    require(report["source_commit"] == receipt["source_commit"]
            and all(report["source_modules_sha256"].get(m) == value for m, value in receipt["source_sha256"].items()),
            "Canonical source bindings differ")
    centre.checker_identity(repo, receipt, gate)
    require(receipt.get("checker_binary_sha256") == CHECKER_BINARY_SHA, "Canonical checker binary differs")
    guard_dependencies(repo, receipt, gate, centre)
    after = facets(repo, receipt["source_sha256"], gate)
    require(after == receipt["facets_after_build"], "Canonical replay changed strict-build objects")
    receipt["facets_after_canonical"] = after
    ledger = read_json(repo / "lean/.lake/kernel-replay-ok.json", gate)
    accepted = report["phases"]["kernel_replay"]["accepted_module_keys"]
    for module, key in accepted.items():
        require(centre.key(repo, module, gate) == key == ledger.get(module), "New canonical same-object acceptance differs")
    # Keep partial actual acceptance even when the second module or later audit failed.
    receipt["new_official_acceptances"] = dict(accepted)
    require(report["status"] == "passed" and not report["errors"], "Canonical report did not fully pass")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed" and not report["phases"][phase].get("errors"),
                "Canonical phase failed: " + phase)
    require(set(accepted) == set(NEW) and report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Incomplete canonical acceptance")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 18
            and set(report["endpoint_audits"]) == {PROJECT}, "Wrong canonical endpoint count")
    observed = report["endpoint_audits"][PROJECT]
    expected = {e for m in NEW for e in ENDPOINTS[m]}
    require(set(observed["requested"]) == expected and set(observed["observed_axioms"]) == expected
            and all(set(value) <= gate.ALLOWED for value in observed["observed_axioms"].values()),
            "Canonical eighteen-endpoint axiom contract differs")


def preserve(repo, output, receipt, gate):
    candidates = set()
    for module in receipt.get("source_sha256", {}):
        candidates.add(repo / "lean" / (module.replace(".", "/") + ".lean"))
        candidates.update(facet_path(repo, module, ext) for ext in FACETS)
    for name in ["run_carry_gate.py", "source_manifest.json", "original_dependency_acceptance.json",
                 "recovered_dependency_inputs.json", "K1SteadyComplement.json", *[a[0] for a in AUDITS.values()]]:
        candidates.add(repo / CARRY / name)
    candidates.update(repo / name for name in ["lean/lean-toolchain", "lean/.lake/kernel-replay-ok.json",
                                              "lean/registry.d/" + PROJECT + ".json"])
    progress = repo / PROGRESS
    if progress.is_dir():
        candidates.update(p for p in progress.rglob("*") if p.is_file())
    retained = {}
    for path in sorted(candidates):
        if not path.is_file() or path.is_symlink():
            continue
        raw = gate.checked_read(path)
        relative = str(path.relative_to(repo))
        # Non-hidden alias protects all Lake artifacts from upload-artifact default filters.
        alias = relative.replace("/.lake/", "/lake/")
        destination = output / "selected/files" / alias
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        retained[relative] = {"sha256": sha(raw), "bytes": len(raw), "artifact_path": str(destination.relative_to(output))}
    receipt["retained_files"] = retained
    receipt["facets_at_end"] = facets(repo, receipt.get("source_sha256", {}), gate)


def cache_acceptances(repo, output, receipt, gate):
    if not receipt.get("new_official_acceptances"):
        return
    require(receipt["checker_source_commit"] == gate.CHECKER_COMMIT
            and receipt["checker_binary_sha256"] == CHECKER_BINARY_SHA, "Unbound canonical cache acceptance")
    cache = repo / "lean/.lake/serotine68-carry-progress"
    cache.mkdir(parents=True, exist_ok=True)
    manifest = {"accepted_module_keys": receipt["new_official_acceptances"], "files": {}}
    for name, path in (("canonical.json", output / "canonical.json"),
                       ("canonical.log", output / "logs/06_canonical.log"), ("run.json", output / "run.json")):
        raw = gate.checked_read(path, 16 << 20)
        (cache / name).write_bytes(raw)
        manifest["files"][name] = {"sha256": sha(raw), "bytes": len(raw)}
    gate.dump(cache / "manifest.json", manifest)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--prerequisites-worker", action="store_true")
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    gate, centre = controls(repo)
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"Received signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    if args.prerequisites_worker:
        return prerequisite_worker(repo, output, gate, centre)
    require(not output.exists(), "Use a fresh carry-gate evidence directory")
    output.mkdir(parents=True)
    (output / "logs").mkdir()
    receipt = {"status": "incomplete", "started_at": gate.utc(), "base": BASE,
               "new_modules": NEW, "endpoints": ENDPOINTS,
               "stages": {name: {"status": "not-started"} for name in STAGES},
               "limits": {"wall_seconds_per_stage": gate.LIMIT, "address_space_bytes": gate.AS_LIMIT,
                          "cpu_count": 1, "lean_threads": 1}, "new_official_acceptances": {}}
    env = dict(os.environ, LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="19")
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER", "KERNEL_REPLAY_CHUNK_SIZE"):
        env.pop(name, None)
    failures = []
    try:
        gate.dump(output / "run.json", receipt)
        order, rows = preflight(repo, receipt, gate)
        core_keys = core_intake(repo, output, receipt, gate, centre, rows)
        dependencies = dependency_intake(repo, output, receipt, gate, centre, order, rows, core_keys)
        gate.dump(output / "run.json", receipt)
        gate.run_stage("01_rules", [sys.executable, "tools/verify.py", "--rules-only", "--report-json", str(output / "rules.json")],
                       repo, env, output, receipt)
        protected = receipt["dependency_intake"]["protected_module_keys"]
        # Carrier products stay immutable; check all dependency freshness after reconstruction.
        gate.run_stage("02_accepted_freshness", ["lake", "--no-build", "build", *CORE], repo / "lean", env, output, receipt)
        unchanged(receipt["dependency_intake"]["protected_facets"], facets(repo, protected, gate))
        gate.run_stage("03_prerequisite_reconstruction", [sys.executable, str(repo / CARRY / "run_carry_gate.py"),
                       "--repo", str(repo), "--output", str(output), "--prerequisites-worker"], repo, env, output, receipt)
        reconstruction = read_json(output / "prerequisite_reconstruction.json", gate)
        require(reconstruction["status"] == "passed" and set(reconstruction["all_dependency_keys"]) == set(dependencies),
                "Incomplete prerequisite acceptance")
        receipt["all_dependency_keys"] = reconstruction["all_dependency_keys"]
        receipt["all_dependency_facets"] = reconstruction["all_dependency_facets"]
        receipt["prerequisite_reconstruction_sha256"] = sha(gate.checked_read(output / "prerequisite_reconstruction.json"))
        guard_dependencies(repo, receipt, gate, centre)
        gate.run_stage("04_all_dependency_freshness", ["lake", "--no-build", "build", *dependencies], repo / "lean", env, output, receipt)
        guard_dependencies(repo, receipt, gate, centre)
        prepare_new_cache(repo, output, receipt, gate, centre)
        # Match the canonical builder, then require warning-free elaboration of each
        # new source. Lake also echoes cached diagnostics from unchanged accepted
        # imports; their historical warnings must not be mistaken for new output.
        gate.run_stage("05_build_new", ["lake", "build", *NEW], repo / "lean", env, output, receipt)
        guard_dependencies(repo, receipt, gate, centre)
        receipt["facets_after_build"] = facets(repo, order, gate)
        require(all(set(value) == set(FACETS) for value in receipt["facets_after_build"].values()), "Strict build lacks actual facets")
        for module, stage in zip(NEW, ("05a_periodic_strict", "05b_stored_strict")):
            before = facets(repo, order, gate)
            gate.run_stage(stage, ["lake", "env", "lean", "-j1", "-s65536",
                                  "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true",
                                  "-R", ".",
                                  module.replace(".", "/") + ".lean"],
                           repo / "lean", env, output, receipt)
            require(facets(repo, order, gate) == before, "Strict source elaboration changed built products")
            guard_dependencies(repo, receipt, gate, centre)
        require(source_hashes(repo, rows, gate) == receipt["source_sha256"],
                "Source changed during strict elaboration")
        # Reuse the already validated official checker, if prerequisite recovery needed it.
        if reconstruction.get("checker_source_commit"):
            centre.checker_identity(repo, receipt, gate)
            require(receipt.get("checker_binary_sha256") == CHECKER_BINARY_SHA, "Prepared official checker changed")
            env["LEAN4CHECKER"] = str(repo / "lean/.lake/lean4checker/.lake/build/bin/lean4checker")
        gate.dump(output / "run.json", receipt)
        try:
            gate.run_stage("06_canonical", [sys.executable, "tools/verify.py", "--changed", BASE,
                                            "--report-json", str(output / "canonical.json")], repo, env, output, receipt)
        except RuntimeError as exc:
            failures.append(str(exc))
        try:
            validate_canonical(repo, output, receipt, gate, centre)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
            failures.append(type(exc).__name__ + ": " + str(exc))
        for module, stage in zip(NEW, ("07_periodic_types", "08_stored_types")):
            accepted = receipt["new_official_acceptances"].get(module)
            if not accepted or centre.key(repo, module, gate) != accepted:
                receipt["stages"][stage] = {"status": "not-run", "reason": "No current actual canonical acceptance"}
                failures.append("Missing actual canonical acceptance: " + module)
                continue
            before = facets(repo, order, gate)
            try:
                gate.run_stage(stage, ["lake", "env", "lean", "-DwarningAsError=true", str(repo / CARRY / AUDITS[module][0])],
                               repo / "lean", env, output, receipt)
                observed = centre.axiom_output(gate.checked_read(output / "logs" / (stage + ".log")), ENDPOINTS[module], gate)
                require(facets(repo, order, gate) == before, "Imported audit changed accepted products")
                receipt.setdefault("imported_type_axioms", {})[module] = observed
            except RuntimeError as exc:
                failures.append(str(exc))
        guard_dependencies(repo, receipt, gate, centre)
        require(source_hashes(repo, rows, gate) == receipt["source_sha256"]
                and all(sha(gate.checked_read(repo / CARRY / name)) == pin for name, pin, _ in AUDITS.values()),
                "Source or explicit contract changed during the gate")
        require(not failures and set(receipt.get("imported_type_axioms", {})) == set(NEW),
                "Finite carry gate remains incomplete: " + "; ".join(failures))
        receipt["status"] = "passed"
    except BaseException as exc:
        failures.append(type(exc).__name__ + ": " + str(exc))
        receipt["status"] = "failed"
    finally:
        # An interrupted later stage must not discard a completed earlier official acceptance.
        if (output / "canonical.json").is_file() and not receipt.get("new_official_acceptances"):
            try:
                validate_canonical(repo, output, receipt, gate, centre)
            except (OSError, ValueError, KeyError, TypeError, RuntimeError):
                pass
        try:
            preserve(repo, output, receipt, gate)
        except BaseException as exc:
            failures.append("Preservation: " + type(exc).__name__ + ": " + str(exc))
            receipt["status"] = "failed"
        receipt.update(errors=failures, finished_at=gate.utc())
        gate.dump(output / "run.json", receipt)
        try:
            cache_acceptances(repo, output, receipt, gate)
        except BaseException as exc:
            failures.append("Acceptance cache: " + type(exc).__name__ + ": " + str(exc))
            receipt["status"] = "failed"
            gate.dump(output / "run.json", receipt)
        print(json.dumps({"status": receipt["status"], "evidence": str(output), "errors": failures}))
    return 0 if receipt["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
