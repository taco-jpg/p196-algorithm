#!/usr/bin/env python3
"""Verify exact saved inputs and run40 new modules in dependency order."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys

sys.dont_write_bytecode = True
PLAN_SHA = "0afcfd0bf8862431f95a5911b87cde6f8623de442fa16d552f15440d880c7272"
CORE_SHA = "4a344ff9f4a2de1f499fda053e43ba25cade051131d3bab3492ecee72c7685f0"
BLOCK = 1024 * 1024
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()


def canonical(value):
    require(isinstance(value, str) and os.path.isabs(value) and
            os.path.normpath(value) == value, "Canonical absolute path required")
    p = Path(value)
    require(p.anchor == "/", "Single POSIX root required")
    for part in (p, *p.parents):
        require(not part.is_symlink(), "Symlink path")
    return p


def read_json(path, digest=None):
    raw = path.read_bytes()
    require(digest is None or hashlib.sha256(raw).hexdigest() == digest,
            "Pinned JSON differs: " + path.name)
    return json.loads(raw), hashlib.sha256(raw).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def copy_new(source, target):
    canonical(str(source))
    require(source.is_file() and not os.path.lexists(target), "Fresh regular copy required")
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, target.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, BLOCK)
    target.chmod(0o444)


def inspect_pairs(root, pairs):
    result = []
    for row in pairs:
        found = {"module": row["module"], "imports": row["imports"]}
        for kind, suffix in (("source", ".lean"), ("object", ".olean")):
            path = canonical(str(root / (row["module"].replace(".", "/") + suffix)))
            mode = path.stat().st_mode
            require(stat.S_ISREG(mode) and not (mode & 0o222),
                    "Accepted input must be a readonly regular file")
            digest = sha(path)
            require(digest == row[kind + "_sha256"], "Accepted input differs: " + row["module"])
            found[kind] = {"sha256": digest, "bytes": path.stat().st_size,
                           "path": str(path), "mode": stat.S_IMODE(mode)}
        result.append(found)
    return result


def memory_available():
    data = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        data[key] = int(value.split()[0]) * 1024
    return data["MemAvailable"]


def tools_unchanged(plan):
    result = {}
    for name in ("lean", "checker"):
        path = canonical(plan["runtime"][name])
        require(path.is_file() and os.access(path, os.X_OK), "Runtime executable absent")
        digest = sha(path)
        require(digest == plan["runtime"][name + "_sha256"], "Runtime executable differs")
        result[name] = {"path": str(path), "sha256": digest}
    return result


def original_receipt(root, module):
    directory = root / "verification" / module.replace(".", "_")
    if not directory.is_dir():
        return None, None
    runs = [p for p in directory.iterdir() if p.is_dir()]
    require(len(runs) == 1, "Expected exactly one original builder timestamp")
    path = runs[0] / "receipt.json"
    if not path.is_file():
        return None, None
    receipt, digest = read_json(path)
    return receipt, {"path": str(path), "sha256": digest}


def verify_success(plan, root, source, original):
    target = plan["target"]
    require(original["module"] == target["module"] and original["passed"] is True and
            original["source_unchanged"] is True and original["axiom_audit_passed"] is True,
            "Original builder result is not PASS")
    require(original["source"] == str(source) and
            original["source_sha256"] == target["source_sha256"],
            "Original source authority differs")
    require(original["lean_sha256"] == plan["runtime"]["lean_sha256"] and
            original["checker_sha256"] == plan["runtime"]["checker_sha256"],
            "Original runtime authority differs")
    object_path = canonical(str(source.with_suffix(".olean")))
    require(object_path.is_file() and original["olean_sha256"] == sha(object_path),
            "Original target object differs")
    steps = original["steps"]
    require([r["name"] for r in steps] == ["compile", "official_kernel_replay"] and
            all(type(r["exit_code"]) is int and r["exit_code"] == 0 for r in steps),
            "Both original native stages must pass")
    require(steps[0]["command"] == [plan["runtime"]["lean"], "-j1", "-o",
                                   str(object_path), str(source)] and
            steps[1]["command"] == [plan["runtime"]["checker"], target["module"]],
            "Original native commands differ")
    snapshot = canonical(original["source_snapshot"])
    require(snapshot.parent.parent == root / "verification" /
            target["module"].replace(".", "_") and sha(snapshot) == target["source_sha256"],
            "Original source snapshot differs")
    for row in steps:
        log = canonical(row["log"])
        require(log.parent == snapshot.parent and sha(log) == row["log_sha256"],
                "Original log differs")
    expected = target["expected_audits"]
    log_text = Path(steps[0]["log"]).read_text()
    rows = [(n, [a.strip() for a in text.split(",") if a.strip()])
            for n, text in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log_text)]
    rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", log_text)]
    require(len(rows) == len(expected) and sorted(n for n, _ in rows) == sorted(expected),
            "Actual original audit names differ")
    require(all(set(a) <= ALLOWED for _, a in rows) and dict(rows) == original["axioms"],
            "Original axiom audit differs")
    return {"object_path": str(object_path), "object_sha256": sha(object_path),
            "object_bytes": object_path.stat().st_size, "axioms": dict(rows)}


def verify_original614(work, provider, receipt, receipt_digest, members,
                       member_digest, expected_rows, authority, origins):
    require(provider["id"] == "original614" and len(members) == len(expected_rows) == 1 and
            provider["pairs"] == 1 and provider["bytes"] == 404337 and
            "runtime_archive" not in provider and "runtime_archive" not in receipt,
            "Original614 is exactly one proof pair without a runtime output")
    observed, expected = members[0], expected_rows[0]
    module = "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSevenSmallThirdRaw"
    require(expected["module"] == observed["module"] == module and
            expected["ordinal"] == observed["accepted_ordinal"] == 614 and
            observed["imports"] == expected["imports"] and
            observed["member_prefix_status"] == "FIRST_OBSERVED_IN_EXACT_HASHED_ZIP",
            "Original614 exact module, ordinal, imports or observed-prefix status differs")
    require(module in authority and module not in origins,
            "Original614 is absent from current authority or overlaps another provider")
    for key in ("source_sha256", "object_sha256", "imports"):
        require(expected[key] == authority[module][key],
                "Historical614 tuple differs from the current accepted catalog")
    require(type(receipt["archive_directory_entries"]) is int and
            0 < receipt["archive_directory_entries"] <= 10000 and
            type(receipt["archive_expanded_bytes_from_directory"]) is int and
            0 < receipt["archive_expanded_bytes_from_directory"] <= 2 * 1024 * 1024 * 1024,
            "Original614 observed archive bounds differ")
    pair = {"module": module, "imports": expected["imports"],
            "source_sha256": expected["source_sha256"],
            "object_sha256": expected["object_sha256"], "provider": "original614"}
    expected_paths, total = set(), 0
    for kind, size in (("source", 7137), ("object", 397200)):
        actual, pin = observed[kind], expected[kind]
        for key in ("relative", "bytes", "sha256"):
            require(type(actual.get(key)) is type(pin[key]) and actual[key] == pin[key],
                    "Original614 selected member identity differs")
        require(pin["bytes"] == size and pin["mode"] == "0444" and
                actual["destination_mode"] == "0444" and
                actual["archive_mode_status"] == "OBSERVED_RAW_VALUE_NOT_A_PRIOR_PIN" and
                type(actual["archive_external_attr"]) is int and
                type(actual["archive_mode_raw"]) is int and
                0 <= actual["archive_external_attr"] < 2**32 and
                actual["archive_mode_raw"] == actual["archive_external_attr"] >> 16 and
                stat.S_IFMT(actual["archive_mode_raw"]) in (0, stat.S_IFREG),
                "Original614 copied mode or first-observed regular archive type differs")
        member, suffix = actual["member"], pin["archive_suffix"]
        require(isinstance(member, str) and "\x00" not in member and
                (member == suffix or member.endswith("/" + suffix)) and
                not member.startswith("/") and os.path.normpath(member) == member and
                ".." not in Path(member).parts and "\\" not in member and
                actual["original_work_suffix"] == suffix and
                member[:-len(suffix)] == receipt["first_observed_archive_prefix"] and
                receipt["first_observed_member_names"][kind] == member,
                "Original614 canonical unique observed source/object prefix differs")
        require(actual["crc32_status"] == "OBSERVED_IN_EXACT_ZIP" and
                type(actual["crc32"]) is int and 0 <= actual["crc32"] < 2**32,
                "Original614 observed CRC is absent")
        path = canonical(str(work / "lean" / pin["relative"]))
        require(work in path.parents and stat.S_ISREG(path.stat().st_mode) and
                stat.S_IMODE(path.stat().st_mode) == 0o444 and
                path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"],
                "Original614 restored bytes or readonly mode differ")
        expected_paths.add(pin["relative"])
        total += pin["bytes"]
        pair[kind + "_path"] = str(path)
        pair[kind + "_bytes"] = pin["bytes"]
    actual_paths = set()
    for path in (work / "lean").rglob("*"):
        canonical(str(path))
        if path.is_file():
            actual_paths.add(path.relative_to(work / "lean").as_posix())
    require(actual_paths == expected_paths and len(actual_paths) == 2 and total == 404337,
            "Original614 copied-file inventory differs")
    origins[module] = pair
    return {"receipt_path": str(work / provider["receipt_file"]),
            "receipt_sha256": receipt_digest, "member_manifest_sha256": member_digest,
            "pairs": 1, "bytes": total,
            "source_object_inventory": inspect_pairs(work / "lean", expected_rows),
            "historical_provider_authority_count": 648,
            "matched_current_authority_count": 653,
            "archive_observations": observed, "runtime_output": False}


def verify_providers(packet, plan, works, catalog, authority):
    origins, evidence = {}, {}
    job = {k: os.environ.get(k) for k in
           ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")}
    require(all(job.values()) and job["GITHUB_RUN_ATTEMPT"] == "1",
            "A single original workflow attempt is required")
    require([p["id"] for p in plan["providers"]] == ["original636", "original614"] and
            set(works) == {"original636", "original614"} and
            set(catalog["providers"]) == {"original636", "original614"},
            "Only the two fixed disjoint original636 and original614 providers are permitted")
    for provider in plan["providers"]:
        name = provider["id"]
        work = works[name]
        inputs = canonical(str(packet.parent / provider["packet_directory"]))
        require(sha(inputs / provider["script"]) == provider["script_sha256"],
                "Provider script differs")
        input_manifest, _ = read_json(packet / provider["input_manifest_file"],
                                      provider["input_manifest_sha256"])
        for item in input_manifest["files"]:
            path = canonical(str(inputs / item["path"]))
            require(inputs in path.parents and path.is_file() and
                    path.stat().st_size == item["bytes"] and sha(path) == item["sha256"],
                    "Provider input differs")
        receipt, receipt_digest = read_json(work / provider["receipt_file"])
        for key, expected in provider["receipt_expected"].items():
            require(type(receipt.get(key)) is type(expected) and receipt[key] == expected,
                    "Provider receipt differs: " + name + "/" + key)
        for key in provider["zero_counters"]:
            require(type(receipt.get(key)) is int and receipt[key] == 0,
                    "Provider performed forbidden work: " + name + "/" + key)
        require(receipt["new_job"] == job, "Provider receipt belongs to another job")
        members, member_digest = read_json(work / provider["members_file"],
                                           receipt[provider["members_sha256_field"]])
        expected_rows = catalog["providers"][name]
        require(len(members) == len(expected_rows) == provider["pairs"],
                "Provider member count differs")
        if name == "original614":
            evidence[name] = verify_original614(work, provider, receipt, receipt_digest,
                members, member_digest, expected_rows, authority, origins)
            continue
        require(name == "original636" and provider["pairs"] == 318,
                "Main provider must be the exact original636 selected318")
        expected_paths = set()
        total = 0
        for observed, expected in zip(members, expected_rows):
            module = expected["module"]
            require(observed["module"] == module and observed["imports"] == expected["imports"] and
                    observed["ordinal"] == expected["ordinal"] and
                    observed["provenance"] == expected["provenance"],
                    "Ordered provider tuple or original location differs")
            require(observed["member_prefix_status"] == "FIRST_OBSERVED_IN_EXACT_HASHED_ZIP",
                    "Original636 observed-prefix authority differs")
            require(module in authority and module not in origins,
                    "Unknown or overlapping provider module")
            for key in ("source_sha256", "object_sha256", "imports"):
                require(expected[key] == authority[module][key],
                        "Provider tuple differs from current authority")
            pair = {"module": module, "imports": expected["imports"],
                    "source_sha256": expected["source_sha256"],
                    "object_sha256": expected["object_sha256"], "provider": name}
            for kind in ("source", "object"):
                actual, pin = observed[kind], expected[kind]
                for key in ("relative", "bytes", "sha256", "mode"):
                    require(type(actual.get(key)) is type(pin[key]) and actual[key] == pin[key],
                            "Selected member identity differs")
                member, suffix = actual["member"], pin["archive_suffix"]
                require(member == suffix or member.endswith("/" + suffix),
                        "Original636 member suffix differs")
                require(not member.startswith("/") and os.path.normpath(member) == member and
                        ".." not in Path(member).parts and "\\" not in member,
                        "Noncanonical original636 member")
                require(actual["original_work_suffix"] == suffix and
                        member[:-len(suffix)] == receipt["first_observed_archive_prefix"],
                        "Original636 common observed prefix differs")
                require(actual["crc32_status"] == "FIRST_OBSERVED_IN_EXACT_ZIP" and
                        type(actual["crc32"]) is int and 0 <= actual["crc32"] < 2**32,
                        "Original636 observed CRC is absent")
                path = canonical(str(work / "lean" / pin["relative"]))
                require(stat.S_ISREG(path.stat().st_mode) and
                        stat.S_IMODE(path.stat().st_mode) == 0o444 and
                        path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"],
                        "Restored original bytes or mode differ")
                expected_paths.add(pin["relative"])
                total += pin["bytes"]
                pair[kind + "_path"] = str(path)
                pair[kind + "_bytes"] = pin["bytes"]
            origins[module] = pair
        actual_paths = set()
        for path in (work / "lean").rglob("*"):
            canonical(str(path))
            if path.is_file():
                actual_paths.add(path.relative_to(work / "lean").as_posix())
        require(actual_paths == expected_paths and total == provider["bytes"],
                "Provider file inventory or selected total differs")
        runtime, runtime_pin = receipt["runtime_archive"], provider["runtime_archive"]
        for key in ("relative", "bytes", "sha256", "mode"):
            require(type(runtime.get(key)) is type(runtime_pin[key]) and
                    runtime[key] == runtime_pin[key], "Retained runtime identity differs")
        member, suffix = runtime["member"], runtime_pin["archive_suffix"]
        require((member == suffix or member.endswith("/" + suffix)) and
                not member.startswith("/") and os.path.normpath(member) == member and
                ".." not in Path(member).parts and "\\" not in member and
                runtime["original_work_suffix"] == suffix and
                member[:-len(suffix)] == receipt["first_observed_archive_prefix"],
                "Retained runtime does not share the original archive prefix")
        require(runtime["crc32_status"] == "FIRST_OBSERVED_IN_EXACT_ZIP" and
                type(runtime["crc32"]) is int and 0 <= runtime["crc32"] < 2**32,
                "Retained runtime observed CRC is absent")
        runtime_path = canonical(str(work / runtime_pin["relative"]))
        require(work in runtime_path.parents and stat.S_ISREG(runtime_path.stat().st_mode) and
                stat.S_IMODE(runtime_path.stat().st_mode) == 0o444 and
                runtime_path.stat().st_size == runtime_pin["bytes"] and
                sha(runtime_path) == runtime_pin["sha256"],
                "Retained runtime ZIP bytes or mode differ")
        evidence[name] = {
            "receipt_path": str(work / provider["receipt_file"]),
            "receipt_sha256": receipt_digest, "member_manifest_sha256": member_digest,
            "pairs": len(members), "bytes": total,
            "source_object_inventory": inspect_pairs(work / "lean", expected_rows),
            "runtime_archive_path": str(runtime_path),
            "runtime_archive": runtime,
        }
    require(len(origins) == catalog["union_pairs"] == 319, "Provider union differs")
    return origins, evidence


def inspect_sources(packet, root, targets):
    rows = []
    for target in targets:
        original = canonical(str(packet / target["source_file"]))
        staged = canonical(str(root / (target["module"].replace(".", "/") + ".lean")))
        for path in (original, staged):
            require(path.is_file() and path.stat().st_size == target["source_bytes"] and
                    sha(path) == target["source_sha256"], "New target source differs")
        require(stat.S_IMODE(staged.stat().st_mode) == 0o444, "New source is not readonly")
        rows.append({"module": target["module"], "sha256": target["source_sha256"],
                     "bytes": target["source_bytes"], "staged_path": str(staged)})
    return rows


def inspect_completed(root, completed):
    rows = []
    for result in completed:
        path = canonical(str(root / (result["module"].replace(".", "/") + ".olean")))
        require(path.is_file() and stat.S_IMODE(path.stat().st_mode) == 0o444 and
                path.stat().st_size == result["object_bytes"] and
                sha(path) == result["object_sha256"], "A new verified predecessor object changed")
        rows.append({"module": result["module"], "object_sha256": result["object_sha256"],
                     "object_bytes": result["object_bytes"], "object_path": str(path)})
    return rows


def validate_authority(plan, core, closure):
    authority = {row["module"]: row for row in core["pairs"]}
    targets, pairs = plan["targets"], closure["pairs"]
    require(core["accepted_count"] == len(core["pairs"]) == len(authority) ==
            plan["accepted_catalog_unchanged"] == 653, "Current authority cardinality differs")
    require(len(pairs) == plan["authority"]["accepted_pairs"] == 319,
            "Selected accepted closure cardinality differs")
    require(len(targets) == 40 and len({t["module"] for t in targets}) == 40 and
            sum(len(t["expected_audits"]) for t in targets) == 242,
            "Exact40 targets and242 audits required")
    emitted = set()
    for row in pairs:
        require(row["module"] in authority and row["module"] not in emitted,
                "Unknown or duplicate selected accepted module")
        for key in ("source_sha256", "object_sha256", "imports"):
            require(row[key] == authority[row["module"]][key], "Selected accepted tuple differs")
        for dependency in row["imports"]:
            if dependency.startswith("P196."):
                require(dependency in emitted, "Selected accepted closure order differs")
        emitted.add(row["module"])
    prior, reachable = set(), set()
    def visit(module):
        if not module.startswith("P196.") or module in reachable:
            return
        require(module in authority, "A target imports an unavailable accepted dependency")
        reachable.add(module)
        for child in authority[module]["imports"]:
            visit(child)
    for target in targets:
        require(target["module"] not in authority and target["module"] not in prior,
                "Accepted or duplicate target compilation is forbidden")
        for dependency in target["direct_imports"]:
            if dependency.startswith("P196.") and dependency not in prior:
                visit(dependency)
        prior.add(target["module"])
    require(reachable == emitted, "Selected319 is not the exact40-target accepted closure")
    return authority, pairs


def run(packet, work, provider_works, runtime_work):
    report = {
        "schema": "p196-native637-ordered-target-original/v1", "status": "PREFLIGHT",
        "accepted_catalog_unchanged": 653, "selected_accepted_pairs": 319,
        "provider_union_pairs": 319, "new_target_count": 40, "expected_audit_count": 242,
        "builder_call_attempts": 0, "builder_targets": [], "completed_targets": [],
        "accepted_compile_targets": [], "accepted_checker_targets": [],
        "old_gate_calls": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "automatic_catalog_append": False, "automatic_retry": False,
        "original_evidence_preserved": True,
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    output = work / "original_result.json"
    write(output, report)
    code, staged, plan, root, catalog, authority = 2, False, None, None, None, None
    active, active_output = None, None
    try:
        plan, _ = read_json(packet / "target_plan.json", PLAN_SHA)
        core, _ = read_json(packet / plan["authority"]["core_file_in_packet"], CORE_SHA)
        closure, closure_digest = read_json(packet / plan["authority"]["closure_file"],
                                           plan["authority"]["closure_sha256"])
        catalog, catalog_digest = read_json(packet / plan["provider_catalog"]["file"],
                                           plan["provider_catalog"]["sha256"])
        authority, pairs = validate_authority(plan, core, closure)
        report.update(plan_sha256=PLAN_SHA, core_sha256=CORE_SHA,
                      closure_sha256=closure_digest, provider_catalog_sha256=catalog_digest)
        origins, evidence = verify_providers(packet, plan, provider_works, catalog, authority)
        report["provider_evidence_before"] = evidence
        selected = {r["module"] for r in pairs}
        require(selected <= set(origins) and
                sorted(set(origins) - selected) == sorted(catalog["excluded_superset_modules"]) and
                len(set(origins) - selected) == 0, "Exact provider selection differs")
        selected_bytes = sum(origins[m]["source_bytes"] + origins[m]["object_bytes"]
                             for m in selected)
        require(selected_bytes == plan["provider_catalog"]["selected_bytes"] == 232051416,
                "Selected staging byte total differs")
        report["excluded_provider_modules"] = sorted(set(origins) - selected)
        report["selected_staging_bytes"] = selected_bytes
        runtime, runtime_digest = read_json(runtime_work / "runtime_restoration_receipt.json")
        require(runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
                runtime["zip_sha256"] == plan["runtime"]["zip_sha256"] and
                runtime["installer_sha256"] == plan["runtime"]["installer_sha256"],
                "Runtime restoration is not the exact PASS")
        require(runtime["new_job"] == report["new_job"], "Runtime belongs to another job")
        require(runtime["download_attempts"] == 0 and
                runtime["runtime_transport"] == "ORIGINAL636_PROVIDER_SAVED_RUNTIME_ZIP" and
                runtime["provider_receipt_sha256"] ==
                    evidence["original636"]["receipt_sha256"] and
                runtime["runtime_archive_path"] ==
                    evidence["original636"]["runtime_archive_path"],
                "Runtime was not restored from this exact provider receipt and ZIP")
        installed, _ = read_json(Path(plan["runtime"]["install_receipt"]),
                                 runtime["installer_receipt_sha256"])
        require(installed["installation_verified"] is True and
                installed["files_manifest_sha256"] == plan["runtime"]["manifest_sha256"],
                "Installed runtime evidence differs")
        for key in ("compiler_calls", "checker_calls", "runtime_builds",
                    "accepted_rebuilds", "accepted_replays"):
            require(type(runtime[key]) is int and runtime[key] == 0,
                    "Runtime restoration executed a tool or proof")
        report["runtime_restoration_sha256"] = runtime_digest
        report["tools_before"] = tools_unchanged(plan)
        report["memory_available_before_staging"] = memory_available()
        require(report["memory_available_before_staging"] >=
                plan["resources"]["pre_build_memory_available_bytes"],
                "Insufficient real memory for the unchanged process cap")
        root = work / "lean"
        root.mkdir()
        report["status"] = "SELECTED319_STAGING_STARTED"
        write(output, report)
        for row in pairs:
            for kind, suffix in (("source", ".lean"), ("object", ".olean")):
                relative = row["module"].replace(".", "/") + suffix
                copy_new(Path(origins[row["module"]][kind + "_path"]), root / relative)
        report["staged_pairs_before"] = inspect_pairs(root, pairs)
        actual_staged = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        expected_staged = {r["module"].replace(".", "/") + ext
                           for r in pairs for ext in (".lean", ".olean")}
        require(actual_staged == expected_staged and len(actual_staged) == 638,
                "Staged workspace contains inputs outside selected319")
        for target in plan["targets"]:
            original_source = canonical(str(packet / target["source_file"]))
            require(packet in original_source.parents and original_source.is_file() and
                    sha(original_source) == target["source_sha256"] and
                    original_source.stat().st_size == target["source_bytes"],
                    "Pinned new source differs")
            imports = re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",
                                 original_source.read_text(), re.MULTILINE)
            require(imports == target["direct_imports"], "New source imports differ")
            destination = root / (target["module"].replace(".", "/") + ".lean")
            require(not os.path.lexists(destination.with_suffix(".olean")),
                    "A new target object already exists")
            copy_new(original_source, destination)
        staged = True
        report["sources_before"] = inspect_sources(packet, root, plan["targets"])
        helper_path = packet / plan["builder"]["file"]
        require(sha(helper_path) == plan["builder"]["sha256"], "Trusted builder differs")
        saved_argv = sys.argv
        try:
            sys.argv = [str(helper_path)]
            spec = importlib.util.spec_from_file_location("p196_ordered_target_trusted_builder",
                                                         helper_path)
            builder = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(builder)
        finally:
            sys.argv = saved_argv
        builder.ROOT = root
        builder.RUNTIME = Path(plan["runtime"]["root"])
        builder.LEAN = Path(plan["runtime"]["lean"])
        builder.CHECKER = Path(plan["runtime"]["checker"])
        builder.ENV = dict(os.environ, LEAN_PATH=str(root),
                           LEAN_SYSROOT=plan["runtime"]["lean_sysroot"], LEAN_NUM_THREADS="1")
        builder.ENV.pop("P196_GITHUB_TOKEN", None)
        builder.ENV.pop("GITHUB_TOKEN", None)
        os.environ["P196_BUILD_CPU_SLOT"] = "0"
        affinity = sorted(os.sched_getaffinity(0))
        require(affinity, "No available CPU")
        report["builder_sha256"] = plan["builder"]["sha256"]
        report["builder_globals"] = {
            "ROOT": str(root), "RUNTIME": str(builder.RUNTIME), "LEAN": str(builder.LEAN),
            "CHECKER": str(builder.CHECKER), "LEAN_PATH": builder.ENV["LEAN_PATH"],
            "LEAN_SYSROOT": builder.ENV["LEAN_SYSROOT"], "LEAN_NUM_THREADS": "1",
            "cpu": affinity[0],
        }
        for index, target in enumerate(plan["targets"]):
            require(len(report["completed_targets"]) == index,
                    "A predecessor lacks its original compile and checker success")
            require(inspect_pairs(root, pairs) == report["staged_pairs_before"] and
                    inspect_sources(packet, root, plan["targets"]) == report["sources_before"] and
                    tools_unchanged(plan) == report["tools_before"] and
                    sha(helper_path) == plan["builder"]["sha256"],
                    "Bound inputs changed before a new target")
            prior_objects = inspect_completed(root, report["completed_targets"])
            available_memory = memory_available()
            require(available_memory >= plan["resources"]["pre_build_memory_available_bytes"],
                    "Insufficient real memory for the unchanged process cap")
            source = root / (target["module"].replace(".", "/") + ".lean")
            require(not os.path.lexists(source.with_suffix(".olean")) and
                    not (root / "verification" / target["module"].replace(".", "_")).exists(),
                    "New target or original receipt already exists")
            target_directory = work / "targets" / str(index + 1).zfill(2)
            target_directory.mkdir(parents=True)
            active_output = target_directory / "original_result.json"
            active = {
                "schema": "p196-native637-new-target-original/v1",
                "status": "BUILDER_STARTED_OUTCOME_PENDING", "position": index + 1,
                "module": target["module"], "source_sha256": target["source_sha256"],
                "accepted_catalog_unchanged": 653, "selected_accepted_pairs": 319,
                "new_predecessor_objects": prior_objects,
                "memory_available_before_build": available_memory,
                "expected_audits": target["expected_audits"],
                "automatic_retry": False, "new_job": report["new_job"],
            }
            report["builder_call_attempts"] = index + 1
            report["builder_targets"].append(target["module"])
            report["active_target"] = active
            report["status"] = "ORIGINAL_TARGET_STARTED_OUTCOME_PENDING"
            write(active_output, active)
            write(output, report)
            try:
                builder.build(target["module"])
                original, location = original_receipt(root, target["module"])
                require(original is not None, "Original native receipt absent")
                result = verify_success(dict(plan, target=target), root, source, original)
                object_path = Path(result["object_path"])
                object_path.chmod(0o444)
                require(inspect_pairs(root, pairs) == report["staged_pairs_before"] and
                        inspect_sources(packet, root, plan["targets"]) == report["sources_before"] and
                        inspect_completed(root, report["completed_targets"]) == prior_objects and
                        tools_unchanged(plan) == report["tools_before"],
                        "A bound input changed during the original target")
                active.update(result)
                active.update(status="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING",
                              original_builder_receipt=location,
                              original_builder_result=original,
                              accepted_inputs_sources_tools_predecessors_unchanged=True)
                write(active_output, active)
                report["completed_targets"].append(active)
                inspect_completed(root, report["completed_targets"])
                report["status"] = "VERIFIED_NEW_PREFIX_RETAINED"
                report["active_target"] = None
                write(output, report)
                active, active_output = None, None
            except BaseException as error:
                active.update(status="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED",
                              error={"type": type(error).__name__, "detail": str(error)})
                raise
        require(len(report["completed_targets"]) == report["builder_call_attempts"] == 40 and
                sum(len(r["axioms"]) for r in report["completed_targets"]) == 242,
                "Incomplete40-target originals")
        report["status"] = "PASS_40_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"
        code = 0
    except BaseException as error:
        report.update(status="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED",
                      error={"type": type(error).__name__, "detail": str(error)})
    finally:
        if active is not None:
            try:
                original, location = original_receipt(root, active["module"])
                if original is not None:
                    active["original_builder_receipt"] = location
                    active["original_builder_result"] = original
            except BaseException as error:
                active["receipt_observation_error"] = {
                    "type": type(error).__name__, "detail": str(error)}
            report["active_target"] = active
            if active_output is not None:
                write(active_output, active)
        if plan is not None and "provider_evidence_before" in report:
            try:
                _, after = verify_providers(packet, plan, provider_works, catalog, authority)
                report["provider_evidence_after"] = after
                require(after == report["provider_evidence_before"],
                        "A restored provider input or receipt changed")
                report["all319_provider_pairs_runtime_zip_and_receipts_unchanged"] = True
            except BaseException as error:
                report.update(status="FAILED_POST_BINDING_EVIDENCE_RETAINED",
                              provider_post_error={"type": type(error).__name__, "detail": str(error)})
                code = 2
        if staged:
            try:
                report["staged_pairs_after"] = inspect_pairs(root, pairs)
                report["sources_after"] = inspect_sources(packet, root, plan["targets"])
                report["tools_after"] = tools_unchanged(plan)
                report["completed_objects_after"] = inspect_completed(root, report["completed_targets"])
                require(report["staged_pairs_after"] == report["staged_pairs_before"] and
                        report["sources_after"] == report["sources_before"] and
                        report["tools_after"] == report["tools_before"] and
                        sha(packet / plan["builder"]["file"]) == plan["builder"]["sha256"],
                        "A staged input, source, runtime tool or builder changed")
                for target in plan["targets"][report["builder_call_attempts"]:]:
                    require(not os.path.lexists(root / (target["module"].replace(".", "/") + ".olean")),
                            "An unattempted target object exists")
                report["all319_and40_sources_tools_and_verified_prefix_unchanged"] = True
            except BaseException as error:
                report.update(status="FAILED_POST_BINDING_EVIDENCE_RETAINED",
                              staged_post_error={"type": type(error).__name__, "detail": str(error)})
                code = 2
        write(output, report)
        print(json.dumps({
            "schema": report["schema"], "status": report["status"],
            "accepted_catalog_unchanged": report["accepted_catalog_unchanged"],
            "selected_accepted_pairs": 319, "provider_union_pairs": 319,
            "plan_sha256": report.get("plan_sha256"),
            "core_sha256": report.get("core_sha256"),
            "closure_sha256": report.get("closure_sha256"),
            "provider_catalog_sha256": report.get("provider_catalog_sha256"),
            "builder_call_attempts": report["builder_call_attempts"],
            "builder_targets": report["builder_targets"],
            "completed_targets": report["completed_targets"],
            "active_target": report.get("active_target"),
            "tools_before": report.get("tools_before"),
            "tools_after": report.get("tools_after"),
            "all319_provider_pairs_runtime_zip_and_receipts_unchanged":
                report.get("all319_provider_pairs_runtime_zip_and_receipts_unchanged"),
            "all319_and40_sources_tools_and_verified_prefix_unchanged":
                report.get("all319_and40_sources_tools_and_verified_prefix_unchanged"),
            "original_result_path": str(output),
            "original_result_sha256": sha(output),
            "root_intake_pending": True, "automatic_catalog_append": False,
        }, sort_keys=True), flush=True)
    return code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True)
    parser.add_argument("--copy636-work", required=True)
    parser.add_argument("--copy614-work", required=True)
    parser.add_argument("--runtime-work", required=True)
    args = parser.parse_args()
    packet = canonical(str(Path(__file__).absolute().parent))
    work = canonical(args.work)
    runtime_work = canonical(args.runtime_work)
    provider_works = {"original636": canonical(args.copy636_work),
                      "original614": canonical(args.copy614_work)}
    plan, _ = read_json(packet / "target_plan.json", PLAN_SHA)
    input_roots = [canonical(str(packet.parent / p["packet_directory"]))
                   for p in plan["providers"]]
    paths = [packet, work, runtime_work, *provider_works.values(),
             Path("/dev/shm/p196-native-runtime36"), *input_roots]
    for i, a in enumerate(paths):
        for b in paths[i + 1:]:
            require(a != b and a not in b.parents and b not in a.parents,
                    "Input, provider, runtime and output roots must be disjoint")
    require(not work.exists() and work.parent.is_dir(), "Fresh native work required")
    require(runtime_work.is_dir() and all(p.is_dir() for p in provider_works.values()),
            "Input preparation is absent")
    work.mkdir(mode=0o700)
    return run(packet, work, provider_works, runtime_work)


if __name__ == "__main__":
    raise SystemExit(main())
