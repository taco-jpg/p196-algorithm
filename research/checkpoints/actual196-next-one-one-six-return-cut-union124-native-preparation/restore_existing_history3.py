#!/usr/bin/env python3
"""Restore three exact accepted providers from already published Git evidence.
No original endpoint, network, compiler, replay, ledger, or ref operation.
The original canonical Prefix trace is retained as evidence only.
"""
from pathlib import Path, PurePosixPath
import hashlib, io, json, math, stat, tarfile, zipfile

MODULES = ("P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile", "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction", "P196.Prefix10171.Branch1279.PhysicalTransport",)
FOUNDATION = "P196.Foundations.LychrelDigitSums"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAX_OBJECT_BYTES = 4194304
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 8388608
MAX_PREFIX_ARCHIVE_BYTES = 8388608
MAX_PREFIX_EXPANDED_BYTES = 20971520
MAX_PREFIX_ENTRY_BYTES = 16777216
MAX_PREFIX_MEMBERS = 256
MAX_PHYSICAL_ARCHIVE_BYTES = 1048576
MAX_PHYSICAL_EXPANDED_BYTES = 4194304
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
PLAN_PIN = {"bytes":125378,"sha256":"f62c5bfa3e22f9c417ed47d5618b0c0cf3e726ac31b9304f621a05ea74c5a5ea","git_blob":"3907b3b8ce941eb107d64c3fd075d2761e52f432"}
BASE_UNION_PIN = {"bytes":443865,"sha256":"35e9cb74c0f8f435657bee6c0dbb5aba95a9f6d8e3759c75e18f1efd00ff797f","git_blob":"e2d6d791af9a353d38e9217c7f46c9074cf10310"}
COMPLETE_UNION_PIN = {"bytes":481771,"sha256":"7d4dd90f5578ff1900b85a9ffe94152f3a9908dcd4505100184e998e54666ff5","git_blob":"8fd66fd2cce35274e765ee555a8cb4a54621da47"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates)

def read_pinned(path, expected):
    require(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= MAX_METADATA_BYTES, "Metadata cap")
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"], "Metadata file")
    data = path.read_bytes()
    require(pins(data) == expected, "Metadata pin")
    return parse(data)

def module_path(module, suffix):
    require(module in MODULES, "Unselected provider path")
    value = module.replace(".", "/") + suffix
    path = PurePosixPath(value)
    require(str(path) == value and not path.is_absolute() and ".." not in path.parts, "Provider path")
    return path

def write_new(path, data):
    require(not path.exists() and not path.is_symlink(), "Refuse overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in path.parents), "Symlink destination")
    with path.open("xb") as handle:
        handle.write(data)

def pair(data):
    return {"bytes": len(data), "sha256": sha(data)}

def pin_fields(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}

def safe_relative(value):
    require(isinstance(value, str) and value and "\\" not in value and "\0" not in value, "Relative path encoding")
    path = PurePosixPath(value)
    require(str(path) == value and not path.is_absolute() and ".." not in path.parts and "." not in path.parts, "Relative path")
    return path

def actual_imports(source):
    return [line.strip()[7:] for line in source.decode("utf-8").splitlines() if line.strip().startswith("import ")]

def verify_foundation(context, base, expected):
    require(FOUNDATION in base and base[FOUNDATION]["accepted_key"] == expected["accepted_key"], "Missing or substituted existing Foundation")
    for role, suffix in (("source", ".lean"), ("object", ".olean")):
        require(base[FOUNDATION][role] == expected[role], "Foundation identity substitution")
        path = context / (FOUNDATION.replace(".", "/") + suffix)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected[role]["bytes"], "Existing Foundation file")
        require(pair(path.read_bytes()) == expected[role], "Existing Foundation bytes")

def read_cache(cache, origin, cap):
    require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Origin byte cap")
    data = cache.read(origin, cap)
    require(pins(data) == pin_fields(origin), "Exact published origin bytes")
    return data

def standalone_members(p, base, by, context, cache):
    module = MODULES[0]
    require(p["module"] == module and p["accepted_key"] is None and by[module]["accepted_key"] is None, "Standalone authority")
    total = 0
    member_roles = {"source", "object", "audit", "accepted_record", "dependency_context", "run_identity", "artifact_bindings", "compile_receipt", "replay_receipt", "audit_receipt"}
    require(set(p["members"]) == member_roles, "Exact member role set")
    members = {}
    for role in sorted(member_roles):
        origin = p["members"][role]
        require(origin["commit"] == p["carrier_commit"], "Mixed original carrier")
        cap = MAX_OBJECT_BYTES if role == "object" else MAX_METADATA_BYTES
        require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Member size cap")
        data = cache.read(origin, cap)
        require(pins(data) == {key: origin[key] for key in ("bytes", "sha256", "git_blob")}, "Full original member pin")
        total += len(data)
        require(total <= MAX_TOTAL_BYTES, "Selected member aggregate cap")
        members[role] = data
    record = parse(members["accepted_record"])
    require(record == p["accepted_record"], "Saved accepted record changed")
    require(record["status"] == "STANDALONE_ACCEPTED_MODULE" and record["module"] == module, "Original acceptance")
    require(record["source_bytes"] == len(members["source"]) and record["source_sha256"] == sha(members["source"]), "Accepted source")
    require(record["object"] == {"bytes": len(members["object"]), "sha256": sha(members["object"])}, "Accepted object")
    require(record["endpoints"] == p["endpoints"] == p["full_type"]["endpoints"] and
        record["explicit_imported_types"] == len(record["endpoints"]), "All original endpoints")
    require(set(p["full_type"]["full_public_types"]) == set(record["endpoints"]) and
        p["full_type"]["full_public_types"] == p["full_type"]["full_expanded_types"], "Complete original full-type equality")
    require(set(record["observed_axioms"]) == set(record["endpoints"]) and all(set(v) <= ALLOWED for v in record["observed_axioms"].values()), "Original axiom contract")
    require(record["canonical_replay_key"] is None and record["trace"] is None and record["canonical_verifier_invoked"] is False and record["ledger_written"] is False, "Canonical authority")
    require(record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0, "No old proof credit")
    identity = parse(members["run_identity"])
    require(identity == p["run_identity"] and identity["source_commit"] == record["source_commit"] and identity["github_run_attempt"] == "1" and identity["github_job"] == "standalone" and identity["mode"] == "standalone", "Original identity")
    require(identity["canonical_ledger_written"] is False and identity["canonical_verifier_invoked"] is False, "Original mutation flags")
    artifact = parse(members["artifact_bindings"])
    require(artifact["head"] == record["source_commit"] and artifact["mode"] == "standalone", "Original artifact head")
    for role in member_roles - {"artifact_bindings"}:
        original_member = p["members"][role]["original_member"]
        require(artifact["files"][original_member] == {"bytes": len(members[role]), "sha256": sha(members[role])}, "Original artifact member")
    dependency = parse(members["dependency_context"])
    require(sha(members["dependency_context"]) == record["dependency_context_sha256"] and dependency == p["dependency_context"], "Original context")
    require(dependency["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dependency["head"] == record["source_commit"] and dependency["mode"] == "standalone", "Original context identity")
    require(dependency["old_builds"] == dependency["old_replays"] == dependency["new_tool_builds"] == 0 and dependency["lake_trace_synthesized"] is False and dependency["ledger_written"] is False, "Original context execution")
    require(dependency["toolchain"]["checker"]["sha256"] == record["checker"]["sha256"] == CHECKER_SHA and dependency["toolchain"]["lean"]["sha256"] == LEAN_SHA, "Exact original runtime")
    imports = [line.strip()[7:] for line in members["source"].decode("utf-8").splitlines() if line.strip().startswith("import ")]
    require(imports == p["imports"] == by[module]["imports"], "Exact source imports")
    for dep in imports:
        require(dep in base and dep in dependency["dependencies"], "Missing accepted direct import")
        for role in ("source", "object"):
            require(dependency["dependencies"][dep][role] == base[dep][role], "Original/current direct dependency identity")
            suffix = ".lean" if role == "source" else ".olean"
            dep_path = context / (dep.replace(".", "/") + suffix)
            require(dep_path.is_file() and not dep_path.is_symlink(), "Dependency file")
            data = dep_path.read_bytes()
            require({"bytes": len(data), "sha256": sha(data)} == base[dep][role], "Actual dependency bytes")
    stages = {"compile": "compile_receipt", "replay": "replay_receipt", "audit": "audit_receipt"}
    require(len(record["stage_receipts"]) == 3, "Three original stages")
    require({r["name"].split("-")[1] for r in record["stage_receipts"]} == set(stages), "Exact stage kinds")
    for receipt in record["stage_receipts"]:
        kind = receipt["name"].split("-")[1]
        role = stages[kind]
        raw = members[role]
        stage = parse(raw)
        saved = [row for row in p["saved_stage_records"] if row["kind"] == kind]
        require(len(saved) == 1, "Unique saved original stage")
        expected_stage = dict(saved[0])
        if "name" in expected_stage:
            require(expected_stage.pop("name") == receipt["name"], "Saved receipt name metadata")
        require(stage == expected_stage, "Complete original stage equality")
        require(p["members"][role]["original_member"] == "stages/" + receipt["name"] + ".json", "Exact stage member")
        require(receipt["sha256"] == sha(raw) and receipt["status"] == stage["status"] == "PASS", "Saved original stage")
        require(stage["module"] == module and stage["kind"] == kind and stage["returncode"] == 0, "Stage identity")
        require(stage["failure"] is None and stage["timed_out"] is False and stage["interrupted"] is False and stage["warning_seen"] is False, "Stage failure")
        require(stage["dependency_context_sha256"] == record["dependency_context_sha256"], "Stage context")
        require(stage["source_hashes_before"] == stage["source_hashes_after"] and stage["source_hashes_after"][module] == record["source_sha256"], "Stage source invariance")
        require(stage["object_hashes_after"][module] == record["object"], "Stage exact object")
        if kind == "compile":
            require(stage["object_hashes_before"][module] is None, "Original clean compile")
        else:
            require(stage["object_hashes_before"] == stage["object_hashes_after"], "Original same-object stage")
        require(set(stage["direct_dependency_bindings"]) == set(imports), "Exact direct dependency set")
        for dep in imports:
            require(stage["direct_dependency_bindings"][dep] == base[dep]["object"], "Stage current dependency")
    return members, total

def prefix_members(here, evidence, p, base):
    archive = here / safe_relative(p["archive_file"])
    require(archive.is_file() and not archive.is_symlink() and archive.stat().st_size == p["archive"]["bytes"], "Prefix archive file")
    require(archive.stat().st_size <= MAX_PREFIX_ARCHIVE_BYTES, "Prefix compressed cap")
    raw = archive.read_bytes()
    require(pins(raw) == pin_fields(p["archive"]), "Exact existing Prefix archive")
    inventory = read_pinned(here / safe_relative(p["inventory_file"]), p["inventory_pin"])
    require(inventory == p["inventory"] and len(inventory) == 66, "Original Prefix inventory")
    require(sum(value["bytes"] for value in inventory.values()) == 17287818, "Original inventory byte total")
    bodies = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive_handle:
        entries = archive_handle.getmembers()
        require(len(entries) <= MAX_PREFIX_MEMBERS, "Prefix archive member cap")
        names = {}
        expanded = 0
        for item in entries:
            name = item.name.rstrip("/") if item.isdir() else item.name
            safe_relative(name)
            require(name not in names, "Duplicate Prefix archive member")
            require(item.isfile() or item.isdir(), "Prefix archive link or special member")
            require(type(item.size) is int and 0 <= item.size <= MAX_PREFIX_ENTRY_BYTES, "Prefix archive entry cap")
            require(not item.isdir() or item.size == 0, "Prefix directory content")
            expanded += item.size
            require(expanded <= MAX_PREFIX_EXPANDED_BYTES, "Prefix expanded cap")
            names[name] = item
        require(set(inventory) <= set(names), "Missing original Prefix inventory member")
        for name, expected in inventory.items():
            safe_relative(name)
            item = names[name]
            require(item.isfile() and item.size == expected["bytes"], "Original Prefix member size")
            handle = archive_handle.extractfile(item)
            require(handle is not None, "Original Prefix member stream")
            data = handle.read(expected["bytes"] + 1)
            require(pair(data) == expected, "Original Prefix member hash")
            bodies[name] = data
    accepted = parse(bodies["acceptance.json"])
    dependency = parse(bodies["dependency-acceptance.json"])
    report = parse(bodies["verification.json"])
    require(accepted["status"] == report["status"] == "passed", "Original Prefix acceptance")
    require(accepted["source_commit"] == report["source_commit"] == p["archive_source_commit"], "Original archive authority")
    require(report["toolchain"] == TOOLCHAIN and accepted["prefix_key"] == dependency["prefix_key"] == p["accepted_key"], "Original Prefix canonical key")
    require(accepted["foundation_key"] == base[FOUNDATION]["accepted_key"], "Original Foundation canonical key")
    require(dependency["status"] == "freshly-checked-regeneration" and dependency["new_mathematical_credit"] == 0 and
        dependency["ledger_manually_changed"] is False, "Original Prefix regeneration record")
    require(all(set(value) <= ALLOWED for value in dependency["observed_axioms"].values()), "Original Prefix axioms")
    selected = {}
    for role in ("source", "object", "trace"):
        expected = p[role]
        data = bodies[expected["member"]]
        require(pair(data) == {key: expected[key] for key in ("bytes", "sha256")}, "Selected Prefix bytes")
        require(dependency[role + "_sha256"] == expected["sha256"], "Original Prefix role binding")
        selected[role] = data
    require(sha(TOOLCHAIN.encode("ascii") + selected["object"] + selected["trace"]) == p["accepted_key"], "Original object/trace key")
    require(actual_imports(selected["source"]) == p["imports"] == [FOUNDATION], "Prefix direct imports")
    trace_path = evidence / "original-import-traces" / (MODULES[1] + ".trace")
    write_new(trace_path, selected["trace"])
    return selected, {"archive": pin_fields(p["archive"]), "original_inventory_members": 66,
        "original_inventory_bytes": 17287818, "archive_members_observed": len(entries),
        "archive_expanded_bytes": expanded, "canonical_key": p["accepted_key"],
        "canonical_key_recomputed_from_original_bytes": True, "trace_kept_as_evidence_only": True,
        "canonical_report_complete_body_read_claimed": False}

def physical_members(cache, p, base):
    raw = read_cache(cache, p["archive"], MAX_PHYSICAL_ARCHIVE_BYTES)
    inventory = p["portable_inventory"]
    require(len(p["full_inventory"]) == 47 and len(inventory) == 43, "Physical inventory cardinality")
    require(set(p["full_inventory"]) - set(inventory) == set(p["excluded_original_members"]) and
        len(p["excluded_original_members"]) == 4, "Exact portable Foundation/report exclusions")
    require(all(p["full_inventory"][name] == expected for name, expected in inventory.items()), "Portable inventory retains original pins")
    require(sum(expected["bytes"] for expected in inventory.values()) == 2172910, "Physical expanded byte total")
    selected = {}
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        entries = archive.infolist()
        require(len(entries) == 43 and len({item.filename for item in entries}) == 43, "Physical exact ZIP member count")
        require({item.filename for item in entries} == set(inventory), "Physical exact portable member set")
        expanded = 0
        for item in entries:
            safe_relative(item.filename)
            mode = (item.external_attr >> 16) & 0o170000
            require(not item.is_dir() and mode in (0, stat.S_IFREG), "Physical regular members only")
            require(not (item.flag_bits & 1) and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "Physical ZIP encoding")
            expected = inventory[item.filename]
            require(type(item.file_size) is int and item.file_size == expected["bytes"], "Physical ZIP declared size")
            expanded += item.file_size
            require(expanded <= MAX_PHYSICAL_EXPANDED_BYTES, "Physical expanded cap")
            with archive.open(item, "r") as stream:
                data = stream.read(expected["bytes"] + 1)
            require(pair(data) == expected, "Physical original member hash")
            if item.filename in p["selected_members"]:
                selected[item.filename] = data
    require(len(selected) == len(p["selected_members"]) == 6, "Exact six selected Physical members")
    for name, expected in p["selected_members"].items():
        require(pair(selected[name]) == {key: expected[key] for key in ("bytes", "sha256")}, "Selected Physical byte identity")
    source = selected[p["source"]["member"]]
    obj = selected[p["object"]["member"]]
    audit = selected["sources/Audit01.lean"]
    require(actual_imports(source) == p["imports"] == [FOUNDATION], "Physical direct imports")
    require(pair(audit) == p["audit_pin"], "Complete original Physical audit")
    intake = p["original_intake"]
    require(intake["run"] == p["original_run"]["run_id"] and intake["job"]["id"] == p["original_run"]["job_id"] and
        intake["job"]["conclusion"] == "success" and
        intake["artifact"]["workflow_run"]["head_sha"] == p["source_origin"]["commit"], "Original Physical producing run")
    require(intake["portable"] == pin_fields(p["archive"]), "Original Physical portable archive identity")
    summary = p["summary"]
    require(summary == p["original_intake"]["acceptance"] and summary["status"] == "PASSED_TARGET_ONLY" and
        summary["scope"] == "TARGET_ONLY" and summary["source_commit"] == p["source_origin"]["commit"], "Physical original target-only acceptance")
    require(summary["dependency_rebuilds"] == summary["dependency_replays"] == 0, "Original Physical dependency reuse")
    require(summary["plan_sha256"] == p["producer_plan_pin"]["sha256"] and p["producer_plan"]["toolchain"] == TOOLCHAIN, "Original Physical producer plan")
    target_plan = p["producer_plan"]["targets"][1]
    require(target_plan == p["producer_target"] and target_plan["module"] == MODULES[2] and
        "reuse_compiled" not in target_plan and "reuse_replay" not in target_plan, "Physical original non-reuse target")
    require(target_plan["sha256"] == sha(source) and target_plan["bytes"] == len(source) and
        target_plan["audit_sha256"] == sha(audit), "Physical original source/audit plan")
    target_rows = [row for row in summary["targets"] if row["module"] == MODULES[2]]
    require(len(target_rows) == 1, "Unique Physical accepted target")
    target = target_rows[0]
    require(target["status"] == "PASSED" and target["source_sha256"] == sha(source) and
        target["object_sha256"] == sha(obj), "Physical accepted source/object")
    require(set(target["axioms"]) == set(target_plan["endpoints"]) and len(target["axioms"]) == 9 and
        all(set(value) <= ALLOWED for value in target["axioms"].values()), "All nine original audited Physical endpoints")
    dependency = p["producer_plan"]["dependency"]
    require(dependency["module"] == FOUNDATION and dependency["source_sha256"] == base[FOUNDATION]["source"]["sha256"] and
        dependency["object_sha256"] == base[FOUNDATION]["object"]["sha256"] and
        dependency["replay_key"] == base[FOUNDATION]["accepted_key"], "Original/current Physical Foundation")
    common = None
    stages = {}
    for kind in ("compile", "replay", "audit"):
        stage = parse(selected["evidence/01-" + kind + ".json"])
        require(set(stage) == {"command", "cwd", "returncode", "elapsed_seconds", "stdout_sha256", "stderr_sha256", "limits"}, "Original Physical receipt schema")
        require(type(stage["returncode"]) is int and stage["returncode"] == 0, "Original Physical stage return")
        require(type(stage["elapsed_seconds"]) in (int, float) and math.isfinite(stage["elapsed_seconds"]) and
            0 <= stage["elapsed_seconds"] <= 60, "Original Physical stage time")
        require(stage["limits"] == {"address_bytes": 2147483648, "stack_bytes": 67108864, "cpu_seconds": 60, "threads": 1}, "Original Physical stage limits")
        require(all(isinstance(stage[key], str) and len(stage[key]) == 64 and
            all(c in "0123456789abcdef" for c in stage[key]) for key in ("stdout_sha256", "stderr_sha256")), "Original stream hash metadata")
        cwd = stage["cwd"]
        require(isinstance(cwd, str) and PurePosixPath(cwd).is_absolute() and str(PurePosixPath(cwd)) == cwd, "Original Physical source root")
        require(common is None or cwd == common, "Original Physical shared root")
        common = cwd
        command = stage["command"]
        require(isinstance(command, list) and all(isinstance(value, str) for value in command), "Original Physical command")
        if kind == "compile":
            require(len(command) == 8 and command[0].endswith("/bin/lean") and
                command[1:5] == ["-j1", "-s65536", "-DwarningAsError=true", "--root=" + cwd] and
                command[5] == "-o" and command[6].endswith("/" + MODULES[2].replace(".", "/") + ".olean") and
                command[7] == cwd + "/" + MODULES[2].replace(".", "/") + ".lean", "Original Physical strict compile")
        elif kind == "replay":
            require(len(command) == 3 and command[0].endswith("/lean4checker") and
                command[1:] == ["--verbose", MODULES[2]], "Original Physical exact replay")
        else:
            require(len(command) == 6 and command[0].endswith("/bin/lean") and
                command[1:5] == ["-j1", "-s65536", "-DwarningAsError=true", "--root=" + cwd] and
                command[5] == cwd + "/Audit01.lean", "Original Physical full audit")
        stages[kind] = {"bytes": len(selected["evidence/01-" + kind + ".json"]),
            "sha256": sha(selected["evidence/01-" + kind + ".json"]), "returncode": 0}
    return {"source": source, "object": obj}, {"archive": pin_fields(p["archive"]),
        "portable_members": 43, "original_inventory_members": 47, "expanded_bytes": expanded,
        "selected_members": 6, "original_stage_receipts": stages, "canonical_key": None,
        "original_audited_endpoint_count": 9, "stdout_stderr_bodies_used_for_new_acceptance": False}

def restore(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    plan = read_pinned(here / "EXTRA_EXISTING_HISTORY3_PLAN.json", PLAN_PIN)
    original = read_pinned(here / "PROVIDER_UNION111.json", BASE_UNION_PIN)
    union = read_pinned(here / "PROVIDER_UNION114.json", COMPLETE_UNION_PIN)
    require(plan["schema"] == "p196-next8-existing-history3-restoration-plan-v1" and
        plan["status"] == "VERIFIED_EXISTING_TRANSPORT_BINDINGS", "Ready existing-three plan")
    require(plan["module_order"] == list(MODULES) and plan["base_union_pin"] == BASE_UNION_PIN and
        plan["complete_union_pin"] == COMPLETE_UNION_PIN, "Exact existing-three binding")
    require(plan["provider_count_before"] == 111 and plan["provider_count_after"] == 114 and
        plan["source_object_files_before"] == 222 and plan["source_object_files_added"] == 6 and
        plan["source_object_files_after"] == 228, "Exact111 plus3 boundary")
    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES, "max_metadata_bytes": MAX_METADATA_BYTES,
        "max_total_selected_bytes": MAX_TOTAL_BYTES, "max_prefix_archive_bytes": MAX_PREFIX_ARCHIVE_BYTES,
        "max_prefix_expanded_bytes": MAX_PREFIX_EXPANDED_BYTES, "max_prefix_entry_bytes": MAX_PREFIX_ENTRY_BYTES,
        "max_prefix_members": MAX_PREFIX_MEMBERS, "max_physical_archive_bytes": MAX_PHYSICAL_ARCHIVE_BYTES,
        "max_physical_expanded_bytes": MAX_PHYSICAL_EXPANDED_BYTES}, "Exact transport bounds")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] == plan["native_processes"] ==
        plan["canonical_keys_created"] == plan["context_trace_files_created"] == plan["ref_mutations"] == 0, "Data-only plan")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 111 and
        base_result["source_object_files"] == 222, "Verified111 context required")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] ==
        base_result["original_artifact_requests"] == base_result["ref_mutations"] == 0, "Base111 execution boundary")
    base = base_result["providers"]
    require(original["provider_count"] == len(original["providers"]) == len(base) == 111 and
        original["source_object_files"] == 222 and set(base) == set(original["order"]), "Exact base111 membership")
    require(union["base_union_pin"] == BASE_UNION_PIN and union["providers"][:111] == original["providers"] and
        union["order"][:111] == original["order"] and union["order"][111:] == list(MODULES), "Literal111 prefix")
    rows = union["providers"]
    by = {row["module"]: row for row in rows}
    require(len(rows) == len(by) == union["provider_count"] == 114 and union["source_object_files"] == 228, "Complete114 union")
    require(union["legacy_module_count"] == 6 and union["legacy_graft_count"] == 111, "Literal old6/111")
    for module, item in base.items():
        require(item["imports"] == by[module]["imports"], "Base111 imports")
        for role in ("source", "object"):
            require(item[role] == {key: by[module][role][key] for key in ("bytes", "sha256")}, "Base111 source/object substitution")
    require(all(module not in base and by[module]["restoration"] == "existing_history3" for module in MODULES), "Existing-three uniqueness")
    verify_foundation(context, base, plan["foundation"])
    standalone, standalone_total = standalone_members(plan["standalone"], base, by, context, cache)
    prefix, prefix_receipt = prefix_members(here, evidence, plan["prefix"], base)
    physical, physical_receipt = physical_members(cache, plan["physical"], base)
    selected = {MODULES[0]: standalone, MODULES[1]: prefix, MODULES[2]: physical}
    selected_bytes = standalone_total + sum(len(prefix[role]) for role in ("source", "object", "trace")) + plan["physical"]["selected_member_bytes"]
    require(selected_bytes == plan["measured_selected_bytes"] and selected_bytes <= MAX_TOTAL_BYTES, "Selected existing-three aggregate")
    output = {}
    for module in MODULES:
        expected = by[module]
        require(actual_imports(selected[module]["source"]) == expected["imports"] == [FOUNDATION], "Selected exact direct imports")
        installed = {}
        for role, suffix in (("source", ".lean"), ("object", ".olean")):
            data = selected[module][role]
            require(pair(data) == {key: expected[role][key] for key in ("bytes", "sha256")}, "Exact selected union bytes")
            path = context / module_path(module, suffix)
            write_new(path, data)
            path.chmod(0o444)
            installed[role] = pair(data)
        installed["imports"] = expected["imports"]
        installed["restoration"] = "existing_history3"
        installed["accepted_key"] = expected["accepted_key"]
        installed["acceptance_kind"] = expected["acceptance_kind"]
        output[module] = installed
    require(output[MODULES[0]]["accepted_key"] is None and output[MODULES[2]]["accepted_key"] is None and
        output[MODULES[1]]["accepted_key"] == plan["prefix"]["accepted_key"], "Original canonical/null-key identities")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "No trace/ledger in compilation context")
    result = {"status": "VERIFIED_EXISTING_HISTORY3_DATA_ONLY", "providers": output, "base_provider_count": 111,
        "extra_provider_count": 3, "provider_count": 114, "source_object_files": 6,
        "selected_member_bytes": selected_bytes, "prefix": prefix_receipt, "physical": physical_receipt,
        "original_artifact_requests": 0, "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "context_trace_files_created": 0, "ref_mutations": 0,
        "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_EXISTING_HISTORY3_RESULT.json", (json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    return result
