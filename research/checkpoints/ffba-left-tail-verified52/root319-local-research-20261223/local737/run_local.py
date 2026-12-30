#!/usr/bin/env python3
"""LOCAL737: exact ordered new-only gate using supplied donor bytes and a restored runtime.
No GitHub run is claimed. No download, runtime install, accepted rebuild or retry.
Root review is required before the sole explicit invocation.
"""
from pathlib import Path, PurePosixPath
import argparse
import datetime
import platform
import ast
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import zipfile
sys.dont_write_bytecode = True
BLOCK = 1024 * 1024
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def read(path):
    return json.loads(path.read_bytes())

def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    saved = sys.argv
    try:
        sys.argv = [str(path)]
        spec.loader.exec_module(module)
    finally:
        sys.argv = saved
    return module

def imports(text):
    return re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$", text, re.MULTILINE)

def memory_available():
    rows = dict(line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())
    return int(rows["MemAvailable"].split()[0]) * 1024

def identity(path):
    return {"bytes": path.stat().st_size, "sha256": digest(path)}

def inspect_pairs(root, pairs):
    found = []
    for row in pairs:
        item = {"module": row["module"]}
        for kind, extension in (("source", ".lean"), ("object", ".olean")):
            path = root / (row["module"].replace(".", "/") + extension)
            require(path.is_file() and not path.is_symlink(), "Missing accepted file")
            require(stat.S_IMODE(path.stat().st_mode) == 0o444, "Accepted file is writable")
            info = identity(path)
            require(info == {"bytes": row[kind + "_bytes"], "sha256": row[kind + "_sha256"]},
                    "Accepted bytes changed: " + row["module"])
            item[kind] = info
        found.append(item)
    return found

def copy_member(archive, suffix, destination, expected_bytes, expected_sha):
    matches = [i for i in archive.infolist() if i.filename == suffix or i.filename.endswith("/" + suffix)]
    require(len(matches) == 1, "Archive member is missing or ambiguous: " + suffix)
    info = matches[0]
    parts = PurePosixPath(info.filename).parts
    require(not info.is_dir() and not info.filename.startswith("/") and
            ".." not in parts and "." not in parts and "\\" not in info.filename and
            not (info.flag_bits & 1), "Invalid selected archive member")
    require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "Nonregular archive member")
    require(info.file_size == expected_bytes and not destination.exists(), "Copy size/destination differs")
    destination.parent.mkdir(parents=True, exist_ok=True)
    h, total = hashlib.sha256(), 0
    with archive.open(info) as incoming, destination.open("xb") as outgoing:
        for block in iter(lambda: incoming.read(BLOCK), b""):
            total += len(block)
            require(total <= expected_bytes, "Selected member exceeded pinned size")
            h.update(block)
            outgoing.write(block)
    require(total == expected_bytes and h.hexdigest() == expected_sha, "Selected member hash differs")
    destination.chmod(0o444)
    return {"member": info.filename, "bytes": total, "sha256": h.hexdigest(), "crc32": info.CRC,
            "archive_mode": info.external_attr >> 16, "archive_prefix": info.filename[:-len(suffix)],
            "destination": str(destination)}

def verify_builder(root, target, plan):
    folder = root / "verification" / target["module"].replace(".", "_")
    runs = [p for p in folder.iterdir() if p.is_dir()]
    require(len(runs) == 1, "Expected one fresh original builder directory")
    receipt_path = runs[0] / "receipt.json"
    rec = read(receipt_path)
    source = root / (target["module"].replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    require(rec["passed"] is True and rec["source_unchanged"] is True and
            rec["axiom_audit_passed"] is True, "Original builder did not pass")
    require(rec["module"] == target["module"] and rec["source"] == str(source) and
            rec["source_sha256"] == target["source_sha256"], "Original source binding differs")
    require(rec["lean_sha256"] == plan["runtime"]["lean_sha256"] and
            rec["checker_sha256"] == plan["runtime"]["checker_sha256"], "Original tool binding differs")
    require(digest(source) == digest(Path(rec["source_snapshot"])) == target["source_sha256"] and
            obj.is_file() and digest(obj) == rec["olean_sha256"], "Original snapshot/object binding differs")
    steps = rec["steps"]
    require([r["name"] for r in steps] == ["compile", "official_kernel_replay"] and
            all(type(r["exit_code"]) is int and r["exit_code"] == 0 for r in steps), "Both proof stages must pass")
    require(steps[0]["command"] == [plan["runtime"]["lean"], "-j1", "-o", str(obj), str(source)] and
            steps[1]["command"] == [plan["runtime"]["checker"], target["module"]], "Proof commands differ")
    for row in steps:
        path = Path(row["log"])
        require(path.parent == runs[0] and digest(path) == row["log_sha256"], "Original log differs")
    log = Path(steps[0]["log"]).read_text()
    audits = [(n, [v.strip() for v in a.split(",") if v.strip()])
              for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log)]
    audits += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
    require(len(audits) == len(target["expected_audits"]) and
            sorted(n for n, _ in audits) == sorted(target["expected_audits"]) and
            dict(audits) == rec["axioms"] and all(set(a) <= ALLOWED for _, a in audits), "Exact axiom audit failed")
    return {"receipt": rec, "receipt_sha256": digest(receipt_path),
            "object": identity(obj), "source": identity(source), "axioms": dict(audits)}

def inspect_sources(root, targets):
    found = []
    for target in targets:
        path = root / (target["module"].replace(".", "/") + ".lean")
        require(path.is_file() and not path.is_symlink() and
                stat.S_IMODE(path.stat().st_mode) == 0o444, "New source is absent or writable")
        info = identity(path)
        require(info == {"bytes": target["source_bytes"], "sha256": target["source_sha256"]},
                "New source changed: " + target["module"])
        found.append({"module": target["module"], **info})
    return found

def inspect_controls(packet, manifest):
    for row in manifest["files"]:
        path = packet / row["path"]
        require(path.is_file() and not path.is_symlink() and
                identity(path) == {"bytes": row["bytes"], "sha256": row["sha256"]},
                "Control file changed: " + row["path"])

def inspect_tools(plan):
    found = {}
    for name in ("lean", "checker"):
        path = Path(plan["runtime"][name])
        require(digest(path) == plan["runtime"][name + "_sha256"], "Runtime tool changed")
        found[name] = identity(path)
    return found


LOCAL_CANDIDATE = "586bc02995bc3b6dcf4741fe904e88e3a3b8fa2b"
LOCAL_PACKET = Path("/tmp/p196-ffba-native737-2rpccpm5/packet")
LOCAL_MANIFEST_SHA = "59072d9808018c552198664772acde5eec2873765369cb87d37aaa4c7dd39006"
LOCAL_PLAN_SHA = "1bc054624f29a14010ddb67c653b747f1bb9d815b4a7a61ff5784151b58dce11"
LOCAL_BUILDER_SHA = "28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"
LOCAL_RUNTIME_ROOT = Path("/workspace/shared/p196-d13-recovery644/runtime")
LOCAL_RUNTIME_MANIFEST = Path("/workspace/shared/p196-d13-recovery644/files_manifest.json")
LOCAL_RESTORE_RECEIPT = Path("/workspace/shared/p196-d13-recovery644/RUNTIME_RESTORE_RECEIPT.json")
LOCAL_RESTORE_SHA = "55ed19dd496aa538e4f1db9093159ab7275c8946f7d0f61224f972980cb55c5c"
LOCAL_ONCE_INTENT = Path("/tmp/p196-ffba-native737-2rpccpm5/LOCAL737_EXECUTION_INTENT.json")

def regular_absolute(path):
    require(path.is_absolute() and path == path.resolve(strict=True) and
            path.is_file() and not path.is_symlink(), "Canonical existing regular file required")
    return path

def write_once_fsynced(path, value):
    require(path.parent.is_dir() and not path.parent.is_symlink(), "Intent parent differs")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    payload = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with os.fdopen(os.open(path, flags, 0o600), "wb") as stream:
        stream.write(payload)
        stream.flush()
        os.fsync(stream.fileno())
    descriptor = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)

def required_accepted_closure(core, targets):
    table = {r["module"]: r for r in core["pairs"]}
    new = {t["module"] for t in targets}
    todo = [d for t in targets for d in t["direct_imports"]
            if d.startswith("P196.") and d not in new]
    needed = set()
    while todo:
        module = todo.pop()
        if module in needed:
            continue
        require(module in table, "Accepted closure member absent")
        needed.add(module)
        todo.extend(d for d in table[module]["imports"] if d.startswith("P196."))
    return [r for r in core["pairs"] if r["module"] in needed]

def bind_local_runtime(packet, frozen_plan, work):
    require(digest(LOCAL_RESTORE_RECEIPT) == LOCAL_RESTORE_SHA,
            "Original local runtime restoration receipt differs")
    receipt = read(LOCAL_RESTORE_RECEIPT)
    require(receipt["schema"] == "p196.d13.original-runtime-freshhost644.v1" and
            receipt["status"] == "ALL5116_ORIGINAL_ENTRIES_VERIFIED" and
            receipt["root"] == str(LOCAL_RUNTIME_ROOT) and
            receipt["original_zip_sha256"] == frozen_plan["runtime"]["sha256"] and
            receipt["manifest_sha256"] == frozen_plan["runtime"]["manifest_sha256"] and
            receipt["files"] == 4648 and receipt["directories"] == 456 and
            receipt["symlinks"] == 12 and receipt["file_bytes"] == frozen_plan["runtime"]["file_bytes"] and
            receipt["proof_compiles"] == receipt["proof_replays"] == 0 and
            receipt["old_invocation_repeated"] is False, "Runtime restoration authority differs")
    verifier = load_module(packet / "install_runtime36.py", "local737_runtime_readonly_verifier")
    manifest_bytes = LOCAL_RUNTIME_MANIFEST.read_bytes()
    _, rows, directories = verifier.validate_manifest(manifest_bytes)
    inventory = verifier.inspect_tree(LOCAL_RUNTIME_ROOT, rows, directories)
    require(len(rows) == 5116 and len(inventory) == 5118, "Restored runtime inventory differs")
    write(work / "evidence" / "runtime_before.json", inventory)
    plan = json.loads(json.dumps(frozen_plan))
    plan["runtime"].update(root=str(LOCAL_RUNTIME_ROOT),
                           lean=str(LOCAL_RUNTIME_ROOT / "lean4/bin/lean"),
                           checker=str(LOCAL_RUNTIME_ROOT / "checker/.lake/build/bin/lean4checker"),
                           manifest=str(LOCAL_RUNTIME_MANIFEST), receipt=str(LOCAL_RESTORE_RECEIPT))
    inspect_tools(plan)
    mapping = {k: {"frozen_hosted": frozen_plan["runtime"][k], "actual_local": plan["runtime"][k]}
               for k in ("root", "lean", "checker", "manifest", "receipt")}
    write(work / "evidence" / "runtime_path_binding.json", {
        "schema": "p196-local737-runtime-binding/v1", "paths": mapping,
        "original_runtime_restoration_receipt": receipt,
        "original_runtime_restoration_receipt_sha256": LOCAL_RESTORE_SHA,
        "runtime_tools_executed_by_binding": 0, "runtime_installs": 0,
        "manifest_entries": len(rows), "installed_entries": len(inventory)})
    return plan, verifier, rows, directories, inventory

def inspect_local_controller(report):
    require(digest(LOCAL_ONCE_INTENT) == report["local_execution"]["once_intent_sha256"] and
            digest(Path(__file__)) == report["local_execution"]["controller_sha256"] and
            read(LOCAL_ONCE_INTENT)["controller_sha256"] == report["local_execution"]["controller_sha256"],
            "Local controller or exclusive intent changed")

def require_fixed_resources(plan):
    expected = {"rlimit_as_bytes": 8589934592, "rlimit_cpu_seconds": 1200,
                "subprocess_wall_timeout_seconds": 1200, "max_heartbeats": 4000000,
                "lean_flag": "-j1", "lean_threads": 1, "cpu_affinity_slots": 1,
                "pre_build_memory_available_bytes": 8858370048}
    require(all(plan["resources"][k] == value for k, value in expected.items()),
            "Frozen proof resources differ")
    require(plan["resources"]["guards_changed"] is False, "Frozen resource declaration differs")

def run(packet, work, manifest_sha, donor_zip, local_execution_id):
    require(not work.exists() and work.parent.is_dir(), "A fresh work directory is required")
    work.mkdir(mode=0o700)
    write_once_fsynced(LOCAL_ONCE_INTENT, {
        "schema": "p196-local737-once-intent/v1", "execution_id": local_execution_id,
        "context": "EXPLICIT_LOCAL_EXECUTION_NOT_A_GITHUB_RUN", "candidate": LOCAL_CANDIDATE,
        "packet": str(packet), "manifest_sha256": manifest_sha, "plan_sha256": LOCAL_PLAN_SHA,
        "controller_sha256": digest(Path(__file__)), "trusted_builder_sha256": LOCAL_BUILDER_SHA,
        "work": str(work), "supplied_donor_archive": str(donor_zip),
        "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "process_id": os.getpid(), "no_automatic_retry": True, "root_intake_pending": True})
    report = {"schema": "p196-local737-original/v1", "status": "INITIALIZING", "builder_calls": 0,
              "builder_targets": [], "completed_targets": [], "verified_prefix_count": 0,
              "active_target": None, "unattempted_targets": [],
              "accepted_compile_calls": 0, "accepted_replay_calls": 0, "old_intake_calls": 0,
              "old_original_log_calls": 0, "download_calls": 0, "automatic_retry": False,
              "automatic_catalog_append": False, "root_intake_pending": True,
              "local_execution": {"execution_id": local_execution_id, "context": "LOCAL",
                  "candidate_provenance": LOCAL_CANDIDATE, "github_run_created": False,
                  "host": platform.node(), "process_id": os.getpid(),
                  "controller_sha256": digest(Path(__file__)),
                  "once_intent": str(LOCAL_ONCE_INTENT), "once_intent_sha256": digest(LOCAL_ONCE_INTENT)},
              "runtime_install_calls": 0, "donor_archive_opens": 0}
    result_path = work / "evidence" / "local_result.json"
    code, root = 1, work / "lean"
    plan, manifest, pairs, targets, accepted_before, sources_before = None, None, None, None, None, None
    prefix_rows, prefix_before, archive_paths = [], [], {}
    runtime_zip = work / "runtime.zip"
    runtime_ready = False
    runtime_verifier, runtime_rows, runtime_directories, runtime_before = None, None, None, None
    frozen_plan, donor_before = None, None
    try:
        require(packet == LOCAL_PACKET and manifest_sha == LOCAL_MANIFEST_SHA and
                digest(packet / "MANIFEST.json") == manifest_sha and
                digest(packet / "PLAN.json") == LOCAL_PLAN_SHA and
                digest(packet / "trusted_build.py") == LOCAL_BUILDER_SHA, "Frozen local packet differs")
        manifest = read(packet / "MANIFEST.json")
        require(len({r["path"] for r in manifest["files"]}) == len(manifest["files"]), "Duplicate control path")
        inspect_controls(packet, manifest)
        inspect_local_controller(report)
        manifest_paths = {r["path"] for r in manifest["files"]}
        for row in manifest["files"]:
            path = packet / row["path"]
            require(not Path(row["path"]).is_absolute() and ".." not in Path(row["path"]).parts,
                    "Control path escapes the packet")
            if path.suffix == ".py":
                ast.parse(path.read_text(), filename=row["path"])
        require({"PLAN.json", "DONORS.json", "PAIRS.json", "run_new.py", "trusted_build.py",
                 "install_runtime36.py", "historical_inventory_downloader.py"} <= manifest_paths,
                "Required complete controls are absent")
        plan, donors, pairs = read(packet / "PLAN.json"), read(packet / "DONORS.json"), read(packet / "PAIRS.json")
        require(plan["core_file"] in manifest_paths, "Current core is not manifest-bound")
        core, targets = read(packet / plan["core_file"]), plan["targets"]
        report["unattempted_targets"] = targets
        frozen_plan = json.loads(json.dumps(plan))
        require_fixed_resources(frozen_plan)
        require(re.fullmatch(r"[A-Za-z0-9_.-]{1,96}", local_execution_id) is not None,
                "Explicit local execution identity required")
        require(plan["target_count"] == 136 and plan["theorem_bodies"] == 1873 and
                plan["public_audits"] == 1873 and plan["selected_pair_count"] == 639,
                "Frozen local scope differs")
        require(type(plan["accepted_count"]) is int and plan["accepted_count"] > 0 and
                core["accepted_count"] == len(core["pairs"]) == plan["accepted_count"] and
                len(pairs) == plan["selected_pair_count"], "Catalog/selection count differs")
        require(digest(packet / plan["core_file"]) == plan["core"]["sha256"] and
                digest(packet / "PAIRS.json") == plan["selected_pairs"]["sha256"] and
                digest(packet / "DONORS.json") == plan["donors"]["sha256"], "Authority differs")
        require(1 <= len(donors) <= 2 and len(donors) == len(plan["donor_order"]) and
                len(set(plan["donor_order"])) == len(donors) and
                set(plan["donor_order"]) == set(donors),
                "Exactly the one or two plan-declared byte donors are required")
        for provider_id in plan["donor_order"]:
            donor = donors[provider_id]
            require(re.fullmatch(r"original[0-9]+", provider_id) and
                    type(donor["id"]) is int and donor["id"] > 0 and
                    type(donor["size_in_bytes"]) is int and donor["size_in_bytes"] > 0 and
                    re.fullmatch(r"[0-9a-f]{64}", donor["sha256"]) and
                    type(donor["expected_pairs"]) is int and donor["expected_pairs"] > 0,
                    "Invalid pinned donor")
        require(len({d["id"] for d in donors.values()}) == len(donors), "Donor artifacts must be distinct")
        cmap = {r["module"]: r for r in core["pairs"]}
        require(len(cmap) == len(core["pairs"]), "Duplicate accepted core module")
        seen = set()
        for row in pairs:
            require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", row["module"]), "Invalid module name")
            require(row["module"] not in seen and row["module"] in cmap and
                    type(row["ordinal"]) is int and 1 <= row["ordinal"] <= len(core["pairs"]) and
                    all(cmap[row["module"]][k] == row[k]
                        for k in ("module", "imports", "source_sha256", "object_sha256")) and
                    core["pairs"][row["ordinal"] - 1] == cmap[row["module"]], "Accepted tuple differs")
            require(row["provider_id"] in donors and
                    all(d in seen for d in row["imports"] if d.startswith("P196.")), "Dependency/donor differs")
            for kind, extension in (("source", ".lean"), ("object", ".olean")):
                suffix = row[kind + "_member_suffix"]
                require(type(row[kind + "_bytes"]) is int and row[kind + "_bytes"] > 0 and
                        re.fullmatch(r"[0-9a-f]{64}", row[kind + "_sha256"]) and
                        suffix.endswith("/" + row["module"].replace(".", "/") + extension),
                        "Accepted member descriptor differs")
            seen.add(row["module"])
        require(all(sum(r["provider_id"] == key for r in pairs) == donor["expected_pairs"]
                    for key, donor in donors.items()), "Per-donor selected pair count differs")
        require(type(targets) is list and len(targets) == plan["target_count"] > 0 and
                len({t["module"] for t in targets}) == len(targets) and
                len({t["source_file"] for t in targets}) == len(targets), "New target list differs")
        available = set(seen)
        for position, target in enumerate(targets, 1):
            require(target["position"] == position and
                    re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", target["module"]) and
                    target["module"] not in cmap and target["module"] not in available and
                    all(d in available for d in target["direct_imports"] if d.startswith("P196.")),
                    "Only ordered new targets may execute")
            require(target["source_file"] in manifest_paths and
                    target["expected_audits"] and
                    len(set(target["expected_audits"])) == len(target["expected_audits"]),
                    "Source/audit metadata is not complete")
            source = packet / target["source_file"]
            require(identity(source) == {"bytes": target["source_bytes"], "sha256": target["source_sha256"]},
                    "New source differs")
            source_text = source.read_text()
            require(imports(source_text) == target["direct_imports"] and
                    not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source_text) and
                    len(re.findall(r"^(?:private[ \t]+)?theorem[ \t]+", source_text, re.MULTILINE)) ==
                        target["theorem_body_count"] and
                    len(re.findall(r"^#print axioms[ \t]+", source_text, re.MULTILINE)) ==
                        len(target["expected_audits"]) and
                    "set_option maxHeartbeats 4000000" in source_text and
                    "set_option autoImplicit false" in source_text, "Source scope/policy differs")
            available.add(target["module"])
        require(sum(t["source_bytes"] for t in targets) == plan["source_bytes"] and
                sum(t["theorem_body_count"] for t in targets) == plan["theorem_bodies"] and
                sum(len(t["expected_audits"]) for t in targets) == plan["public_audits"],
                "Complete new-source scope differs")
        require(plan["runtime"]["provider_id"] in donors and
                plan["donor_order"] == ["original736"], "Exact local donor scope differs")
        closure = required_accepted_closure(core, targets)
        require(len(closure) == 341 and {r["module"] for r in closure} <= seen,
                "Required accepted closure differs")
        write(work / "evidence" / "required_accepted_closure.json", closure)
        report["accepted_data_scope"] = {
            "catalog_pairs": plan["accepted_count"], "selected_donor_pairs": len(pairs),
            "required_transitive_pairs": len(closure), "copied_and_guarded_pairs": len(pairs),
            "reason": "Keep all639 exact original selected pairs and the unchanged accepted-input guard loop; only341 are required by the136 new targets.",
            "accepted_compile_calls": 0, "accepted_replay_calls": 0}
        require(memory_available() >= plan["resources"]["pre_install_memory_available_bytes"] and
                shutil.disk_usage(work).free >=
                    sum(r["source_bytes"] + r["object_bytes"] for r in pairs) +
                    plan["runtime"]["bytes"] + plan["source_bytes"] +
                    plan["resources"]["pre_install_disk_free_bytes"],
                "Insufficient memory or local-copy disk reserve")
        report["transport_preconditions"] = {
            "fresh_runtime_install": False, "tmpfs_install_reserve_applicable": False,
            "reason": "Use the existing exact restored runtime without writing to it; no runtime installation or network download occurs.",
            "proof_resource_caps_changed": False}
        report.update(plan_sha256=digest(packet / "PLAN.json"), manifest_sha256=manifest_sha,
                      core_sha256=digest(packet / plan["core_file"]), pairs_sha256=digest(packet / "PAIRS.json"),
                      donors_sha256=digest(packet / "DONORS.json"), accepted_count=plan["accepted_count"],
                      selected_pairs=len(pairs), target_count=len(targets), ordered_targets=targets,
                      selected_source_object_bytes=sum(r["source_bytes"] + r["object_bytes"] for r in pairs))
        write(result_path, report)
        donor_zip = regular_absolute(donor_zip)
        donor = donors["original736"]
        donor_before = identity(donor_zip)
        require(donor_before == {"bytes": donor["size_in_bytes"], "sha256": donor["sha256"]},
                "Supplied original736 ZIP differs")
        archive_paths["original736"] = donor_zip
        report["supplied_donor_archive"] = {"path": str(donor_zip), **donor_before,
            "original_artifact_id": donor["id"], "original_run": donor["run"],
            "original_head": donor["head"], "retrieved_by_this_controller": False}
        members = []
        for provider_id in plan["donor_order"]:
            donor_members = []
            selected = [r for r in pairs if r["provider_id"] == provider_id]
            report["donor_archive_opens"] += 1
            write(result_path, report)
            with zipfile.ZipFile(archive_paths[provider_id]) as archive:
                require(len(archive.infolist()) <= 10000 and
                        sum(i.file_size for i in archive.infolist()) <= 2 * 1024**3,
                        "Unexpected donor expansion")
                for row in selected:
                    for kind, extension in (("source", ".lean"), ("object", ".olean")):
                        destination = root / (row["module"].replace(".", "/") + extension)
                        item = copy_member(archive, row[kind + "_member_suffix"], destination,
                                           row[kind + "_bytes"], row[kind + "_sha256"])
                        item.update(module=row["module"], kind=kind, provider_id=provider_id)
                        donor_members.append(item)
                rt = plan["runtime"]
                item = copy_member(archive, rt["archive_suffix"], runtime_zip, rt["bytes"], rt["sha256"])
                item.update(kind="runtime_provenance_only_not_installed", provider_id=provider_id)
                donor_members.append(item)
            require(len(donor_members) == 2 * donor["expected_pairs"] + 1 and
                    len({r["archive_prefix"] for r in donor_members}) == 1,
                    "Local donor selection/prefix differs")
            members.extend(donor_members)
            write(work / "evidence" / (provider_id + "_copied_members.json"), donor_members)
        require(report["download_calls"] == 0 and report["donor_archive_opens"] == 1 and
                len(members) == 2 * len(pairs) + 1 and runtime_zip.is_file(),
                "Complete local donor copy differs")
        write(work / "evidence" / "copied_members.json", members)
        accepted_before = inspect_pairs(root, pairs)
        write(work / "evidence" / "accepted_before.json", accepted_before)
        report.update(copied_members=len(members), accepted_pairs=len(pairs),
                      copied_members_sha256=digest(work / "evidence" / "copied_members.json"),
                      runtime_zip_sha256=digest(runtime_zip))
        write(result_path, report)
        env = dict(os.environ)
        env.pop("P196_GITHUB_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        plan, runtime_verifier, runtime_rows, runtime_directories, runtime_before = \
            bind_local_runtime(packet, frozen_plan, work)
        runtime_ready = True
        report["runtime_receipt_sha256"] = digest(Path(plan["runtime"]["receipt"]))
        report["runtime_path_binding_sha256"] = digest(work / "evidence" / "runtime_path_binding.json")
        write(work / "evidence" / "local_execution_plan.json", plan)
        report["local_execution_plan_sha256"] = digest(work / "evidence" / "local_execution_plan.json")
        write(result_path, report)
        for target in targets:
            staged = root / (target["module"].replace(".", "/") + ".lean")
            require(not staged.exists() and not staged.with_suffix(".olean").exists(), "New target already exists")
            staged.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], staged)
            staged.chmod(0o444)
        sources_before = inspect_sources(root, targets)
        write(work / "evidence" / "new_sources_before.json", sources_before)
        builder = load_module(packet / "trusted_build.py", "native737_trusted_builder")
        builder.ROOT = root
        builder.RUNTIME = Path(plan["runtime"]["root"])
        builder.LEAN = Path(plan["runtime"]["lean"])
        builder.CHECKER = Path(plan["runtime"]["checker"])
        builder.ENV = dict(env, LEAN_PATH=str(root), LEAN_SYSROOT=str(builder.RUNTIME / "lean4"), LEAN_NUM_THREADS="1")
        for index, target in enumerate(targets):
            require(inspect_pairs(root, pairs) == accepted_before, "Accepted inputs changed before target")
            require(inspect_pairs(root, prefix_rows) == prefix_before, "Verified prefix changed before target")
            require(inspect_sources(root, targets) == sources_before, "New sources changed before target")
            inspect_controls(packet, manifest)
            inspect_local_controller(report)
            inspect_tools(plan)
            require(memory_available() >= plan["resources"]["pre_build_memory_available_bytes"],
                    "Insufficient real memory")
            staged = root / (target["module"].replace(".", "/") + ".lean")
            require(not staged.with_suffix(".olean").exists(), "Fresh target object already exists")
            report["active_target"] = {**target, "status": "FRESH_TARGET_STARTED"}
            report["unattempted_targets"] = targets[index + 1:]
            report["builder_calls"] += 1
            report["builder_targets"].append(target["module"])
            report["status"] = "ORDERED_TARGETS_RUNNING"
            write(result_path, report)
            intent_dir = work / "evidence" / "target_intents"
            intent_dir.mkdir(exist_ok=True)
            write_once_fsynced(intent_dir / (str(target["position"]).zfill(3) + ".json"), {
                "schema": "p196-local737-target-intent/v1", "execution_id": local_execution_id,
                "target": target, "builder_call_ordinal": report["builder_calls"],
                "trusted_builder_sha256": digest(packet / "trusted_build.py"),
                "local_execution_plan_sha256": report["local_execution_plan_sha256"],
                "fresh_object_absent": not staged.with_suffix(".olean").exists(),
                "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                "automatic_retry": False})
            builder.build(target["module"])
            verified = verify_builder(root, target, plan)
            staged.with_suffix(".olean").chmod(0o444)
            require(inspect_pairs(root, pairs) == accepted_before, "Accepted inputs changed")
            require(inspect_pairs(root, prefix_rows) == prefix_before, "Earlier verified prefix changed")
            require(inspect_sources(root, targets) == sources_before, "New sources changed")
            inspect_controls(packet, manifest)
            inspect_local_controller(report)
            inspect_tools(plan)
            prefix_rows.append({"module": target["module"],
                                "source_bytes": verified["source"]["bytes"],
                                "source_sha256": verified["source"]["sha256"],
                                "object_bytes": verified["object"]["bytes"],
                                "object_sha256": verified["object"]["sha256"]})
            prefix_before = inspect_pairs(root, prefix_rows)
            write(work / "evidence" / "verified_prefix.json", prefix_before)
            report["completed_targets"].append({**target, "status": "PASS_NEW_TARGET_COMPILE_REPLAY_EXACT_AUDITS",
                                                "verified": verified})
            report["verified_prefix_count"] = len(report["completed_targets"])
            report["active_target"] = None
            write(result_path, report)
        require(report["builder_calls"] == len(targets) == len(report["completed_targets"]),
                "Complete ordered target count differs")
        report.update(status="PASS_ORDERED_NEW_TARGETS_COMPILE_REPLAY_EXACT_AUDITS",
                      accepted_count_after_local_run=plan["accepted_count"])
        code = 0
    except BaseException as error:
        report.update(status="FAILED_OR_INCOMPLETE_PREFIX_EVIDENCE_RETAINED",
                      error={"type": type(error).__name__, "detail": str(error)})
        if report["active_target"] is not None:
            report["active_target"].update(status="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED",
                                            error=report["error"])
    finally:
        report["original_builder_receipts"] = []
        report["receipt_collection_errors"] = []
        for module in report["builder_targets"]:
            try:
                folder = root / "verification" / module.replace(".", "_")
                receipts = list(folder.glob("20*/receipt.json"))
                require(len(receipts) == 1, "Expected one original receipt for " + module)
                row = {"module": module, "path": str(receipts[0]), "sha256": digest(receipts[0]),
                       "receipt": read(receipts[0])}
                report["original_builder_receipts"].append(row)
                if report["active_target"] is not None and report["active_target"]["module"] == module:
                    report["active_target"]["original_builder_receipt"] = row
            except BaseException as error:
                report["receipt_collection_errors"].append(
                    {"module": module, "type": type(error).__name__, "detail": str(error)})
        try:
            require(not report["receipt_collection_errors"], "Original receipt collection incomplete")
            if accepted_before is not None:
                after = inspect_pairs(root, pairs)
                write(work / "evidence" / "accepted_after.json", after)
                report["accepted_inputs_unchanged"] = after == accepted_before
                require(after == accepted_before, "Accepted input mutation")
            if sources_before is not None:
                after_sources = inspect_sources(root, targets)
                write(work / "evidence" / "new_sources_after.json", after_sources)
                report["all_new_sources_unchanged"] = after_sources == sources_before
                require(after_sources == sources_before, "New source mutation")
            after_prefix = inspect_pairs(root, prefix_rows)
            write(work / "evidence" / "verified_prefix_after.json", after_prefix)
            report["verified_prefix_unchanged"] = after_prefix == prefix_before
            require(after_prefix == prefix_before, "Verified prefix mutation")
            for completed in report["completed_targets"]:
                rec = next(r for r in report["original_builder_receipts"] if r["module"] == completed["module"])
                require(rec["sha256"] == completed["verified"]["receipt_sha256"] and
                        rec["receipt"] == completed["verified"]["receipt"], "Verified original receipt changed")
            if manifest is not None:
                inspect_controls(packet, manifest)
                inspect_local_controller(report)
                require(digest(packet / "MANIFEST.json") == manifest_sha, "Manifest changed")
                report["controls_unchanged"] = True
            if runtime_ready:
                report["tools_after"] = inspect_tools(plan)
                require(digest(Path(plan["runtime"]["manifest"])) == plan["runtime"]["manifest_sha256"] and
                        digest(Path(plan["runtime"]["receipt"])) == report["runtime_receipt_sha256"] and
                        digest(runtime_zip) == plan["runtime"]["sha256"], "Runtime evidence changed")
                report["runtime_tools_and_zip_unchanged"] = True
                runtime_after = runtime_verifier.inspect_tree(
                    LOCAL_RUNTIME_ROOT, runtime_rows, runtime_directories)
                write(work / "evidence" / "runtime_after.json", runtime_after)
                require(runtime_after == runtime_before, "Restored runtime tree changed")
                report["restored_runtime_tree_unchanged"] = True
            if donor_before is not None:
                require(identity(donor_zip) == donor_before, "Supplied original donor changed")
                report["supplied_original_donor_unchanged"] = True
            require(digest(LOCAL_ONCE_INTENT) == report["local_execution"]["once_intent_sha256"],
                    "Once-only local intent changed")
            report["post_bindings_passed"] = accepted_before is not None and sources_before is not None and runtime_ready
        except BaseException as error:
            report["status"] = "FAILED_POST_BINDING_PREFIX_EVIDENCE_RETAINED"
            report["post_error"] = {"type": type(error).__name__, "detail": str(error)}
            report["post_bindings_passed"] = False
            code = 2
        write(result_path, report)
        if (report.get("active_target") or {}).get("status") != "PASS":
            for row in report.get("original_builder_receipts", []):
                if row.get("module") != (report.get("active_target") or {}).get("module"):
                    continue
                for step in row["receipt"]["steps"]:
                    if step["exit_code"] == 0:
                        continue
                    log_path = Path(step["log"]).resolve()
                    require(root.resolve() in log_path.parents, "Failed log outside current root")
                    log_data = log_path.read_bytes()
                    require(hashlib.sha256(log_data).hexdigest() == step["log_sha256"],
                            "Failed log changed before diagnostic projection")
                    print(json.dumps({"schema": "p196-local737-failed-log-prefix/v1",
                                      "module": row["module"], "stage": step["name"],
                                      "log_bytes": len(log_data), "log_sha256": step["log_sha256"],
                                      "complete": len(log_data) <= 196608,
                                      "prefix_utf8": log_data[:196608].decode("utf-8", errors="replace")},
                                     sort_keys=True), flush=True)
        print(json.dumps(report, sort_keys=True), flush=True)
    return code

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--donor-zip", type=Path, required=True)
    parser.add_argument("--execution-id", required=True)
    parser.add_argument("--execute-reviewed-local737", action="store_true")
    args = parser.parse_args()
    require(args.execute_reviewed_local737, "Root must explicitly authorize the reviewed local invocation")
    packet = LOCAL_PACKET
    require(packet.is_dir() and packet.resolve(strict=True) == packet and
            args.work.is_absolute() and ".." not in args.work.parts and
            not os.path.lexists(args.work) and args.work.parent.is_dir() and
            args.work.parent.resolve(strict=True) == args.work.parent and
            packet not in args.work.parents and
            LOCAL_RUNTIME_ROOT not in args.work.parents, "Canonical separate fresh work directory required")
    regular_absolute(args.donor_zip)
    require(digest(packet / "MANIFEST.json") == LOCAL_MANIFEST_SHA and
            digest(packet / "PLAN.json") == LOCAL_PLAN_SHA and
            digest(packet / "trusted_build.py") == LOCAL_BUILDER_SHA,
            "Frozen control identity differs before local intent")
    require(not os.path.lexists(LOCAL_ONCE_INTENT), "Prior local execution intent exists; never retry automatically")
    return run(packet, args.work, LOCAL_MANIFEST_SHA, args.donor_zip, args.execution_id)

if __name__ == "__main__":
    raise SystemExit(main())
