#!/usr/bin/env python3
"""Compile only the repaired FourCell source using391 accepted source/object pairs."""
from pathlib import Path, PurePosixPath
import argparse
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
    require(len(audits) == 4 and sorted(n for n, _ in audits) == sorted(target["expected_audits"]) and
            dict(audits) == rec["axioms"] and all(set(a) <= ALLOWED for _, a in audits), "Exact axiom audit failed")
    return {"receipt": rec, "receipt_sha256": digest(receipt_path),
            "object": identity(obj), "source": identity(source), "axioms": dict(audits)}

def run(packet, work, manifest_sha):
    require(not work.exists() and work.parent.is_dir(), "A fresh work directory is required")
    work.mkdir(mode=0o700)
    report = {"schema": "p196-native677-original/v1", "status": "INITIALIZING", "builder_calls": 0,
              "accepted_compile_calls": 0, "accepted_replay_calls": 0, "old_intake_calls": 0,
              "old_original_log_calls": 0, "download_calls": 0, "automatic_retry": False,
              "root_intake_pending": True, "new_job": {k: os.environ.get(k) for k in
              ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")}}
    result_path = work / "evidence" / "original_result.json"
    code, root, pairs, before = 1, work / "lean", None, None
    try:
        require(digest(packet / "MANIFEST.json") == manifest_sha, "Manifest differs")
        manifest = read(packet / "MANIFEST.json")
        for row in manifest["files"]:
            path = packet / row["path"]
            require(path.is_file() and identity(path) == {"bytes": row["bytes"], "sha256": row["sha256"]},
                    "Control file differs: " + row["path"])
            if path.suffix == ".py":
                ast.parse(path.read_text(), filename=row["path"])
        plan, pairs, core = read(packet / "PLAN.json"), read(packet / "PAIRS391.json"), read(packet / "CORE741.json")
        target = plan["target"]
        require(report["new_job"]["GITHUB_RUN_ATTEMPT"] == "1" and
                report["new_job"]["GITHUB_REF_NAME"] == plan["branch"] and
                all(report["new_job"].values()), "Wrong original run scope")
        require(core["accepted_count"] == len(core["pairs"]) == plan["accepted_count"] == 741 and
                len(pairs) == plan["selected_pair_count"] == 391, "Catalog/selection count differs")
        require(digest(packet / "CORE741.json") == plan["core"]["sha256"] and
                digest(packet / "PAIRS391.json") == plan["selected_pairs"]["sha256"], "Authority differs")
        cmap = {r["module"]: r for r in core["pairs"]}
        seen = set()
        for row in pairs:
            require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", row["module"]), "Invalid module name")
            require(row["module"] not in seen and all(cmap[row["module"]][k] == row[k]
                    for k in ("module", "imports", "source_sha256", "object_sha256")) and
                    core["pairs"][row["ordinal"] - 1] == cmap[row["module"]], "Accepted tuple differs")
            require(all(d in seen for d in row["imports"] if d.startswith("P196.")), "Dependency order differs")
            seen.add(row["module"])
        require(target["module"] not in cmap and
                all(d in seen for d in target["direct_imports"] if d.startswith("P196.")), "Only a new target may execute")
        source = packet / target["source_file"]
        require(identity(source) == {"bytes": target["source_bytes"], "sha256": target["source_sha256"]}, "New source differs")
        source_text = source.read_text()
        require(imports(source_text) == target["direct_imports"] and
                not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source_text) and
                source_text.count("\ntheorem ") == 4 and source_text.count("\n#print axioms ") == 4 and
                "set_option maxHeartbeats 4000000" in source_text and
                "set_option autoImplicit false" in source_text, "Source scope/policy differs")
        require(memory_available() >= plan["resources"]["pre_install_memory_available_bytes"] and
                shutil.disk_usage("/dev/shm").free >= plan["resources"]["pre_install_tmpfs_free_bytes"] and
                shutil.disk_usage(work).free >= plan["donor"]["size_in_bytes"] +
                    sum(r["source_bytes"] + r["object_bytes"] for r in pairs) +
                    plan["runtime"]["bytes"] + plan["resources"]["pre_install_disk_free_bytes"],
                "Insufficient memory/tmpfs/disk")
        report.update(plan_sha256=digest(packet / "PLAN.json"), manifest_sha256=manifest_sha,
                      core_sha256=digest(packet / "CORE741.json"), pairs_sha256=digest(packet / "PAIRS391.json"),
                      accepted_count=741, selected_pairs=391, source=identity(source), target=target["module"])
        write(result_path, report)
        downloader = load_module(packet / "historical_inventory_downloader.py", "native677_downloader")
        archive_path = work / "original676.zip"
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(bool(token), "Artifact authorization is absent")
        report["download_calls"] = 1
        write(result_path, report)
        report["download_status"] = downloader.download_artifact("taco-jpg/p196-algorithm", plan["donor"], archive_path, token)
        token = None
        os.environ.pop("P196_GITHUB_TOKEN", None)
        os.environ.pop("GITHUB_TOKEN", None)
        members, runtime_zip = [], work / "runtime.zip"
        with zipfile.ZipFile(archive_path) as archive:
            require(len(archive.infolist()) <= 10000 and sum(i.file_size for i in archive.infolist()) <= 2 * 1024**3,
                    "Unexpected donor expansion")
            for row in pairs:
                for kind, extension in (("source", ".lean"), ("object", ".olean")):
                    destination = root / (row["module"].replace(".", "/") + extension)
                    item = copy_member(archive, row[kind + "_member_suffix"], destination,
                                       row[kind + "_bytes"], row[kind + "_sha256"])
                    item.update(module=row["module"], kind=kind)
                    members.append(item)
            rt = plan["runtime"]
            members.append(copy_member(archive, rt["archive_suffix"], runtime_zip, rt["bytes"], rt["sha256"]))
        require(len(members) == 783 and len({r["archive_prefix"] for r in members}) == 1, "Donor selection/prefix differs")
        write(work / "evidence" / "copied_members.json", members)
        before = inspect_pairs(root, pairs)
        write(work / "evidence" / "accepted_before.json", before)
        report.update(copied_members=783, accepted_pairs=391, donor_sha256=digest(archive_path),
                      copied_members_sha256=digest(work / "evidence" / "copied_members.json"))
        write(result_path, report)
        require(all(not Path(plan["runtime"][k]).exists() for k in ("root", "manifest", "receipt")),
                "Prior runtime evidence already exists")
        env = dict(os.environ)
        env.pop("P196_GITHUB_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        command = [sys.executable, "-I", str(packet / "install_runtime36.py"), "--runtime-zip", str(runtime_zip)]
        with (work / "evidence" / "installer.log").open("x") as log:
            installed = subprocess.run(command, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=1200)
        report["installer_exit_code"] = installed.returncode
        require(installed.returncode == 0, "Pinned runtime installer failed")
        receipt = read(Path(plan["runtime"]["receipt"]))
        require(receipt["status"] == "PASS_EXACT_PINNED_RUNTIME_INSTALLED_WITHOUT_EXECUTION" and
                receipt["installation_verified"] is True and all(receipt[k] == 0 for k in
                ("tool_executions", "tool_builds", "proof_calls", "intake_calls", "p196_accepted_object_reads", "network_calls")) and
                receipt["installed_entry_count"] == 5118 and receipt["manifest_entry_count"] == 5116 and
                receipt["regular_file_bytes"] == plan["runtime"]["file_bytes"], "Runtime receipt differs")
        require(digest(Path(plan["runtime"]["manifest"])) == plan["runtime"]["manifest_sha256"], "Runtime manifest differs")
        for name in ("lean", "checker"):
            require(digest(Path(plan["runtime"][name])) == plan["runtime"][name + "_sha256"], "Runtime tool differs")
        report["runtime_receipt_sha256"] = digest(Path(plan["runtime"]["receipt"]))
        staged = root / (target["module"].replace(".", "/") + ".lean")
        require(not staged.exists() and not staged.with_suffix(".olean").exists(), "New target already exists")
        shutil.copyfile(source, staged)
        staged.chmod(0o444)
        builder = load_module(packet / "trusted_build.py", "native677_trusted_builder")
        builder.ROOT = root
        builder.RUNTIME = Path(plan["runtime"]["root"])
        builder.LEAN = Path(plan["runtime"]["lean"])
        builder.CHECKER = Path(plan["runtime"]["checker"])
        builder.ENV = dict(env, LEAN_PATH=str(root), LEAN_SYSROOT=str(builder.RUNTIME / "lean4"), LEAN_NUM_THREADS="1")
        require(memory_available() >= plan["resources"]["pre_build_memory_available_bytes"], "Insufficient real memory")
        report["builder_calls"], report["status"] = 1, "FRESH_TARGET_STARTED"
        write(result_path, report)
        builder.build(target["module"])
        report["verified"] = verify_builder(root, target, plan)
        staged.with_suffix(".olean").chmod(0o444)
        require(inspect_pairs(root, pairs) == before, "Accepted source/object pairs changed")
        for name in ("lean", "checker"):
            require(digest(Path(plan["runtime"][name])) == plan["runtime"][name + "_sha256"], "Runtime tool changed")
        require(digest(staged) == target["source_sha256"] and digest(source) == target["source_sha256"], "New source changed")
        for row in manifest["files"]:
            require(identity(packet / row["path"]) == {"bytes": row["bytes"], "sha256": row["sha256"]}, "Control file changed")
        report.update(status="PASS_FRESH_FOUR_CELL_COMPILE_REPLAY_FOUR_AUDITS", accepted_inputs_unchanged=True,
                      controls_and_tools_unchanged=True, accepted_count_after_remote_run=741)
        code = 0
    except BaseException as error:
        report.update(status="FAILED_OR_INCOMPLETE_EVIDENCE_RETAINED",
                      error={"type": type(error).__name__, "detail": str(error)})
    finally:
        if report["builder_calls"]:
            receipts = list((root / "verification").glob("*/20*/receipt.json"))
            if len(receipts) == 1:
                report["original_builder_receipt"] = read(receipts[0])
                report["original_builder_receipt_sha256"] = digest(receipts[0])
        if before is not None:
            try:
                after = inspect_pairs(root, pairs)
                write(work / "evidence" / "accepted_after.json", after)
                report["accepted_inputs_unchanged"] = after == before
                require(after == before, "Accepted input mutation")
            except BaseException as error:
                report["status"] = "FAILED_POST_BINDING_EVIDENCE_RETAINED"
                report["post_error"] = {"type": type(error).__name__, "detail": str(error)}
                code = 2
        write(result_path, report)
        print(json.dumps(report, sort_keys=True), flush=True)
    return code

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--manifest-sha", required=True)
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    require(args.work.is_absolute() and ".." not in args.work.parts and
            not args.work.is_symlink() and packet not in args.work.parents, "Canonical separate work directory required")
    return run(packet, args.work, args.manifest_sha)

if __name__ == "__main__":
    raise SystemExit(main())
