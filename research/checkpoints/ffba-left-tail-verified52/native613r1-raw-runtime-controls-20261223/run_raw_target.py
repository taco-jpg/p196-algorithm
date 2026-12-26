#!/usr/bin/env python3
"""Run one new raw target with the unchanged trusted builder and existing inputs."""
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
PLAN_SHA = "abb3f344b1a0c7b5043ee20b714f93b0743e7d36ba14a714fdb3e341c6cfda24"
CORE_SHA = "c0b5a161352ecbf9a33ccaa29e4648b66707ff2ea89bea75145ea228684b899d"
COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"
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


def run(packet, work, copy_work, runtime_work):
    report = {
        "schema": "p196-native613r1-single-raw-original/v1", "status": "PREFLIGHT",
        "accepted_catalog_unchanged": 612, "builder_call_attempts": 0,
        "accepted_compile_targets": [], "accepted_checker_targets": [],
        "old_gate_calls": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "physical_wrapper_credited": False, "automatic_retry": False,
        "original_evidence_preserved": True,
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    output = work / "original_result.json"
    write(output, report)
    code, staged, plan, root, source = 2, False, None, None, None
    try:
        plan, _ = read_json(packet / "target_plan.json", PLAN_SHA)
        report["plan_sha256"] = PLAN_SHA
        target = plan["target"]
        copy_packet = canonical(str(packet.parent / plan["copy_input"]["packet_directory"]))
        require(sha(copy_packet / "copy_original38_227.py") ==
                plan["copy_input"]["script_sha256"], "Copy control differs")
        core, _ = read_json(packet / "core612.json", CORE_SHA)
        closure, closure_digest = read_json(packet / plan["authority"]["closure_file"],
                                           plan["authority"]["closure_sha256"])
        authority = {p["module"]: p for p in core["pairs"]}
        pairs = closure["pairs"]
        require(core["accepted_count"] == len(authority) == 612 and len(pairs) == 10,
                "Accepted authority cardinality differs")
        require(target["module"] not in authority, "Accepted target replay is forbidden")
        emitted = set()
        for row in pairs:
            require(row["module"] in authority and row["module"] not in emitted,
                    "Unknown or duplicate accepted dependency")
            for key in ("source_sha256", "object_sha256", "imports"):
                require(row[key] == authority[row["module"]][key], "Accepted tuple differs")
            for dependency in row["imports"]:
                if dependency.startswith("P196."):
                    require(dependency in emitted, "Accepted closure order differs")
            emitted.add(row["module"])
        reachable = set()
        def visit(module):
            if not module.startswith("P196.") or module in reachable:
                return
            require(module in authority, "New source has an unaccepted dependency")
            reachable.add(module)
            for child in authority[module]["imports"]:
                visit(child)
        for module in target["direct_imports"]:
            visit(module)
        require(reachable == emitted, "Accepted closure is not the exact target closure")
        copied, copy_digest = read_json(copy_work / "copy_receipt.json")
        require(copied["status"] == "PASS_BYTE_COPY_227_ONLY" and
                copied["copied_pairs"] == 227 and copied["actual_zip_sha256"] ==
                plan["copy_input"]["zip_sha256"] and
                copied["core607_sha256"] == COPY_CORE_SHA, "Input-copy receipt differs")
        for key in ("compiler_calls", "checker_calls", "old_intake_calls",
                    "acceptance_assessments", "accepted_replays"):
            require(copied[key] == 0, "Input copy invoked forbidden work")
        members, member_digest = read_json(copy_work / "selected227_members.json",
                                           copied["selected227_manifest_sha256"])
        origins = {r["module"]: r for r in members}
        require(len(origins) == 227 and emitted <= set(origins), "Copied closure incomplete")
        for row in pairs:
            for kind in ("source", "object"):
                require(origins[row["module"]][kind]["sha256"] == row[kind + "_sha256"],
                        "Copied origin differs")
        runtime, runtime_digest = read_json(runtime_work / "runtime_restoration_receipt.json")
        require(runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
                runtime["zip_sha256"] == plan["runtime"]["zip_sha256"] and
                runtime["installer_sha256"] == plan["runtime"]["installer_sha256"],
                "Runtime restoration is not the exact PASS")
        installed, _ = read_json(Path(plan["runtime"]["install_receipt"]),
                                 runtime["installer_receipt_sha256"])
        require(installed["installation_verified"] is True and
                installed["files_manifest_sha256"] == plan["runtime"]["manifest_sha256"],
                "Installed runtime evidence differs")
        for key in ("compiler_calls", "checker_calls", "runtime_builds",
                    "accepted_rebuilds", "accepted_replays"):
            require(runtime[key] == 0, "Runtime restoration executed a tool or proof")
        report["tools_before"] = tools_unchanged(plan)
        report["memory_available_before_build"] = memory_available()
        require(report["memory_available_before_build"] >=
                plan["resources"]["pre_build_memory_available_bytes"],
                "Insufficient real memory for the unchanged process cap")
        report["copied_pairs_before"] = inspect_pairs(copy_work / "lean", pairs)
        root = work / "lean"
        root.mkdir()
        for row in pairs:
            for suffix in (".lean", ".olean"):
                relative = row["module"].replace(".", "/") + suffix
                copy_new(copy_work / "lean" / relative, root / relative)
        staged = True
        report["staged_pairs_before"] = inspect_pairs(root, pairs)
        source = root / (target["module"].replace(".", "/") + ".lean")
        original_source = canonical(str(packet / target["source_file"]))
        require(sha(original_source) == target["source_sha256"] and
                original_source.stat().st_size == target["source_bytes"], "New source differs")
        imports = re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",
                             original_source.read_text(), re.MULTILINE)
        require(imports == target["direct_imports"], "New direct imports differ")
        require(not os.path.lexists(source.with_suffix(".olean")), "Target object already exists")
        copy_new(original_source, source)
        helper_path = packet / plan["builder"]["file"]
        require(sha(helper_path) == plan["builder"]["sha256"], "Trusted builder differs")
        saved_argv = sys.argv
        try:
            sys.argv = [str(helper_path)]
            spec = importlib.util.spec_from_file_location("p196_new_raw_trusted_builder", helper_path)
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
        report.update(status="BUILDER_STARTED_OUTCOME_PENDING", module=target["module"],
                      source_sha256=target["source_sha256"], closure_sha256=closure_digest,
                      copy_receipt_sha256=copy_digest, copied_members_sha256=member_digest,
                      runtime_restoration_sha256=runtime_digest,
                      builder_sha256=plan["builder"]["sha256"], builder_call_attempts=1,
                      builder_globals={"ROOT": str(root), "RUNTIME": str(builder.RUNTIME),
                                       "LEAN": str(builder.LEAN), "CHECKER": str(builder.CHECKER),
                                       "LEAN_PATH": builder.ENV["LEAN_PATH"],
                                       "LEAN_SYSROOT": builder.ENV["LEAN_SYSROOT"],
                                       "LEAN_NUM_THREADS": "1", "cpu": affinity[0]})
        write(output, report)
        builder.build(target["module"])
        original, location = original_receipt(root, target["module"])
        require(original is not None, "Original native receipt absent")
        report.update(verify_success(plan, root, source, original))
        report["original_builder_receipt"] = location
        report["original_builder_result"] = original
        report["status"] = "PASS_NEW_RAW_ORIGINAL_ROOT_INTAKE_PENDING"
        code = 0
    except BaseException as error:
        report.update(status="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED",
                      error={"type": type(error).__name__, "detail": str(error)})
    finally:
        if staged:
            try:
                report["copied_pairs_after"] = inspect_pairs(copy_work / "lean", pairs)
                report["staged_pairs_after"] = inspect_pairs(root, pairs)
                report["tools_after"] = tools_unchanged(plan)
                require(report["copied_pairs_after"] == report["copied_pairs_before"] and
                        report["staged_pairs_after"] == report["staged_pairs_before"] and
                        report["tools_after"] == report["tools_before"], "Input changed during gate")
                require(source is not None and sha(source) == plan["target"]["source_sha256"],
                        "New source changed during gate")
                report["all10_and_tools_and_source_unchanged"] = True
            except BaseException as error:
                report.update(status="FAILED_POST_BINDING_EVIDENCE_RETAINED",
                              post_binding_error={"type": type(error).__name__, "detail": str(error)})
                code = 2
        if plan is not None and root is not None:
            try:
                original, location = original_receipt(root, plan["target"]["module"])
                if original is not None:
                    report["original_builder_receipt"] = location
                    report["original_builder_result"] = original
            except BaseException as error:
                report.update(status="FAILED_ORIGINAL_RECEIPT_OBSERVATION_PRESERVED",
                              original_receipt_observation_error=type(error).__name__)
                code = 2
        write(output, report)
        print(json.dumps({k: v for k, v in report.items()
                          if not k.startswith(("copied_pairs_", "staged_pairs_"))
                          and k != "original_builder_result"}, sort_keys=True), flush=True)
    return code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True)
    parser.add_argument("--copy-work", required=True)
    parser.add_argument("--runtime-work", required=True)
    args = parser.parse_args()
    packet = canonical(str(Path(__file__).absolute().parent))
    work, copy_work, runtime_work = [canonical(v) for v in
                                    (args.work, args.copy_work, args.runtime_work)]
    paths = (packet, work, copy_work, runtime_work, Path("/dev/shm/p196-native-runtime36"))
    for i, a in enumerate(paths):
        for b in paths[i + 1:]:
            require(a != b and a not in b.parents and b not in a.parents,
                    "Independent input/output roots must be disjoint")
    require(not work.exists() and work.parent.is_dir(), "Fresh native work required")
    require(copy_work.is_dir() and runtime_work.is_dir(), "Input preparation is absent")
    work.mkdir(mode=0o700)
    return run(packet, work, copy_work, runtime_work)


if __name__ == "__main__":
    raise SystemExit(main())
