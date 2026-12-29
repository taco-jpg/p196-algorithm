#!/usr/bin/env python3
"""Run the reviewed tests, official runtime gate, and exact isolated project once."""
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys
import time

HERE = Path(__file__).absolute().parent
def load_local(name):
    spec = importlib.util.spec_from_file_location(name, HERE/(name+".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module
P = load_local("policy")
S = load_local("supervisor")

def now():
    return dt.datetime.now(dt.timezone.utc)

def check_files(manifest):
    actual = {}
    need = P.need
    for path, expected in manifest["files"].items():
        P.safe_path(path)
        actual[path] = P.file_identity(HERE/path, manifest["file_limits"][path])
        need(actual[path] == expected, "Exact reviewed controller file: " + path)
    return actual

def validate_tests(directory, names):
    capture = P.strict_json(P.read_exact(directory/"receipt.json", 4*P.MIB))
    P.need(capture["passed"], "Actual wrapper tests failed")
    stdout = P.read_exact(directory/"stdout.txt", 4*P.MIB)
    stderr = P.read_exact(directory/"stderr.txt", 4*P.MIB).decode("utf-8")
    P.need(stdout == b"", "No undeclared test stdout")
    observed = re.findall(r"^(test_[A-Za-z0-9_]+) \([^\n]+\) \.\.\. ok$", stderr, re.MULTILINE)
    P.need(observed == names and len(set(observed)) == 22, "All22 actual methods once in order")
    P.need(re.search(r"\nRan 22 tests in [0-9.]+s\n\nOK\n?$", stderr) is not None and
           not re.search(r"\.\.\. (?:FAIL|ERROR|skipped)|FAILED|unexpected success", stderr),
           "Zero test errors failures skips")
    return {"actual_methods": observed, "tests": 22, "errors": 0, "failures": 0, "skips": 0,
            "native_calls": 0, "HTTP_calls": 0, "capture": P.file_identity(directory/"receipt.json", 4*P.MIB)}

def inventory(root):
    result, size = {}, 0
    for directory, dirs, files in os.walk(root, followlinks=False):
        for name in dirs:
            P.no_symlink(Path(directory)/name)
        for name in files:
            path = P.no_symlink(Path(directory)/name)
            relative = path.relative_to(root).as_posix()
            P.need(len(result) < P.LIMITS["evidence_files"], "Evidence file-count limit")
            pin = P.file_identity(path, P.GIB)
            size += pin["bytes"]
            P.need(size <= P.LIMITS["evidence_bytes"], "Complete evidence byte bound")
            result[relative] = pin
    return {"files": result, "count": len(result), "bytes": size}

def admit_publication(work, bootstrap):
    work, bootstrap = P.no_symlink(work), P.no_symlink(bootstrap)
    P.need(bootstrap.is_dir(), "Existing bounded bootstrap evidence")
    result = {"schema": "p196.isolated14.publication-admission.v1",
              "publish_complete": False, "payload_deleted": False,
              "native_acceptance": False, "error": None,
              "complete_custody_claim": False, "evidence": None, "bootstrap": None}
    try:
        P.need((work/"evidence").is_dir(), "Actual evidence directory required")
        result["evidence"] = inventory(work/"evidence")
        result["bootstrap"] = inventory(bootstrap)
        result["publish_complete"] = True
        raw = (json.dumps(result, indent=2, sort_keys=True)+"\n").encode()
        P.need(len(raw) <= P.MIB and
               result["evidence"]["count"]+result["bootstrap"]["count"]+1 <= P.LIMITS["evidence_files"] and
               result["evidence"]["bytes"]+result["bootstrap"]["bytes"]+len(raw) <= P.LIMITS["evidence_bytes"],
               "Combined complete publication within unchanged caps")
    except BaseException as error:
        result["publish_complete"] = False
        result["error"] = type(error).__name__ + ": " + str(error)
        result["evidence"] = None
        result["bootstrap"] = None
    P.write_json(bootstrap/"publication-admission.json", result, P.MIB)
    output = P.no_symlink(os.environ["GITHUB_OUTPUT"])
    with output.open("a") as stream:
        stream.write("publish_complete=" + ("true" if result["publish_complete"] else "false") + "\n")
        stream.flush()
        os.fsync(stream.fileno())
    print(json.dumps({"publish_complete": result["publish_complete"],
                      "error": result["error"], "payload_deleted": False,
                      "complete_custody_claim": False}, sort_keys=True))
    return 0 if result["publish_complete"] else 1


def main():
    P.need(len(sys.argv) == 2, "driver.py NEW_WORK_DIRECTORY")
    os.umask(0o077)
    work = P.no_symlink(sys.argv[1])
    P.need(work.is_absolute() and not work.exists(), "New absolute private work root")
    work.mkdir(mode=0o700)
    evidence = work/"evidence"
    evidence.mkdir()
    summary = {"schema": "p196.isolated14.execution.v1", "status": "FAILED",
               "error": None, "phase": "preflight", "tests": None, "runtime": None,
               "project": None, "source_unchanged": False, "started_at": now().isoformat(),
               "active_7492_execution": False, "canonical_native_acceptance": False,
               "global_mathematical_acceptance": False, "original_Actions_requests": 0,
               "ref_writes": 0, "source_before": None, "source_after": None}
    manifest, before = None, None
    try:
        raw_manifest = P.read_exact(HERE/"manifest.json", P.MIB)
        manifest_pin = P.bytes_identity(raw_manifest)
        P.need(manifest_pin["sha256"] == os.environ["P196_MANIFEST_SHA256"], "Rendered current manifest")
        manifest = P.strict_json(raw_manifest)
        P.need(manifest["schema"] == "p196.isolated14.manifest.v1" and
               manifest["limits"] == P.LIMITS, "Exact current manifest and limits")
        manifest["_identity"] = manifest_pin
        before = check_files(manifest)
        summary["source_before"] = P.write_json(evidence/"controller-before.json", before)
        controls = {}
        for role in ("SOURCE", "INPUT", "AUTHORITY"):
            raw = P.read_exact(HERE/("Root-"+role+".json"), P.MIB)
            pin = P.bytes_identity(raw)
            P.need(pin["sha256"] == os.environ["P196_"+role+"_SHA256"], "Rendered exact Root "+role)
            P.write_new(evidence/("Root-"+role+".json"), raw)
            controls[role] = (P.strict_json(raw), pin)
        event = P.strict_json(P.read_exact(os.environ["GITHUB_EVENT_PATH"], 4*P.MIB))
        P.validate_context(os.environ, event)
        P.validate_controls(manifest, controls["SOURCE"][0], controls["INPUT"][0],
                            controls["AUTHORITY"][0], controls["SOURCE"][1],
                            controls["INPUT"][1], now())
        authority = controls["AUTHORITY"][0]
        P.check_phase_time(authority, now(), P.LIMITS["runtime_seconds"] +
                          P.LIMITS["verification_seconds"] + P.LIMITS["test_seconds"] + 120)
        P.write_new(evidence/"manifest.json", raw_manifest)
        for name in ("subjects.json", "runtime-provenance.json", "checker-source.json"):
            P.write_new(evidence/name, P.read_exact(HERE/name, manifest["file_limits"][name]))
        P.write_json(evidence/"invocation.json", {
            "controller": os.environ["GITHUB_SHA"], "branch": P.BRANCH, "before": P.PARENT,
            "run_id": os.environ["GITHUB_RUN_ID"], "attempt": 1,
            "actor": P.ACTOR_ID, "repository_id": P.REPOSITORY_ID,
            "manifest": manifest_pin, "source": controls["SOURCE"][1],
            "input": controls["INPUT"][1], "authority": controls["AUTHORITY"][1],
            "subject": manifest["subject"], "Root_adoption": manifest["Root_physical_adoption"]})
        bundle = P.strict_json(P.read_exact(HERE/"subjects.json", 4*P.MIB))
        files = P.validate_bundle(bundle, manifest)
        project = work/"project"
        project.mkdir()
        for path, raw in files.items():
            P.write_new(project/path, raw)
        home = work/"home"
        home.mkdir()
        environment = P.clean_environment(home)
        summary["phase"] = "wrapper-tests"
        tests = S.run("wrapper-tests", [sys.executable, "-I", "-B", str(HERE/"test_wrapper.py"), "-v"],
                      HERE, environment, evidence/"tests", P.LIMITS["test_seconds"])
        summary["tests"] = validate_tests(evidence/"tests", manifest["required_test_names"])
        P.write_json(evidence/"tests.json", summary["tests"])
        summary["phase"] = "official-runtime"
        P.check_phase_time(authority, now(), P.LIMITS["runtime_seconds"] +
                          P.LIMITS["verification_seconds"] + 60)
        runtime = S.run("official-runtime", [sys.executable, "-I", "-B", str(HERE/"runtime.py"),
            str(HERE/"runtime-provenance.json"), str(HERE/"checker-source.json"),
            str(work/"runtime"), str(evidence/"runtime")], HERE, environment,
            evidence/"runtime-command", P.LIMITS["runtime_seconds"])
        P.need(runtime["passed"], "Complete official runtime preparation required")
        ready_path = evidence/"runtime/runtime-ready.json"
        ready = P.strict_json(P.read_exact(ready_path, P.MIB))
        P.need(ready["status"] == "EXACT_OFFICIAL_RUNTIME_READY" and
               ready["native_project_execution"] is False, "Official runtime gate")
        runtime_expected = P.strict_json(P.read_exact(project/"SOURCE-MANIFEST.json", P.MIB))["runtime"]["binaries"]
        P.need(ready["binaries"] == runtime_expected, "Exact three runtime identities")
        for role, path in (("lean", ready["lean"]), ("checker", ready["checker"]),
                           ("shared_library", str(Path(ready["library"])/"libleanshared.so"))):
            P.need(P.file_identity(path, P.GIB) == runtime_expected[role], "Whole runtime-ready binary")
        library = P.strict_json(P.read_exact(evidence/"runtime/official-library.json", 16*P.MIB))
        catalog = P.strict_json(P.read_exact(evidence/"runtime/archive-members.json", 16*P.MIB))
        P.need(catalog["complete"] is True, "Complete official archive catalog")
        for relative, pin in library.items():
            P.need(catalog["catalog"].get("lib/lean/"+relative, {}).get("identity") == pin,
                   "Project admission uses the complete official archive")
        summary["runtime"] = P.file_identity(ready_path, P.MIB)
        summary["phase"] = "isolated-project"
        P.check_phase_time(authority, now(), P.LIMITS["verification_seconds"])
        native = S.run("isolated-project", [sys.executable, "-I", "-B", str(project/"verify.py"),
            "--lean", ready["lean"], "--checker", ready["checker"],
            "--output", str(evidence/"project")], project, environment,
            evidence/"project-command", P.LIMITS["verification_seconds"])
        P.need(native["passed"], "Actual isolated verifier failure is retained")
        receipt_path = evidence/"project/receipt.json"
        receipt = P.strict_json(P.read_exact(receipt_path, 4*P.MIB))
        project_manifest = P.strict_json(P.read_exact(project/"SOURCE-MANIFEST.json", P.MIB))
        P.validate_verification(receipt, project_manifest, library, evidence/"project")
        summary["project"] = P.file_identity(receipt_path, 4*P.MIB)
        summary["phase"] = "complete"
        summary["status"] = "COMPLETE_ISOLATED14_ONLY"
    except BaseException as error:
        summary["error"] = type(error).__name__ + ": " + str(error)
    finally:
        try:
            if manifest is not None and before is not None:
                after = check_files(manifest)
                summary["source_after"] = P.write_json(evidence/"controller-after.json", after)
                summary["source_unchanged"] = after == before
            if not summary["source_unchanged"]:
                summary["status"] = "FAILED"
            summary["finished_at"] = now().isoformat()
            summary["passed"] = summary["status"] == "COMPLETE_ISOLATED14_ONLY" and summary["error"] is None
            P.write_json(evidence/"summary.json", summary)
            listing = inventory(evidence)
            listing["custody_file_is_self_excluded"] = True
            custody_raw = (json.dumps(listing, indent=2, sort_keys=True)+"\n").encode()
            P.need(len(custody_raw) <= 16*P.MIB and
                   listing["count"]+1 <= P.LIMITS["evidence_files"] and
                   listing["bytes"]+len(custody_raw) <= P.LIMITS["evidence_bytes"],
                   "Whole evidence including its custody record fits")
            P.write_new(evidence/"custody.json", custody_raw)
            print(json.dumps({"status": summary["status"], "evidence": str(evidence),
                              "files_before_custody": listing["count"], "bytes": listing["bytes"],
                              "native_canonical_credit": False}, sort_keys=True))
        except BaseException as error:
            print("Evidence finalization failed: " + type(error).__name__, file=sys.stderr)
            return 1
    return 0 if summary["passed"] else 1

if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--publication":
        sys.exit(admit_publication(sys.argv[2], sys.argv[3]))
    sys.exit(main())
