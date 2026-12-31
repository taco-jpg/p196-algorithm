"""Execute the exact bounded original-manifest reader cases on GitHub CI."""
import ast
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
SOURCE_MAP = {"bytes":2484,"sha256":"388380e8b3f01ee02361c499c93b47a624e80b106ac522bad2d4f7c722a09fac","git_blob":"a665c41895414c34ac3d5a9c25719eadce374019"}
LIMITS = {"cpu_seconds": 180, "wall_seconds": 240, "address_space_bytes": 1073741824}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    need(path.is_file() and not path.is_symlink(), "Missing regular input")
    need(path.resolve().is_relative_to(ROOT), "Input outside exact probe directory")
    return path.read_bytes()


def child_limits():
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main():
    need(len(sys.argv) == 2, "Expected one evidence-directory argument")
    evidence = Path(sys.argv[1]).resolve()
    need(not evidence.exists(), "Evidence directory already exists")
    evidence.mkdir(parents=True)
    map_raw = read(ROOT / "source-map.json")
    need(identity(map_raw) == SOURCE_MAP, "Exact source map changed")
    source = json.loads(map_raw)
    need(source["expected_cases"] == 56 and len(source["files"]) == 7, "Exact case/input scope")
    bodies = {}
    for name, pin in source["files"].items():
        path = ROOT / name
        raw = read(path)
        need(identity(raw) == pin, "Complete input identity mismatch: " + name)
        bodies[name] = raw
        if name.endswith(".py"):
            ast.parse(raw.decode("utf-8"), filename=name)
    inverse = json.loads(bodies["dispatcher-correspondence.json"])
    before = inverse["whole_before_utf8"]
    after = before
    for span in inverse["spans"]:
        need(after.count(span["before"]) == 1, "Nonunique dispatcher forward span")
        after = after.replace(span["before"], span["after"], 1)
    need(after == inverse["whole_after_utf8"], "Dispatcher forward reconstruction")
    need(after.encode() == bodies["tools/audit_checkpoints.py"], "Actual amended dispatcher differs")
    reverse = after
    for span in reversed(inverse["spans"]):
        need(reverse.count(span["after"]) == 1, "Nonunique dispatcher inverse span")
        reverse = reverse.replace(span["after"], span["before"], 1)
    need(reverse == before and identity(before.encode()) == source["dispatch_before"]
         and identity(after.encode()) == source["dispatch_after"], "Complete dispatcher inverse")
    need(inverse["native43_helper"] == source["files"]["tools/audit_original_native_manifests.py"],
         "Existing Native43 helper identity changed")
    old_line = "                 or inspect_original_native_manifests(name, value, rows, check=check, root=ROOT)\n"
    need(before.count(old_line) == after.count(old_line) == 1, "Existing Native43 dispatch changed")
    fixture = json.loads(bodies["fixtures/original-manifests.json"])
    table = json.loads(bodies["tools/fixed_original_manifest_bindings.json"])
    need(len(fixture["records"]) == len(table) == 18, "Exact original body count")
    seen = set()
    for row in fixture["records"]:
        pin = identity(row["complete_utf8"].encode())
        need(pin == row["identity"] == table[pin["git_blob"]]["identity"]
             and pin["git_blob"] not in seen, "Complete frozen fixture mismatch")
        seen.add(pin["git_blob"])
    need(set(table) == seen and sum(len(r["original_roles"]) for r in table.values()) == 27,
         "Exact original role binding")
    test_ast = ast.parse(bodies["tools/tests/test_fixed_original_manifests.py"].decode())
    classes = [n for n in test_ast.body if isinstance(n, ast.ClassDef)
               and n.name == "FixedOriginalManifestTests"]
    need(len(classes) == 1, "Exact original case class")
    case_names = sorted(n.name for n in classes[0].body if isinstance(n, ast.FunctionDef)
                        and n.name.startswith("test"))
    need(len(case_names) == 56, "Exact original case methods")
    command = [sys.executable, "-I", "-B", str(ROOT / "tools/tests/test_fixed_original_manifests.py"),
               "--fixtures", str(ROOT / "fixtures/original-manifests.json"),
               "--evidence", str(evidence / "case-report.json")]
    started = time.monotonic()
    child = subprocess.run(command, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                           timeout=LIMITS["wall_seconds"], preexec_fn=child_limits,
                           env={"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8",
                                "PYTHONDONTWRITEBYTECODE": "1"})
    (evidence / "cases.stdout").write_bytes(child.stdout)
    (evidence / "cases.stderr").write_bytes(child.stderr)
    print(child.stderr.decode("utf-8", errors="replace"), end="", flush=True)
    print(child.stdout.decode("utf-8", errors="replace"), end="", flush=True)
    need(child.returncode == 0, "Original Python case command failed")
    report_raw = (evidence / "case-report.json").read_bytes()
    report = json.loads(report_raw)
    need(report["status"] == "PASS" and report["tests_run"] == report["expected"] == 56
         and report["case_names"] == case_names and report["failures"] == []
         and report["errors"] == [] and report["skipped"] == [], "Complete exact case gate")
    need(report["helper"] == source["files"]["tools/audit_fixed_original_manifests.py"]
         and report["binding_table"] == source["files"]["tools/fixed_original_manifest_bindings.json"]
         and report["tests"] == source["files"]["tools/tests/test_fixed_original_manifests.py"]
         and report["fixture_pack"] == source["files"]["fixtures/original-manifests.json"]
         and report["native_invocations"] == report["original_endpoint_requests"] == 0,
         "Actual report identity/scope binding")
    result = {"schema": "p196.fixed-original-manifest-probe-result.v1", "status": "PASS",
              "source_map": SOURCE_MAP, "case_report": identity(report_raw),
              "cases": 56, "original_bodies": 18, "original_roles": 27,
              "dispatcher_forward_inverse": True, "native43_helper_and_dispatch_literal": True,
              "command": command, "returncode": child.returncode,
              "duration_seconds": time.monotonic() - started, "limits": LIMITS,
              "stdout": identity(child.stdout), "stderr": identity(child.stderr),
              "native_invocations": 0, "original_endpoint_requests": 0,
              "canonical_repository_checks": "pending integration"}
    (evidence / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
