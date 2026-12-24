#!/usr/bin/env python3
"""Prepare or serially verify one new module; never rebuild accepted imports.

Default invocation is a Python-only preflight. Native execution additionally
requires --execute, a recorded --queue-claim, --source-sha256, and an explicit
named-endpoint JSON file. This controller is not a canonical repository gate.
"""
from pathlib import Path
import argparse
import collections
import datetime
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
STAGE = BASE / "stage"
MANIFEST = STAGE / "dependency_manifest.json"
EVIDENCE = BASE / "evidence" / "triple_support_native"
MODULE = "P196.Actual196NongrowthAdjacency.TripleSupport"
PREFIX = "P196.Actual196NongrowthAdjacency."
SOURCE = STAGE / (MODULE.replace(".", "/") + ".lean")
OBJECT = SOURCE.with_suffix(".olean")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MEMORY_BYTES = 8 * 1024**3
TIMEOUT_SECONDS = 1200


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def write_json(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temporary, path)


def capacity():
    return {name: dict(zip(("total", "used", "free"), shutil.disk_usage(name)))
            for name in ("/tmp", "/workspace")}


def lean_code(text):
    """Remove nested comments and strings for conservative token checks."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                quoted = False
                i += 1
            else:
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def project_imports(path):
    imports = []
    for line in lean_code(Path(path).read_text()).splitlines():
        if re.match(r"^\s*import\s+", line):
            imports.extend(x for x in line.split()[1:] if x.startswith("P196."))
    return imports


def check_pins(manifest):
    original = manifest["original_pins"]
    if sha(original["path"]) != original["sha256"]:
        raise RuntimeError("Original accepted dependency pin file changed")
    modules = {row["module"] for row in manifest["dependencies"]}
    for row in manifest["dependencies"]:
        for kind in ("lean", "olean"):
            item = row[kind]
            path = Path(item["stage_path"])
            if not path.is_symlink() or str(path.resolve()) != item["resolved_target"]:
                raise RuntimeError("Dependency link changed: " + str(path))
            if sha(path) != item["sha256"]:
                raise RuntimeError("Dependency bytes changed: " + str(path))
        missing = set(project_imports(row["lean"]["stage_path"])) - modules
        if missing:
            raise RuntimeError("Incomplete transitive project closure: " + str(missing))
    for key in ("compiler", "checker"):
        pin = manifest["runtime"][key]
        if sha(pin["path"]) != pin["sha256"]:
            raise RuntimeError("Runtime bytes changed: " + key)
    return modules


def read_endpoints(path):
    data = json.loads(Path(path).read_text())
    names = data if isinstance(data, list) else data["endpoints"]
    if not names or not all(isinstance(x, str) for x in names):
        raise RuntimeError("A nonempty explicit endpoint list is required")
    names = [name if name.startswith(PREFIX) else PREFIX + name for name in names]
    if len(names) != len(set(names)):
        raise RuntimeError("Duplicate named audit endpoint")
    if any(not re.fullmatch(r"P196\.Actual196NongrowthAdjacency\.(?:[A-Za-z_][A-Za-z_0-9']*\.)*[A-Za-z_][A-Za-z_0-9']*", name)
           for name in names):
        raise RuntimeError("Invalid endpoint identifier")
    return names


def parse_axioms(text, endpoints):
    pattern = re.compile(r"'([^\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    rows = pattern.findall(text)
    counts = collections.Counter(name for name, _ in rows)
    if counts != collections.Counter(endpoints):
        raise RuntimeError("Imported audit did not report each exact endpoint once: " + str(counts))
    parsed = {}
    for name, group in rows:
        used = {part.strip() for part in group.split(",") if part.strip()}
        if not used <= ALLOWED_AXIOMS:
            raise RuntimeError("Disallowed axioms at " + name + ": " + str(sorted(used)))
        parsed[name] = sorted(used)
    return parsed


def set_limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (TIMEOUT_SECONDS, TIMEOUT_SECONDS))


def find_reuse(label, key, current_object):
    for path in sorted(EVIDENCE.glob("attempt-*/receipt.json"), reverse=True):
        prior = json.loads(path.read_text())
        row = prior.get("stages", {}).get(label, {})
        if (row.get("status") == "passed" and row.get("reuse_key") == key
                and row.get("object_sha256_after") == current_object
                and current_object is not None):
            log = Path(row["log"])
            if log.is_file() and sha(log) == row["log_sha256"]:
                answer = dict(row)
                answer["reused_from_receipt"] = str(path)
                return answer
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--execute", action="store_true")
    parser.add_argument("--queue-claim", default="")
    parser.add_argument("--source-sha256")
    parser.add_argument("--endpoints", default=str(BASE / "TripleSupport.endpoints.json"))
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    modules = check_pins(manifest)
    preflight = {"status": "PREPARED_NO_NATIVE_COMMANDS", "module": MODULE,
                 "source": str(SOURCE), "source_exists": SOURCE.is_file(),
                 "endpoints": args.endpoints, "endpoints_exist": Path(args.endpoints).is_file(),
                 "dependency_manifest_sha256": sha(MANIFEST),
                 "project_dependency_count": len(modules), "capacity": capacity(),
                 "controller_sha256": sha(__file__), "native_commands_started": 0}
    if SOURCE.is_file():
        preflight["source_sha256"] = sha(SOURCE)
        if SOURCE.is_symlink():
            raise RuntimeError("The new target source must be a regular file")
        if args.source_sha256 and preflight["source_sha256"] != args.source_sha256:
            raise RuntimeError("Final source hash mismatch")
        code = lean_code(SOURCE.read_text())
        banned = re.search(r"\b(sorry|admit|axiom|native_decide)\b", code)
        if banned:
            raise RuntimeError("Forbidden source token: " + banned.group())
        if set(project_imports(SOURCE)) - modules:
            raise RuntimeError("New source has an unpinned project import")
        preflight["source_project_imports"] = project_imports(SOURCE)
    if Path(args.endpoints).is_file():
        preflight["endpoint_count"] = len(read_endpoints(args.endpoints))
        preflight["endpoint_file_sha256"] = sha(args.endpoints)
    if not args.execute:
        print(json.dumps(preflight, indent=2))
        return
    if not args.queue_claim or not args.source_sha256:
        raise RuntimeError("Explicit queue claim and final source hash are required for --execute")
    if not SOURCE.is_file() or SOURCE.is_symlink():
        raise RuntimeError("Place the one new regular source file in the prepared stage")
    if OBJECT.is_symlink():
        raise RuntimeError("Refusing to overwrite a linked object")
    if sha(SOURCE) != args.source_sha256:
        raise RuntimeError("Final source hash mismatch")
    code = lean_code(SOURCE.read_text())
    banned = re.search(r"\b(sorry|admit|axiom|native_decide)\b", code)
    if banned:
        raise RuntimeError("Forbidden source token: " + banned.group())
    if set(project_imports(SOURCE)) - modules:
        raise RuntimeError("New source has an unpinned project import")
    endpoints = read_endpoints(args.endpoints)
    audit_text = "import " + MODULE + "\n\n" + "\n".join(
        "#print axioms " + name for name in endpoints) + "\n"
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    ordinal = 1
    while (EVIDENCE / ("attempt-" + str(ordinal).zfill(4))).exists():
        ordinal += 1
    attempt = EVIDENCE / ("attempt-" + str(ordinal).zfill(4))
    attempt.mkdir()
    receipt = attempt / "receipt.json"
    (attempt / "TripleSupport.source.lean.txt").write_bytes(SOURCE.read_bytes())
    audit = attempt / "ImportedNamedEndpoints.lean"
    audit.write_text(audit_text)
    runtime = manifest["runtime"]
    lean = runtime["compiler"]["path"]
    checker = runtime["checker"]["path"]
    env = os.environ.copy()
    env.update(LEAN_PATH=str(STAGE), LEAN_SYSROOT=runtime["sysroot"], LEAN_NUM_THREADS="1")
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
    fingerprint = digest({"source": args.source_sha256, "manifest": sha(MANIFEST),
                          "controller": sha(__file__), "memory": MEMORY_BYTES,
                          "timeout": TIMEOUT_SECONDS, "threads": 1})
    record = {"schema": "serotine29-triple-support-exact-object/v1", "status": "running",
              "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "queue_claim": args.queue_claim, "module": MODULE,
              "source_sha256": args.source_sha256, "source": str(SOURCE),
              "controller_sha256": sha(__file__), "dependency_manifest": str(MANIFEST),
              "dependency_manifest_sha256": sha(MANIFEST), "runtime": runtime,
              "endpoints": endpoints, "audit_source_sha256": sha(audit),
              "limits": {"address_space_bytes": MEMORY_BYTES, "cpu_seconds": TIMEOUT_SECONDS,
                         "wall_seconds": TIMEOUT_SECONDS, "threads": 1},
              "capacity_before": capacity(), "stages": {}, "native_commands_started": 0,
              "dependency_builds": 0, "dependency_replays": 0,
              "canonical_repository_gate": "not run"}
    write_json(receipt, record)

    def stage(label, command):
        check_pins(manifest)
        if sha(SOURCE) != args.source_sha256:
            raise RuntimeError("Source changed before " + label)
        old_object = sha(OBJECT) if OBJECT.exists() else None
        reuse_key = digest([fingerprint, label, sha(audit) if label == "imported_axiom_audit" else None])
        reused = find_reuse(label, reuse_key, old_object)
        if reused is not None:
            record["stages"][label] = reused
            write_json(receipt, record)
            print(json.dumps({"stage": label, "status": "reused_exact_pass"}), flush=True)
            return reused
        if label == "strict_compile" and OBJECT.exists():
            if OBJECT.stat().st_nlink > 1:
                raise RuntimeError("Refusing to replace a multiply linked object")
            archived = attempt / "prior_target_object.olean"
            os.replace(OBJECT, archived)
            record["prior_object"] = {"path": str(archived), "sha256": old_object}
        elif label != "strict_compile" and old_object is None:
            raise RuntimeError("No compiled target object for " + label)
        log = attempt / (label + ".log")
        started = time.monotonic()
        row = {"command": command, "cwd": str(STAGE), "reuse_key": reuse_key,
               "environment": {k: env[k] for k in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS", "PATH")},
               "source_sha256_before": sha(SOURCE), "object_sha256_before": old_object,
               "log": str(log), "status": "running", "timed_out": False}
        record["stages"][label] = row
        record["native_commands_started"] += 1
        write_json(receipt, record)
        proc = None
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=STAGE, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=set_limits,
                                        start_new_session=True)
                try:
                    row["exit_code"] = proc.wait(timeout=TIMEOUT_SECONDS)
                except subprocess.TimeoutExpired:
                    row["timed_out"] = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait(timeout=5)
                    row["exit_code"] = proc.returncode
        except BaseException as error:
            row["exception"] = type(error).__name__ + ": " + str(error)
            if proc is not None and proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=5)
            row.setdefault("exit_code", proc.returncode if proc is not None else None)
        row["elapsed_seconds"] = time.monotonic() - started
        row["source_sha256_after"] = sha(SOURCE) if SOURCE.exists() else None
        row["object_sha256_after"] = sha(OBJECT) if OBJECT.exists() else None
        row["log_sha256"] = sha(log) if log.exists() else None
        try:
            check_pins(manifest)
            row["dependencies_and_runtime_unchanged"] = True
        except Exception as error:
            row["dependencies_and_runtime_unchanged"] = False
            row["pin_failure"] = str(error)
        okay = (row["exit_code"] == 0 and not row["timed_out"] and not row.get("exception")
                and row["source_sha256_after"] == args.source_sha256
                and row["object_sha256_after"] is not None
                and row["dependencies_and_runtime_unchanged"])
        if label != "strict_compile":
            okay = okay and row["object_sha256_after"] == old_object
        row["status"] = "passed" if okay else "failed"
        write_json(receipt, record)
        print(json.dumps({"stage": label, "status": row["status"], "exit_code": row["exit_code"],
                          "seconds": row["elapsed_seconds"], "timed_out": row["timed_out"]}), flush=True)
        if not okay:
            raise RuntimeError(label + " failed; exact attempt preserved at " + str(attempt))
        return row

    try:
        strict = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                  "-R", str(STAGE), "-o", str(OBJECT), str(SOURCE)]
        stage("strict_compile", strict)
        compiled_object = sha(OBJECT)
        stage("official_same_object_replay", [checker, "-v", MODULE])
        audited = stage("imported_axiom_audit", [lean, "-j1", "-DElab.async=false",
                                               "-DwarningAsError=true", str(audit)])
        record["axioms"] = parse_axioms(Path(audited["log"]).read_text(), endpoints)
        if sha(OBJECT) != compiled_object or sha(SOURCE) != args.source_sha256:
            raise RuntimeError("Source or exact compiled object changed during final checks")
        check_pins(manifest)
        record["object_sha256"] = compiled_object
        record["status"] = "PASS_STANDALONE_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT"
    except BaseException as error:
        record["status"] = "FAILED_ATTEMPT_PRESERVED"
        record["failure"] = type(error).__name__ + ": " + str(error)
        record["capacity_after"] = capacity()
        write_json(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt),
                          "failure": record["failure"]}), flush=True)
        return 1
    record["capacity_after"] = capacity()
    write_json(receipt, record)
    write_json(attempt / "VERIFIED.json", record)
    print(json.dumps({"status": record["status"], "receipt": str(receipt),
                      "source_sha256": args.source_sha256, "object_sha256": compiled_object,
                      "endpoint_count": len(endpoints)}), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main() or 0)
    except Exception as error:
        print(json.dumps({"status": "PREFLIGHT_FAILED_NO_NATIVE_COMMAND",
                          "error": type(error).__name__ + ": " + str(error)}), flush=True)
        sys.exit(1)
