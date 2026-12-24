#!/usr/bin/env python3
"""Isolated selected-source gate; does not replace repository verification.

The manifest freezes source hashes and lists targets in dependency order.
Project imports must be either explicit accepted reuse pairs or earlier targets.
No dependencies are compiled implicitly. Only successful same-object replay and
imported endpoint audits install a new object into the declared object root.
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
MEMORY_BYTES = 8 * 1024**3
CPU_SECONDS = 1200
WALL_SECONDS = 1200


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))


def execute(command, cwd, env, log):
    start = time.monotonic()
    with log.open("wb") as stream:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=stream,
            stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits)
        timed_out = False
        try:
            code = process.wait(timeout=WALL_SECONDS)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
    return {"command": command, "cwd": str(cwd), "LEAN_PATH": env["LEAN_PATH"],
        "PATH_prefix": env["PATH"].split(os.pathsep)[0], "exit_code": code,
        "wall_timeout": timed_out, "seconds": time.monotonic() - start,
        "log": str(log), "log_sha256": digest(log),
        "address_space_limit_bytes": MEMORY_BYTES, "cpu_limit_seconds": CPU_SECONDS,
        "wall_limit_seconds": WALL_SECONDS, "LEAN_NUM_THREADS": "1"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--rules-only", action="store_true")
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    source_root = Path(manifest["source_root"]).resolve()
    object_root = Path(manifest["object_root"]).resolve()
    compiler = Path(manifest["compiler"]).resolve()
    checker = Path(manifest["checker"]).resolve()
    evidence = args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    rule_source = args.repository.resolve() / "tools/lean_source.py"
    spec = importlib.util.spec_from_file_location("canonical_lean_source", rule_source)
    rules = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rules)
    registry = json.loads((args.repository / "lean/registry.json").read_text())
    if set(registry["allowed_axioms"]) != ALLOWED:
        raise ValueError("Canonical allowed-axiom policy differs.")
    version = subprocess.run([str(compiler), "--version"], capture_output=True,
        text=True, check=True).stdout.strip()
    if "version 4.19.0," not in version:
        raise ValueError("The pinned Lean4.19.0 compiler is required.")
    report = {"schema": "p196.isolated-selected-gate.v1", "status": "incomplete",
        "started_utc": stamp(), "manifest_sha256": digest(args.manifest),
        "gate_source_sha256": digest(__file__),
        "compiler": str(compiler), "compiler_sha256": digest(compiler),
        "compiler_version": version, "checker": str(checker), "checker_sha256": digest(checker),
        "canonical_rules_sha256": digest(rule_source),
        "canonical_verifier_sha256": digest(args.repository / "tools/verify.py"),
        "allowed_axioms": sorted(ALLOWED), "targets": [], "reuse": manifest.get("reuse", {}),
        "canonical_repository_gate": False, "full_build": False}
    report_path = evidence / "receipt.json"
    write_json(report_path, report)
    accepted = {}
    try:
        for module, pins in manifest.get("reuse", {}).items():
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(\.[A-Za-z_][A-Za-z_0-9']*)+", module):
                raise ValueError("Invalid reused module name.")
            source = source_root / (module.replace(".", "/") + ".lean")
            obj = object_root / (module.replace(".", "/") + ".olean")
            if digest(source) != pins["source_sha256"] or digest(obj) != pins["object_sha256"]:
                raise ValueError("Accepted reuse pair mismatch: " + module)
            accepted[module] = pins
        names = [target["module"] for target in manifest["targets"]]
        if len(names) != len(set(names)):
            raise ValueError("Repeated selected module.")
        for number, target in enumerate(manifest["targets"]):
            module = target["module"]
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(\.[A-Za-z_][A-Za-z_0-9']*)+", module):
                raise ValueError("Invalid module name.")
            if not isinstance(target["endpoints"], list) or any(not isinstance(name, str) or
                not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(\.[A-Za-z_][A-Za-z_0-9']*)+", name)
                for name in target["endpoints"]):
                raise ValueError("Invalid endpoint name.")
            if len(target["endpoints"]) != len(set(target["endpoints"])):
                raise ValueError("Repeated endpoint name.")
            source = source_root / (module.replace(".", "/") + ".lean")
            if digest(source) != target["source_sha256"]:
                raise ValueError("Selected source hash mismatch: " + module)
            stripped = rules.strip(source.read_text())
            forbidden = [match.group(0) for match in rules.banned_matches(stripped)]
            forbidden += [match.group(0) for match in rules.meta_matches(stripped)]
            if forbidden:
                raise ValueError("Canonical source rules reject " + module + ": " + repr(forbidden))
            project_imports = [name for name in rules.imports(source.read_text()) if name.startswith("P196.")]
            missing = [name for name in project_imports if name not in accepted]
            if missing:
                raise ValueError("Unpinned or unordered project imports: " + repr(missing))
            selected = {"module": module, "source_sha256": digest(source), "status": "rules_passed",
                "project_imports": project_imports, "endpoints": target["endpoints"]}
            report["targets"].append(selected)
            if args.rules_only:
                accepted[module] = {"source_sha256": digest(source), "object_sha256": None}
                write_json(report_path, report)
                continue
            target_dir = evidence / (str(number).zfill(3) + "_" + module.replace(".", "_"))
            staging = target_dir / "objects"
            staged_object = staging / (module.replace(".", "/") + ".olean")
            staged_object.parent.mkdir(parents=True)
            env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(staging) + os.pathsep + str(object_root),
                PATH=str(compiler.parent) + os.pathsep + os.environ.get("PATH", ""))
            selected["status"] = "build_pending"
            write_json(report_path, report)
            selected["build"] = execute([str(compiler), "-j1", "-DwarningAsError=true", "-o",
                str(staged_object), str(source)], source_root, env, target_dir / "build.log")
            if selected["build"]["exit_code"] != 0:
                raise ValueError("Strict build failed: " + module)
            selected["object_sha256"] = digest(staged_object)
            selected["replay"] = execute([str(checker), module], source_root, env, target_dir / "replay.log")
            if selected["replay"]["exit_code"] != 0:
                raise ValueError("Official replay failed: " + module)
            audit_source = target_dir / "Audit.lean"
            audit_source.write_text("import " + module + "\n" + "".join(
                "#print axioms " + name + "\n" for name in target["endpoints"]))
            selected["audit_source_sha256"] = digest(audit_source)
            selected["audit"] = execute([str(compiler), "-j1", "-DwarningAsError=true", str(audit_source)],
                source_root, env, target_dir / "audit.log")
            text = (target_dir / "audit.log").read_text().replace("\n ", " ")
            found = {match.group(1): [name.strip() for name in (match.group(2) or "").split(",") if name.strip()]
                for match in AX.finditer(text)}
            selected["endpoint_axioms"] = found
            if selected["audit"]["exit_code"] != 0 or set(found) != set(target["endpoints"]):
                raise ValueError("Imported endpoint audit incomplete: " + module)
            if any(set(axioms) - ALLOWED for axioms in found.values()):
                raise ValueError("Forbidden endpoint axiom: " + module)
            if digest(source) != selected["source_sha256"] or digest(staged_object) != selected["object_sha256"]:
                raise ValueError("Source/object changed during gate: " + module)
            destination = object_root / (module.replace(".", "/") + ".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(staged_object, destination)
            selected["installed_object_sha256"] = digest(destination)
            if selected["installed_object_sha256"] != selected["object_sha256"]:
                raise ValueError("Object installation mismatch: " + module)
            accepted[module] = {"source_sha256": selected["source_sha256"], "object_sha256": selected["object_sha256"]}
            selected["status"] = "passed"
            write_json(report_path, report)
            print(json.dumps({"module": module, "status": "passed", "object_sha256": selected["object_sha256"]}), flush=True)
        for module, pins in manifest.get("reuse", {}).items():
            if digest(source_root / (module.replace(".", "/") + ".lean")) != pins["source_sha256"] or \
                digest(object_root / (module.replace(".", "/") + ".olean")) != pins["object_sha256"]:
                raise ValueError("Accepted dependency pair changed during gate: " + module)
        report["status"] = "rules_only_passed" if args.rules_only else "passed"
    except BaseException as error:
        report["status"] = "failed"
        report["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        report["completed_utc"] = stamp()
        write_json(report_path, report)


if __name__ == "__main__":
    main()
