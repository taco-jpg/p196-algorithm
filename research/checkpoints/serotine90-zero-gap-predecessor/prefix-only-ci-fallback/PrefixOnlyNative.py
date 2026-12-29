#!/usr/bin/env python3
"""NOT_EXECUTED template. Compile only two pinned Prefix-only modules.

This file never edits Git branches, workflows, the accepted source tree,
or a replay ledger. Provider objects are authenticated and imported intact.
Activation belongs to the Root-owned first-native claim for these exact two new modules.
"""
import argparse
import hashlib
import json
import os
import pathlib
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def identity(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}

def require_bytes(data, pin, label):
    if len(data) != pin["bytes"] or sha(data) != pin["sha256"]:
        raise RuntimeError("Byte identity mismatch: " + label)
    expected = pin.get("git_blob") or pin.get("computed_git_blob")
    if expected and blob(data) != expected:
        raise RuntimeError("Git blob identity mismatch: " + label)

def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", type=pathlib.Path, required=True)
    ap.add_argument("--evidence", type=pathlib.Path, required=True)
    ap.add_argument("--execute", action="store_true")
    args = ap.parse_args()
    if not args.execute:
        raise SystemExit("Template is unexecuted. Explicit --execute is required after scope adoption.")
    manifest_bytes = args.manifest.read_bytes()
    M = json.loads(manifest_bytes)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected template manifest status")
    if platform.system() != M["platform"]["system"] or platform.machine() != M["platform"]["machine"]:
        raise RuntimeError("This template requires the donor-compatible Linux x86_64 toolchain")
    root = pathlib.Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    work = pathlib.Path(tempfile.mkdtemp(prefix="p196-prefix-only-", dir=os.environ.get("RUNNER_TEMP")))
    src = work / "src"
    # All P196 objects share ONE package root to avoid package-prefix shadowing.
    lib = out / "objects" / "lib" / "lean"
    audits = out / "audits"
    for p in (src, lib, audits, out / "logs", out / "sources", out / "runtime"):
        p.mkdir(parents=True, exist_ok=True)
    (src / "lean-toolchain").write_text(M["toolchain"] + "\n")
    (out / "template-manifest.json").write_bytes(manifest_bytes)
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = M["toolchain"]
    env["LEAN_NUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    receipts = []
    provider_paths = []
    result = {
        "schema": "p196.prefix-only-native-result.v1",
        "status": "STARTED_NOT_VERIFIED",
        "template_manifest": identity(manifest_bytes),
        "new_modules": [x["module"] for x in M["targets"]],
        "provider_rebuilds": 0,
        "provider_replays": 0,
        "branch_mutations": 0,
        "workflow_mutations": 0,
        "ledger_mutations": 0,
        "native_stages": [],
    }
    write_json(out / "RESULT.json", result)

    def command(stage, argv, cwd=root, target=False, override=None):
        stage_env = env.copy()
        if override:
            stage_env.update(override)
        wall = M["limits"]["target_wall_seconds"] if target else M["limits"]["setup_wall_seconds"]
        record = {
            "stage": stage, "command": list(map(str, argv)), "cwd": str(cwd),
            "started_at_unix": time.time(), "wall_limit_seconds": wall,
            "target_stage": target,
        }
        write_json(out / "logs" / (stage + ".started.json"), record)
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        started = time.monotonic()
        def limits():
            if target:
                cpu = M["limits"]["target_cpu_seconds"]
                resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
                space = M["limits"]["target_address_space_bytes"]
                resource.setrlimit(resource.RLIMIT_AS, (space, space))
        process = subprocess.Popen(
            list(map(str, argv)), cwd=cwd, env=stage_env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            start_new_session=True, preexec_fn=limits if target else None,
        )
        timed_out = False
        try:
            output, _ = process.communicate(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                output, _ = process.communicate(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                output, _ = process.communicate()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        log_path = out / "logs" / (stage + ".log")
        log_path.write_bytes(output)
        record.update({
            "returncode": process.returncode, "timeout": timed_out,
            "elapsed_seconds": time.monotonic() - started,
            "child_user_seconds": after.ru_utime - before.ru_utime,
            "child_system_seconds": after.ru_stime - before.ru_stime,
            "cumulative_child_maxrss_kib": after.ru_maxrss,
            "log": identity(output),
        })
        receipts.append(record)
        print("P196_STAGE_RECEIPT " + json.dumps(record, sort_keys=True), flush=True)
        if target and not stage.endswith("-official-replay"):
            print(output.decode("utf-8", errors="replace"), flush=True)
        write_json(out / "logs" / (stage + ".json"), record)
        write_json(out / "STAGES.json", receipts)
        if target:
            result["native_stages"].append(record)
            write_json(out / "RESULT.json", result)
        if process.returncode != 0 or timed_out:
            raise RuntimeError("Stage failed: " + stage + "; original log preserved")
        return output

    def git_bytes(spec):
        return subprocess.check_output(["git", "cat-file", "blob", spec], cwd=root)

    def provider_unchanged():
        for path, pin in provider_paths:
            require_bytes(path.read_bytes(), pin, str(path))

    def audit_log(output, endpoint, stage):
        text = output.decode("utf-8", errors="replace")
        observed = {}
        for name, body in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text):
            if name in observed:
                raise RuntimeError("Duplicate axiom query in " + stage)
            observed[name] = [x.strip() for x in body.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
            if name in observed:
                raise RuntimeError("Duplicate axiom query in " + stage)
            observed[name] = []
        if set(observed) != {endpoint}:
            raise RuntimeError("Missing or unexpected endpoint axiom output in " + stage)
        if not set(observed[endpoint]).issubset(set(M["allowed_axioms"])):
            raise RuntimeError("Unapproved axiom dependency in " + stage)
        if "sorryAx" in text or re.search(r"(^|\n).*error:", text):
            raise RuntimeError("Error or admitted dependency in " + stage)
        write_json(out / "logs" / (stage + ".axioms.json"), observed)
        return observed

    try:
        actual_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        actual_ref = os.environ.get("GITHUB_REF")
        if actual_ref and actual_ref != "refs/heads/" + M["branch"]:
            raise RuntimeError("Wrong CI branch for this two-module scope")
        result["source_commit"] = actual_commit
        result["source_ref"] = actual_ref
        command("fetch-donor-commit", ["git", "fetch", "--filter=blob:none", "--no-tags", "--depth=1", "origin", M["historical_donor_commit"]])
        archives = {}
        for archive in M["archives"]:
            data = git_bytes(M["historical_donor_commit"] + ":" + archive["path"])
            require_bytes(data, archive, archive["path"])
            dest = out / (archive["name"] + "-original.tar.gz")
            dest.write_bytes(data)
            archives[archive["name"]] = dest
        providers = []
        for provider in M["providers"]:
            restored = {}
            with tarfile.open(archives[provider["archive"]], "r:gz") as tf:
                all_names = [x.name for x in tf.getmembers()]
                if len(all_names) != len(set(all_names)):
                    raise RuntimeError("Duplicate archive member")
                for pin in provider["members"]:
                    member = tf.getmember(pin["member"])
                    if not member.isfile():
                        raise RuntimeError("Provider member is not a regular file")
                    stream = tf.extractfile(member)
                    if stream is None:
                        raise RuntimeError("Provider member cannot be read")
                    data = stream.read()
                    require_bytes(data, pin, pin["member"])
                    module_path = pathlib.Path(*provider["module"].split("."))
                    suffix = {"source": ".lean", "object": ".olean", "trace": ".trace"}[pin["kind"]]
                    dest = (src if pin["kind"] == "source" else lib) / module_path.with_suffix(suffix)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(data)
                    provider_paths.append((dest, pin))
                    restored[pin["kind"]] = data
                    receipt = out / "sources" / (provider["module"] + suffix)
                    receipt.write_bytes(data)
            if blob(restored["source"]) != provider["source_git_blob"]:
                raise RuntimeError("Provider source pin mismatch")
            key = sha(M["toolchain"].encode() + restored["object"] + restored["trace"])
            if key != provider["object_trace_key"]:
                raise RuntimeError("Provider object/trace/toolchain key mismatch")
            providers.append({
                "module": provider["module"], "object_trace_key": key,
                "source": identity(restored["source"]), "object": identity(restored["object"]),
                "trace": identity(restored["trace"]), "recompiled": False, "replayed": False,
            })
        write_json(out / "PROVIDERS.json", providers)
        provider_unchanged()

        target_rows = []
        for target in M["targets"]:
            source = git_bytes(target["source"].get("git_blob") or target["source"]["computed_git_blob"])
            audit = git_bytes(target["audit"].get("git_blob") or target["audit"]["computed_git_blob"])
            require_bytes(source, target["source"], target["module"] + " source")
            require_bytes(audit, target["audit"], target["module"] + " audit")
            # Full source review is already frozen; this check enforces the fixed dependency scope.
            imports = [x.strip() for x in source.decode("utf-8").splitlines() if x.startswith("import ")]
            if imports != ["import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]:
                raise RuntimeError("Unexpected target dependency scope")
            module_path = pathlib.Path(*target["module"].split("."))
            source_path = src / module_path.with_suffix(".lean")
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (out / "sources" / (target["module"] + ".lean")).write_bytes(source)
            audit_path = audits / (target["module"].split(".")[-1] + "Audit.lean")
            audit_path.write_bytes(audit)
            object_path = lib / module_path.with_suffix(".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            if object_path.exists():
                raise RuntimeError("New target unexpectedly already has an object")
            target_rows.append((target, source_path, audit_path, object_path))
        command("install-pinned-toolchain", ["elan", "toolchain", "install", M["toolchain"]])
        version = command("lean-version", ["lean", "--version"], cwd=src).decode().strip()
        if not version.startswith(M["lean_version_prefix"]):
            raise RuntimeError("Wrong Lean version")
        sysroot = command("lean-prefix", ["lean", "--print-prefix"], cwd=src).decode().strip()
        if not pathlib.Path(sysroot, "lib", "lean", "Std.olean").is_file():
            raise RuntimeError("Pinned toolchain has no precompiled Std")
        result["lean_version"] = version
        checker = work / "official-checker"
        checker.mkdir()
        command("checker-git-init", ["git", "init"], cwd=checker)
        command("checker-fetch-pinned-source", ["git", "fetch", "--no-tags", "--depth=1", M["checker"]["repository"], M["checker"]["source_commit"]], cwd=checker)
        command("checker-checkout-pinned-source", ["git", "checkout", "--detach", "FETCH_HEAD"], cwd=checker)
        found_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checker, text=True).strip()
        if found_commit != M["checker"]["source_commit"]:
            raise RuntimeError("Wrong official checker source commit")
        if (checker / "lean-toolchain").read_text().strip() != M["toolchain"]:
            raise RuntimeError("Checker toolchain mismatch")
        require_bytes((checker / "Main.lean").read_bytes(), M["checker"]["main"], "official checker Main.lean")
        require_bytes((checker / "lakefile.toml").read_bytes(), M["checker"]["lakefile"], "official checker lakefile.toml")
        command("checker-build-library", ["lake", "build", "Lean4Checker"], cwd=checker)
        command("checker-build-executable", ["lake", "build", "lean4checker"], cwd=checker)
        command("checker-tracked-source-unchanged", ["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker)
        executable = checker / ".lake" / "build" / "bin" / "lean4checker"
        if not executable.is_file():
            raise RuntimeError("Official checker executable was not produced")
        checker_bytes = executable.read_bytes()
        checker_pin = {
            "source_commit": found_commit, "toolchain": M["toolchain"],
            "executable": identity(checker_bytes),
            "historical_executable_sha256": M["checker"]["historical_executable_sha256"],
            "matches_historical_executable": sha(checker_bytes) == M["checker"]["historical_executable_sha256"],
            "custody": "Actual executable built from the clean pinned official source; a different binary hash is not represented as the historical executable.",
        }
        (out / "runtime" / "lean4checker").write_bytes(checker_bytes)
        (out / "runtime" / "Main.lean").write_bytes((checker / "Main.lean").read_bytes())
        write_json(out / "CHECKER.json", checker_pin)
        result["checker"] = checker_pin
        # Official Lean Path.lean confirms LEAN_SYSROOT and LEAN_PATH semantics.
        source_env = {"LEAN_PATH": str(lib), "LEAN_SYSROOT": sysroot}
        result["modules"] = []
        for target, source_path, audit_path, object_path in target_rows:
            leaf = target["module"].split(".")[-1]
            provider_unchanged()
            compiler_output = command(leaf + "-compile",
                ["lean", "-o", object_path, str(source_path.relative_to(src))],
                cwd=src, target=True, override=source_env)
            if not object_path.is_file():
                raise RuntimeError("Compiler reported success without target object")
            compiled = identity(object_path.read_bytes())
            audit_log(compiler_output, target["endpoint"], leaf + "-compile")
            provider_unchanged()
            command(leaf + "-official-replay",
                [executable, "--verbose", target["module"]],
                cwd=src, target=True, override=source_env)
            if identity(object_path.read_bytes()) != compiled:
                raise RuntimeError("Target object changed during replay")
            imported_output = command(leaf + "-imported-audit",
                ["lean", audit_path], cwd=src, target=True, override=source_env)
            observed = audit_log(imported_output, target["endpoint"], leaf + "-imported-audit")
            provider_unchanged()
            row = {"module": target["module"], "source": target["source"],
                "audit": target["audit"], "object": compiled, "endpoint": target["endpoint"],
                "observed_axioms": observed[target["endpoint"]],
                "compile": "PASS", "official_replay": "PASS", "imported_full_audit": "PASS"}
            result["modules"].append(row)
            write_json(out / "RESULT.json", result)
        provider_unchanged()
        result["status"] = "PASS_TWO_NEW_MODULES"
        print("P196_TARGET_ACCEPTANCE " + json.dumps(result["modules"], sort_keys=True), flush=True)
        result["conjecture_status"] = "P196 is not resolved by these conditional physical inverse lemmas"
    except BaseException as exc:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
        write_json(out / "RESULT.json", result)
        raise
    finally:
        result["finished_at_unix"] = time.time()
        write_json(out / "RESULT.json", result)
        print("P196_FINAL_RESULT " + json.dumps(result, sort_keys=True), flush=True)
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path.name != "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = identity(path.read_bytes())
        write_json(out / "SHA256SUMS.json", sums)

if __name__ == "__main__":
    main()
