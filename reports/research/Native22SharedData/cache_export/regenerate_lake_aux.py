#!/usr/bin/env python3
"""Regenerate genuine Lake auxiliaries only when staged proof objects are byte-identical."""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import time
from pathlib import Path

HELPER_SHA = "70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060"
LAKEFILE_SHA = "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647"
NAME = re.compile(r"(?:P196|Std|Lean|Init)(?:\.[A-Za-z0-9_]+)*")
MODULE = re.compile(r"P196(?:\.[A-Za-z0-9_]+)+\Z")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def same_bytes(left, right):
    if left.stat().st_size != right.stat().st_size:
        return False
    with left.open("rb") as a, right.open("rb") as b:
        while True:
            x, y = a.read(1 << 20), b.read(1 << 20)
            if x != y:
                return False
            if not x:
                return True

def header_imports(text):
    """Conservative lexer for the pinned sources' ordinary module headers."""
    i, n = 0, len(text)
    def skip(j):
        while j < n:
            if text[j].isspace():
                j += 1
            elif text.startswith("--", j):
                k = text.find("\n", j)
                j = n if k < 0 else k + 1
            elif text.startswith("/-", j):
                depth, j = 1, j + 2
                while depth and j < n:
                    if text.startswith("/-", j):
                        depth, j = depth + 1, j + 2
                    elif text.startswith("-/", j):
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
                require(depth == 0, "Unclosed header comment")
            else:
                break
        return j
    def token(j, word):
        return text.startswith(word, j) and (j + len(word) == n or
                not (text[j + len(word)].isalnum() or text[j + len(word)] == "_"))
    i = skip(i)
    imports = []
    if token(i, "prelude"):
        i = skip(i + 7)
    else:
        imports.append("Init")
    while token(i, "import"):
        i = skip(i + 6)
        count = 0
        while True:
            match = NAME.match(text, i)
            if match is None:
                break
            end = match.end()
            require(end == n or text[end].isspace() or text.startswith("--", end)
                    or text.startswith("/-", end), "Unsupported import identifier")
            imports.append(match.group())
            count += 1
            i = skip(end)
        require(count > 0, "Unsupported import header")
    return list(dict.fromkeys(imports))

def limits():
    cap = 8 * 1024 ** 3
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        cap = min(cap, hard)
    if soft != resource.RLIM_INFINITY:
        cap = min(cap, soft)
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

def write_record(path, record):
    tmp = path.with_suffix(".next")
    tmp.write_text(json.dumps(record, indent=2) + "\n")
    os.replace(tmp, path)

def execute(command, cwd, environment, output, label, record, receipt, timeout):
    stdout, stderr = output / (label + ".stdout.log"), output / (label + ".stderr.log")
    row = {"label": label, "command": command, "cwd": str(cwd),
           "timeout_seconds": timeout, "address_space_limit_bytes": 8 * 1024 ** 3,
           "status": "STARTED", "started_unix": time.time()}
    record["processes"].append(row)
    record["lean_invocations"] += 1
    write_record(receipt, record)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.monotonic()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        child = subprocess.Popen(command, cwd=cwd, env=environment, stdout=out, stderr=err,
                                 start_new_session=True, preexec_fn=limits)
        row["pid"] = child.pid
        write_record(receipt, record)
        try:
            row["exit_code"] = child.wait(timeout=timeout)
            row["status"] = "COMPLETED" if row["exit_code"] == 0 else "FAILED"
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            row["exit_code"] = child.wait()
            row["status"] = "TIMEOUT_INCOMPLETE"
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    row.update({"elapsed_seconds": time.monotonic() - started,
                "child_user_seconds": after.ru_utime - before.ru_utime,
                "child_system_seconds": after.ru_stime - before.ru_stime,
                "cumulative_child_peak_rss_kib": after.ru_maxrss,
                "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr)})
    write_record(receipt, record)
    require(row["status"] == "COMPLETED", "Incomplete process: " + label)
    return stdout.read_text()

def import_inventory(root, source_module, source_pins, toolchain_root, helper, toolchain, keys):
    pending = header_imports((root / "lean" / (source_module.replace(".", "/") + ".lean")).read_text())
    seen, result = set(), []
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = module.replace(".", "/")
        if module.startswith("P196."):
            source = root / "lean" / (rel + ".lean")
            require(source.is_file(), "Missing imported source: " + module)
            source_sha = sha(source)
            require(source_sha == source_pins.get(module), "Imported source pin differs: " + module)
            paths = helper.object_paths(root, module)
            require(paths[".olean"].is_file(), "Missing imported object: " + module)
            trace = paths[".trace"] if paths[".trace"].exists() else None
            key = helper.replay_key(toolchain, paths[".olean"], trace)
            require(keys.get(module) == key, "Imported accepted key absent or different: " + module)
            row = {"module": module, "source_path": str(source), "source_sha256": source_sha,
                   "olean_path": str(paths[".olean"]), "olean_sha256": sha(paths[".olean"]),
                   "trace_path": str(trace) if trace else None,
                   "trace_sha256": sha(trace) if trace else None, "accepted_key": key}
            pending.extend(header_imports(source.read_text()))
        else:
            path = toolchain_root / "lib/lean" / (rel + ".olean")
            require(path.is_file(), "Missing official runtime import: " + module)
            row = {"module": module, "olean_path": str(path), "olean_sha256": sha(path),
                   "official_toolchain_module": True}
        result.append(row)
    return sorted(result, key=lambda row: row["module"])

def check_inventory(rows):
    for row in rows:
        for field in ("source", "olean", "trace"):
            path = row.get(field + "_path")
            if path is not None:
                require(sha(Path(path)) == row[field + "_sha256"],
                        "Imported input changed: " + row["module"] + " " + field)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    require(__debug__, "Do not run with Python optimization")
    root = args.root.resolve()
    output = args.output.resolve()
    require(not output.exists(), "Use a fresh output directory")
    require(not output.is_relative_to(root / "lean"), "Stage outputs outside the Lean source/cache tree")
    output.mkdir(parents=True)
    receipt = output / "supplement_manifest.json"
    record = {"schema": "p196-source-bound-lake-auxiliary-supplement-v1",
              "status": "STARTED",
              "provenance_mode": "genuine_auxiliary_regeneration_after_missing_owner_cache",
              "official_kernel_replays": 0, "new_proof_acceptance": False, "solver_calls": 0,
              "ledger_writes": 0, "p196_compilations": 0, "lean_invocations": 0,
              "modules": [], "processes": [], "unavailable_optional": [],
              "bc_retention_policy": "Generate genuine .bc only if the pinned runtime reports LLVM support.",
              "output_installation": "Only staged supplement payloads; original accepted objects/traces are untouched."}
    write_record(receipt, record)
    try:
        manifest_path = root / args.manifest
        manifest_raw = manifest_path.read_bytes()
        manifest = json.loads(manifest_raw)
        record["plan_sha256"] = hashlib.sha256(manifest_raw).hexdigest()
        record["exporter_sha256"] = sha(Path(__file__))
        record["accepted_source_base"] = manifest["accepted_source_base"]
        record["failed_cache_attempt"] = manifest["failed_cache_attempt"]
        helper_path = Path(__file__).with_name("accepted_object_transfer.py")
        require(sha(helper_path) == HELPER_SHA, "Accepted helper changed")
        spec = importlib.util.spec_from_file_location("accepted_transfer", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        toolchain, groups = helper.load_groups(root, manifest)
        before = helper.check_objects(root, toolchain, groups, False)
        record["accepted_before"] = before

        require(sha(root / "lean/lakefile.toml") == LAKEFILE_SHA and
                not (root / "lean/lakefile.lean").exists(), "Canonical package flags changed")
        package_manifest = json.loads((root / "lean/lake-manifest.json").read_text())
        require(package_manifest.get("packages") == [], "Unexpected package dependency or plugin")
        ledger = root / "lean/.lake/kernel-replay-ok.json"
        ledger_before = sha(ledger) if ledger.exists() else None
        keys = json.loads(ledger.read_text()) if ledger.exists() else {}
        targets = {}
        for group, report, raw in groups:
            for row in group["required_modules"]:
                targets[row["module"]] = (row, group, report)
                previous = keys.get(row["module"])
                require(previous in (None, row["accepted_key"]), "Existing target ledger key differs")
                keys[row["module"]] = row["accepted_key"]
        order = manifest["regeneration_modules"]
        require(len(order) == len(set(order)) and set(order) == set(targets),
                "Regeneration allowlist must equal the required accepted modules")
        require(all(MODULE.fullmatch(module) for module in order), "Invalid target module")
        record["regeneration_modules"] = order
        record["toolchain"] = toolchain.decode().strip()
        record["toolchain_sha256"] = hashlib.sha256(toolchain).hexdigest()
        record["export_commit"] = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        lean_root = root / "lean"
        compiler = Path(subprocess.check_output(["elan", "which", "lean"], cwd=lean_root, text=True).strip()).resolve()
        require(compiler.is_file(), "Pinned compiler absent")
        record["compiler_path"] = str(compiler)
        record["compiler_sha256"] = sha(compiler)
        environment = os.environ.copy()
        environment["LEAN_PATH"] = str(lean_root / ".lake/build/lib/lean")
        version = execute([str(compiler), "--version"], lean_root, environment, output,
                          "compiler_version", record, receipt, 60).strip()
        require(all(version == report["compiler_version"] for _, report, _ in groups),
                "Compiler version differs from primary acceptance")
        record["compiler_version"] = version
        runtime = Path(execute([str(compiler), "--print-prefix"], lean_root, environment, output,
                               "compiler_prefix", record, receipt, 60).strip()).resolve()
        probe = output / "RuntimeBackendProbe.lean"
        probe.write_text('import Lean\n#eval IO.println (if Lean.Internal.hasLLVMBackend () then "LLVM_TRUE" else "LLVM_FALSE")\n')
        backend_output = execute([str(compiler), str(probe)], lean_root, environment, output,
                                 "runtime_backend", record, receipt, 60)
        require(backend_output.strip() in ("LLVM_TRUE", "LLVM_FALSE"), "Unexpected backend probe output")
        llvm = backend_output.strip() == "LLVM_TRUE"
        record["llvm_backend_probe_performed"] = True
        record["llvm_backend"] = llvm
        record["runtime_probe_sha256"] = sha(probe)

        inventories = {}
        for module in order:
            _, _, report = targets[module]
            inventories[module] = import_inventory(root, module, report["source_modules_sha256"],
                                                    runtime, helper, toolchain, keys)
        record["import_preflight"] = inventories
        record["all_requested_imports_present_before_compilation"] = True
        write_record(receipt, record)
        for index, module in enumerate(order):
            expected, group, report = targets[module]
            rel = module.replace(".", "/")
            source = lean_root / (rel + ".lean")
            require(sha(source) == expected["source_sha256"], "Target source changed")
            check_inventory(inventories[module])
            paths = helper.object_paths(root, module)
            original_trace = paths[".trace"] if paths[".trace"].exists() else None
            require(helper.replay_key(toolchain, paths[".olean"], original_trace) ==
                    expected["accepted_key"], "Target accepted fingerprint changed")
            staged = output / "staging" / rel
            staged.parent.mkdir(parents=True, exist_ok=True)
            generated_olean = Path(str(staged) + ".olean")
            destinations = {
                ".ilean": Path("lean/.lake/build/lib/lean") / (rel + ".ilean"),
                ".c": Path("lean/.lake/build/ir") / (rel + ".c")}
            if llvm:
                destinations[".bc"] = Path("lean/.lake/build/ir") / (rel + ".bc")
            generated = {ext: output / "files" / dest for ext, dest in destinations.items()}
            for path in generated.values():
                path.parent.mkdir(parents=True, exist_ok=True)
            command = [str(compiler), rel + ".lean", "-R", ".",
                       "-o", str(generated_olean), "-i", str(generated[".ilean"]),
                       "-c", str(generated[".c"])]
            if llvm:
                command += ["-b", str(generated[".bc"])]
            command += ["--json"]
            record["p196_compilations"] += 1
            record["active_module"] = module
            execute(command, lean_root, environment, output, "module_" + str(index).zfill(3),
                    record, receipt, 1200)
            require(generated_olean.is_file(), "Compiler did not produce staged .olean")
            require(same_bytes(generated_olean, paths[".olean"]),
                    "Regenerated .olean is not byte-identical to accepted object: " + module)
            check_inventory(inventories[module])
            require(sha(source) == expected["source_sha256"], "Target source changed during regeneration")
            require(sha(compiler) == record["compiler_sha256"], "Compiler changed")
            require(helper.replay_key(toolchain, paths[".olean"], original_trace) ==
                    expected["accepted_key"], "Original object/trace changed")
            row = {"module": module, "source_sha256": expected["source_sha256"],
                   "accepted_key": expected["accepted_key"],
                   "primary_report_sha256": group["report_sha256"],
                   "primary_source_commit": group["source_commit"],
                   "olean_sha256": sha(paths[".olean"]),
                   "trace_sha256": sha(original_trace) if original_trace else None,
                   "regenerated_olean_sha256": sha(generated_olean),
                   "regenerated_olean_bytes": generated_olean.stat().st_size,
                   "byte_for_byte_olean_equality": True, "files": []}
            for ext, path in generated.items():
                require(path.is_file(), "Compiler did not produce genuine auxiliary " + ext)
                row["files"].append({"cache_path": destinations[ext].as_posix(),
                                     "artifact_member": path.relative_to(output).as_posix(),
                                     "sha256": sha(path), "bytes": path.stat().st_size})
            record["modules"].append(row)
            record["active_module"] = None
            write_record(receipt, record)
            generated_olean.unlink()
        after = helper.check_objects(root, toolchain, groups, False)
        require(before == after, "Accepted input object identities changed")
        require((sha(ledger) if ledger.exists() else None) == ledger_before, "Ledger changed")
        record["accepted_after"] = after
        record["ledger_sha256_before_and_after"] = ledger_before
        record["status"] = "PASS_REQUIRED_ACCEPTED_AUXILIARIES_EXPORTED"
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE"
        record["error"] = str(error)
        raise
    finally:
        write_record(receipt, record)
        print(json.dumps({"status": record["status"], "modules": len(record["modules"]),
                          "p196_compilations": record["p196_compilations"],
                          "official_kernel_replays": 0}))

if __name__ == "__main__":
    main()
