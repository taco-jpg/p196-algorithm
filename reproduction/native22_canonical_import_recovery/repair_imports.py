#!/usr/bin/env python3
"""Repair one exact canonical import closure; this script never performs kernel replay."""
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

TRANSFER_SHA = "70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060"
REGEN_SHA = "59736984ec357886ae243921d6050e2c3541ba79d39052de7b256151def10b8b"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def load_helper(name, path, digest):
    need(sha(path) == digest, "Helper source changed: " + name)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def save(path, value):
    temporary = path.with_suffix(".next")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temporary, path)

def paths_for(module, llvm):
    rel = module.replace(".", "/")
    library = "lean/.lake/build/lib/lean/" + rel
    ir = "lean/.lake/build/ir/" + rel
    mandatory = [library + s for s in (".olean", ".ilean", ".trace")] + [ir + ".c"]
    if llvm:
        mandatory.append(ir + ".bc")
    optional = [library + s for s in (".olean.hash", ".ilean.hash")]
    optional += [ir + s for s in (".c.hash", ".bc", ".bc.hash") if ir + s not in mandatory]
    return mandatory, optional

def complete_files(root, module, llvm):
    mandatory, optional = paths_for(module, llvm)
    need(all((root / p).is_file() for p in mandatory), "Incomplete Lake files: " + module)
    return [{"cache_path": p, "sha256": sha(root / p), "bytes": (root / p).stat().st_size}
            for p in mandatory + [p for p in optional if (root / p).is_file()]]

def check_files(root, files):
    for row in files:
        path = root / row["cache_path"]
        need(path.is_file() and path.stat().st_size == row["bytes"] and
             sha(path) == row["sha256"], "Recovered cache file changed: " + row["cache_path"])

def group_lean_sources(group_id, lean_root):
    observed = set()
    for directory in Path("/proc").iterdir():
        if not directory.name.isdigit():
            continue
        try:
            stat = (directory / "stat").read_text()
            fields = stat[stat.rfind(")") + 2:].split()
            if int(fields[2]) != group_id:
                continue
            args = (directory / "cmdline").read_bytes().split(b"\0")
            args = [x.decode(errors="replace") for x in args if x]
            if not args or Path(args[0]).name != "lean":
                continue
            for arg in args[1:]:
                if arg.endswith(".lean"):
                    path = Path(arg)
                    path = path if path.is_absolute() else lean_root / path
                    try:
                        relative = path.resolve().relative_to(lean_root.resolve())
                        observed.add(".".join(relative.with_suffix("").parts))
                    except ValueError:
                        observed.add("OUTSIDE_LEAN_ROOT:" + str(path.resolve()))
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError):
            continue
    return observed

def build_one(root, module, lake, regen, output, record, receipt, overlay, synchronous):
    label = "build_" + module.replace(".", "_")
    outpath, errpath = output / (label + ".stdout.log"), output / (label + ".stderr.log")
    row = {"module": module, "command": [str(lake), "-f", os.path.relpath(overlay, root / "lean"), "-v", "build", module],
           "lean_worker_threads": 1, "elaboration_async": False if synchronous else "SOURCE_DEFAULT", "scheduling_overlay_sha256": sha(overlay),
           "status": "STARTED", "wall_limit_seconds": 1200,
           "address_space_limit_max_bytes": 8 * 1024 ** 3, "observed_compiler_modules": []}
    record["attempts"].append(row)
    save(receipt, record)
    environment = os.environ.copy()
    environment["LEAN_NUM_THREADS"] = "1"
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    with outpath.open("wb") as out, errpath.open("wb") as err:
        child = subprocess.Popen(row["command"], cwd=root / "lean", env=environment,
                                 stdout=out, stderr=err, start_new_session=True,
                                 preexec_fn=regen.limits)
        seen = set()
        reason = None
        while child.poll() is None:
            seen |= group_lean_sources(child.pid, root / "lean")
            if seen - {module}:
                reason = "UNPLANNED_COMPILATION"
            elif time.monotonic() - start >= 1200:
                reason = "TIMEOUT_INCOMPLETE"
            if reason:
                os.killpg(child.pid, signal.SIGKILL)
                break
            time.sleep(0.05)
        row["exit_code"] = child.wait()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    row.update({"elapsed_seconds": time.monotonic() - start,
                "child_user_seconds": after.ru_utime - before.ru_utime,
                "child_system_seconds": after.ru_stime - before.ru_stime,
                "cumulative_child_peak_rss_kib": after.ru_maxrss,
                "observed_compiler_modules": sorted(seen),
                "stdout_sha256": sha(outpath), "stderr_sha256": sha(errpath)})
    row["status"] = reason or ("COMPLETED" if row["exit_code"] == 0 else "FAILED")
    save(receipt, record)
    if row["status"] != "COMPLETED":
        for label, path in (("stdout", outpath), ("stderr", errpath)):
            print("Failed compiler " + label + " tail (exact log retained):", flush=True)
            print(path.read_text(errors="replace")[-24000:], flush=True)
    need(row["status"] == "COMPLETED", "Cold cache repair incomplete: " + module)
    need("declaration uses 'sorry'" not in outpath.read_text() + errpath.read_text(),
         "Canonical compiler reported an admitted declaration")
    return row

def restore_completed_prefix(root, output, plan, inventory, modules, helper, originals, record, download_root):
    pin = plan["resume_from"]
    previous = helper.confined(download_root, pin["artifact_subdirectory"])
    raw = (previous / "repair_receipt.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest() == pin["receipt_sha256"], "Previous incomplete receipt differs")
    prior = json.loads(raw)
    need(prior["schema"] in ("p196-canonical-import-cache-repair-v1", "p196-canonical-import-cache-repair-v2") and
         prior["status"] == "FAILED_OR_INCOMPLETE" and
         prior["producer_sha256"] == pin["producer_sha256"] and
         prior["plan_sha256"] == pin["plan_sha256"] and
         prior["source_base"] == inventory["source_base"] and
         prior["inventory_sha256"] == plan["inventory_sha256"] and
         prior["official_kernel_replays"] == prior["ledger_writes"] == 0 and
         prior["new_proof_acceptance"] is False, "Unexpected previous repair boundary")
    previous_modules = [row["module"] for row in prior["completed"]]
    need(previous_modules == pin["completed_modules"] ==
         plan["recovery_order"][:len(previous_modules)], "Previous complete prefix changed")
    need(prior["active_module"] == pin["failed_module"] ==
         plan["recovery_order"][len(previous_modules)], "Previous failure moved")
    history = output / "history" / str(pin["run_id"])
    shutil.copytree(previous, history)
    toolchain = (root / "lean/lean-toolchain").read_bytes()
    recovered = []
    invalidation = plan.get("invalidate_prior_build_context", {})
    roots = set(invalidation.get("roots", []))
    invalidated = set(roots)
    need(roots <= set(previous_modules), "Invalidation root was not previously complete")
    for module in previous_modules:
        if set(modules[module]["imports"]) & invalidated:
            invalidated.add(module)
    need(invalidated == set(invalidation.get("modules", [])),
         "Build-context invalidation is not the exact prior descendant closure")
    invalidated_rows = []
    for original_row in prior["completed"]:
        row = json.loads(json.dumps(original_row))
        module = row["module"]
        need(row["source_sha256"] == modules[module]["source_sha256"] and
             row["git_blob"] == modules[module]["git_blob"] and
             row["imports"] == modules[module]["imports"], "Recovered source identity differs")
        mandatory, optional = paths_for(module, prior["llvm_backend"])
        files = {file["cache_path"]: file for file in row["files"]}
        need(len(files) == len(row["files"]) and
             set(mandatory) <= set(files) <= set(mandatory + optional), "Incomplete recovered products")
        incoming_files = {}
        for cache_path, file in files.items():
            need(file["artifact_member"] == "files/" + cache_path, "Recovered payload mapping differs")
            incoming = helper.confined(previous, file["artifact_member"])
            need(incoming.is_file() and incoming.stat().st_size == file["bytes"] and
                 sha(incoming) == file["sha256"], "Recovered payload bytes differ")
            incoming_files[cache_path] = incoming
        old = originals.get(module)
        old_binding = row["prior_acceptance"]
        if old is None:
            need(old_binding is None, "Previous cache products invented acceptance")
        else:
            need(old_binding is not None and
                 old_binding["accepted_key"] == old["expected"]["accepted_key"] and
                 old_binding["primary_report_sha256"] == old["report_sha256"] and
                 old_binding["byte_for_byte_retained_olean_equality"] is True,
                 "Previous official acceptance binding differs")
            prefix = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
            need(files[prefix + ".olean"]["sha256"] == old["identities"]["module.olean"]["sha256"],
                 "Recovered accepted object differs from original")
            original_trace = old["files"]["module.trace"]
            need(sha(original_trace) == old_binding["original_trace_sha256"] and
                 helper.replay_key(toolchain, incoming_files[prefix + ".olean"], original_trace) ==
                 old_binding["accepted_key"], "Historical acceptance fingerprint differs")
            if prior["schema"] == "p196-canonical-import-cache-repair-v1":
                need(files[prefix + ".trace"]["sha256"] == old_binding["original_trace_sha256"],
                     "Previous original trace differs")
                live_trace = helper.confined(previous, "generated_traces/" + module.replace(".", "/") + ".trace")
            else:
                live_trace = incoming_files[prefix + ".trace"]
            need(live_trace.is_file() and sha(live_trace) == old_binding["generated_trace_sha256"],
                 "Genuine previous build trace differs")
            evidence_member = "historical_acceptance/" + module.replace(".", "/") + ".trace"
            evidence = helper.confined(output, evidence_member)
            evidence.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original_trace, evidence)
            need(sha(evidence) == old_binding["original_trace_sha256"], "Historical trace copy differs")
            old_binding["historical_trace_artifact_member"] = evidence_member
            old_binding["live_trace_acceptance_not_inferred"] = True
            file = files[prefix + ".trace"]
            file["sha256"], file["bytes"] = sha(live_trace), live_trace.stat().st_size
            incoming_files[prefix + ".trace"] = live_trace
            generated_copy = output / "generated_traces" / (module.replace(".", "/") + ".trace")
            generated_copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(live_trace, generated_copy)
        if module in invalidated:
            for cache_path in mandatory + optional:
                target = helper.confined(root, cache_path)
                if target.exists():
                    helper.backup_existing(target, output / "invalidated_prior", module, target.name)
                    target.unlink()
            if old is not None:
                original_paths = helper.object_paths(root, module)
                for suffix in (".olean", ".trace"):
                    helper.install_file(old["files"]["module" + suffix], original_paths[suffix],
                                        old["identities"]["module" + suffix])
            invalidated_rows.append({"module": module, "source_sha256": row["source_sha256"],
                                     "previous_files": row["files"],
                                     "reason": invalidation["reason"]})
            continue
        for cache_path, file in files.items():
            incoming = incoming_files[cache_path]
            target = helper.confined(root, cache_path)
            if target.exists() and sha(target) != file["sha256"]:
                helper.backup_existing(target, output / "resume_prior", module, target.name[len(module.split(".")[-1]):])
            helper.install_file(incoming, target, file)
            exported = helper.confined(output, file["artifact_member"])
            helper.install_file(incoming, exported, file)
        check_files(root, row["files"])
        row["previous_repair_mode"] = row["mode"]
        row["mode"] = "REUSE_COMPLETE_PREVIOUS_REPAIR_PRODUCTS"
        recovered.append(row)
    record["completed"] = recovered
    record["restored_cache_prefix"] = {
        "original_run": pin["run_id"], "original_artifact": pin["artifact_id"],
        "receipt_sha256": pin["receipt_sha256"], "completed_modules": [row["module"] for row in recovered],
        "previous_complete_modules": previous_modules, "invalidated_build_context": invalidated_rows,
        "failed_module_reused": False, "prior_attempts_preserved": str(history.relative_to(output))}
    for field in ("compiler_version", "compiler_sha256", "lake_sha256", "llvm_backend",
                  "toolchain", "toolchain_sha256", "runtime_probe_sha256"):
        record[field] = prior[field]

def scheduling_overlay(root, output, synchronous=False):
    import tomllib
    original = (root / "lean/lakefile.toml").read_bytes()
    parsed = tomllib.loads(original.decode())
    need("weakLeanArgs" not in parsed, "Canonical weak argument configuration unexpectedly changed")
    flags = ["-j1", "-DElab.async=false"] if synchronous else ["-j1"]
    content = ("weakLeanArgs = " + json.dumps(flags) + "\n").encode() + original
    generated = tomllib.loads(content.decode())
    need(generated.pop("weakLeanArgs") == flags and generated == parsed,
         "Scheduling overlay changed package meaning")
    path = output / ("synchronous_lakefile.toml" if synchronous else "single_worker_lakefile.toml")
    if path.exists():
        need(path.read_bytes() == content, "Existing scheduling overlay changed")
    else:
        path.write_bytes(content)
    return path

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--plan", required=True)
    parser.add_argument("--download-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--phase", choices=("factoring", "remaining"), required=True)
    args = parser.parse_args()
    need(__debug__, "Python optimization is forbidden")
    root, output = args.root.resolve(), args.output.resolve()
    plan_path = root / args.plan
    plan = json.loads(plan_path.read_text())
    helper_root = Path(__file__).parent
    helper = load_helper("accepted_transfer", helper_root / "accepted_object_transfer.py", TRANSFER_SHA)
    regen = load_helper("genuine_regeneration", helper_root / "regenerate_lake_aux.py", REGEN_SHA)
    inventory_path = root / plan["inventory_path"]
    need(sha(inventory_path) == plan["inventory_sha256"], "Frozen closure inventory changed")
    inventory = json.loads(inventory_path.read_text())
    modules = {row["module"]: row for row in inventory["modules"]}
    order = plan["recovery_order"]
    need(len(order) == len(set(order)) and set(order) == set(modules), "Repair order changed its scope")
    visited = set()
    for module in order:
        row = modules[module]
        source = root / "lean" / (module.replace(".", "/") + ".lean")
        need(sha(source) == row["source_sha256"], "Frozen source differs: " + module)
        blob = subprocess.check_output(["git", "hash-object", str(source)], text=True).strip()
        need(blob == row["git_blob"], "Frozen Git blob differs: " + module)
        actual = [x for x in regen.header_imports(source.read_text()) if x.startswith("P196.")]
        expected = [x for x in row["imports"] if x.startswith("P196.")]
        need(actual == expected and set(actual) <= visited, "Import closure/order differs: " + module)
        visited.add(module)
    need(sha(root / "lean/lakefile.toml") == regen.LAKEFILE_SHA and
         not (root / "lean/lakefile.lean").exists(), "Package flags differ")
    need(json.loads((root / "lean/lake-manifest.json").read_text()).get("packages") == [],
         "Unexpected external package/plugin")
    toolchain, groups = helper.load_groups(root, plan)
    original_plan = helper.validate_exports(root, args.download_root.resolve(), plan, toolchain, groups)
    originals = {row["module"]: row for row in original_plan}
    for item in originals.values():
        need("module.trace" in item["files"], "Retained canonical object lacks its original trace")
    receipt = output / "repair_receipt.json"
    if args.phase == "factoring":
        need(not output.exists(), "Use a fresh cache-repair output")
        output.mkdir(parents=True)
        record = {"schema": "p196-canonical-import-cache-repair-v2", "status": "STARTED",
                  "cache_only": True, "official_kernel_replays": 0, "new_proof_acceptance": False,
                  "solver_calls": 0, "ledger_writes": 0, "completed": [], "attempts": [],
                  "source_base": inventory["source_base"], "inventory_sha256": sha(inventory_path),
                  "plan_sha256": sha(plan_path), "producer_sha256": sha(Path(__file__)),
                  "compiler_version": None, "llvm_backend": None,
                  "producer_commit": subprocess.check_output(["git", "rev-parse", "HEAD"],
                                                             cwd=root, text=True).strip()}
    else:
        need(receipt.is_file(), "Missing completed factoring-prefix receipt")
        record = json.loads(receipt.read_text())
        need(record["status"] == "FACTORING_PREFIX_READY" and
             record["plan_sha256"] == sha(plan_path) and record["producer_sha256"] == sha(Path(__file__)),
             "Resume boundary or producer identity changed")
        record["status"] = "CONTINUING_REMAINING_CLOSURE"
    if args.phase == "factoring" and "resume_from" in plan:
        restore_completed_prefix(root, output, plan, inventory, modules, helper, originals,
                                 record, args.download_root.resolve())
    save(receipt, record)

    compiler = Path(subprocess.check_output(["elan", "which", "lean"], cwd=root / "lean", text=True).strip()).resolve()
    lake = Path(subprocess.check_output(["elan", "which", "lake"], cwd=root / "lean", text=True).strip()).resolve()
    version = subprocess.check_output([str(compiler), "--version"], text=True).strip()
    need(all(version == report["compiler_version"] for _, report, _ in groups), "Official compiler differs")
    if args.phase == "factoring" and record["compiler_version"] is None:
        probe = output / "RuntimeBackendProbe.lean"
        probe.write_text('import Lean\n#eval IO.println (if Lean.Internal.hasLLVMBackend () then "LLVM_TRUE" else "LLVM_FALSE")\n')
        result = subprocess.run([str(compiler), str(probe)], cwd=root / "lean", text=True,
                                capture_output=True, timeout=60, preexec_fn=regen.limits)
        (output / "runtime_backend.stdout.log").write_text(result.stdout)
        (output / "runtime_backend.stderr.log").write_text(result.stderr)
        need(result.returncode == 0 and result.stdout.strip() in ("LLVM_TRUE", "LLVM_FALSE"),
             "Official backend probe failed")
        record.update({"compiler_version": version, "compiler_sha256": sha(compiler),
                       "lake_sha256": sha(lake), "llvm_backend": result.stdout.strip() == "LLVM_TRUE",
                       "toolchain": toolchain.decode().strip(),
                       "toolchain_sha256": hashlib.sha256(toolchain).hexdigest(),
                       "runtime_probe_sha256": sha(probe)})
    need(record["compiler_version"] == version and record["compiler_sha256"] == sha(compiler) and
         record["lake_sha256"] == sha(lake), "Runtime changed between phases")
    scheduling = plan["execution_scheduling"]
    need(scheduling["default_weak_lean_args"] == ["-j1"] and
         scheduling["synchronous_modules"] ==
         ["P196.Agent107FoldedTransducer.Agent107TransducerTablesChecks"],
         "Reviewed module-local scheduling boundary changed")
    overlays = {False: scheduling_overlay(root, output, False),
                True: scheduling_overlay(root, output, True)}
    record["scheduling_overlay_sha256"] = sha(overlays[False])
    record["scheduling_overlays_sha256"] = {
        "source_default": sha(overlays[False]), "synchronous": sha(overlays[True])}
    record["synchronous_modules"] = scheduling["synchronous_modules"]
    record["scheduling_policy"] = "Official Lake weakLeanArgs=[-j1]; only TablesChecks adds -DElab.async=false; canonical package and proof sources unchanged"
    llvm = record["llvm_backend"]
    ledger = root / "lean/.lake/kernel-replay-ok.json"
    ledger_before = sha(ledger) if ledger.exists() else None
    completed = {row["module"]: row for row in record["completed"]}
    for row in completed.values():
        check_files(root, row["files"])
    expected_prefix = plan["factoring_prefix"]
    need(order[:len(expected_prefix)] == expected_prefix, "Priority prefix differs")
    selected = expected_prefix if args.phase == "factoring" else order
    active = None
    try:
        for module in selected:
            if module in completed:
                continue
            active = module
            info = modules[module]
            imports = [x for x in info["imports"] if x.startswith("P196.")]
            need(set(imports) <= set(completed), "Cold dependency missing before target: " + module)
            for imported in imports:
                check_files(root, completed[imported]["files"])
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            need(sha(source) == info["source_sha256"], "Target source changed before repair")
            original = originals.get(module)
            accepted_before = None
            if original:
                paths = helper.object_paths(root, module)
                accepted_before = helper.replay_key(toolchain, paths[".olean"], paths[".trace"])
                need(accepted_before == original["expected"]["accepted_key"], "Retained accepted input differs")
            if module in plan["precompleted_auxiliary_modules"]:
                need(original is not None, "A precompleted module must have original acceptance")
                mode = "REUSE_VERIFIED_GENUINE_AUXILIARY_SUPPLEMENT"
                supplement_pin = plan["precompleted_auxiliary_modules"][module]
                supplement_path = args.download_root / supplement_pin["manifest_path"]
                need(sha(supplement_path) == supplement_pin["manifest_sha256"], "Precompleted supplement differs")
                metadata = json.loads(supplement_path.read_text())
                matches = [r for r in metadata["modules"] if r["module"] == module]
                need(metadata["status"] == "PASS_REQUIRED_ACCEPTED_AUXILIARIES_EXPORTED" and len(matches) == 1,
                     "Precompleted auxiliary record is incomplete")
                prior = matches[0]
                need(prior["accepted_key"] == accepted_before and
                     prior["source_sha256"] == info["source_sha256"], "Precompleted identity differs")
                for file in prior["files"]:
                    allowed, optional = paths_for(module, llvm)
                    need(file["cache_path"] in set(allowed + optional), "Foreign precompleted auxiliary path")
                    need(sha(root / file["cache_path"]) == file["sha256"], "Precompleted auxiliary bytes differ")
            else:
                mode = "NECESSARY_COLD_CACHE_COMPILATION"
                synchronous = module in scheduling["synchronous_modules"]
                build_one(root, module, lake, regen, output, record, receipt, overlays[synchronous], synchronous)
            need(sha(source) == info["source_sha256"], "Target source changed during repair")
            for imported in imports:
                check_files(root, completed[imported]["files"])

            prior_acceptance = None
            if original:
                paths = helper.object_paths(root, module)
                need(regen.same_bytes(paths[".olean"], original["files"]["module.olean"]),
                     "Cold output differs from retained accepted .olean: " + module)
                generated_trace = sha(paths[".trace"])
                generated_trace_copy = output / "generated_traces" / (module.replace(".", "/") + ".trace")
                generated_trace_copy.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(paths[".trace"], generated_trace_copy)
                evidence_member = "historical_acceptance/" + module.replace(".", "/") + ".trace"
                evidence = helper.confined(output, evidence_member)
                evidence.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original["files"]["module.trace"], evidence)
                need(sha(evidence) == original["identities"]["module.trace"]["sha256"] and
                     helper.replay_key(toolchain, paths[".olean"], evidence) == accepted_before,
                     "Historical accepted trace/key was not retained")
                group = next(g for g, _, _ in groups
                             if any(r["module"] == module for r in g["required_modules"]))
                prior_acceptance = {"accepted_key": accepted_before,
                                    "primary_report_sha256": group["report_sha256"],
                                    "primary_source_commit": group["source_commit"],
                                    "original_olean_sha256": sha(paths[".olean"]),
                                    "original_trace_sha256": sha(evidence),
                                    "historical_trace_artifact_member": evidence_member,
                                    "live_trace_acceptance_not_inferred": True,
                                    "generated_trace_sha256": generated_trace,
                                    "byte_for_byte_retained_olean_equality": True}
            files = complete_files(root, module, llvm)
            for file in files:
                source_file = root / file["cache_path"]
                member = "files/" + file["cache_path"]
                target = output / member
                target.parent.mkdir(parents=True, exist_ok=True)
                need(not target.exists(), "Duplicate cache payload")
                shutil.copyfile(source_file, target)
                need(sha(target) == file["sha256"] == sha(source_file), "Cache changed during export")
                file["artifact_member"] = member
            row = {"module": module, "source_sha256": info["source_sha256"],
                   "git_blob": info["git_blob"], "imports": info["imports"],
                   "mode": mode, "prior_acceptance": prior_acceptance, "files": files}
            completed[module] = row
            record["completed"].append(row)
            active = None
            save(receipt, record)
            print(json.dumps({"cache_module_complete": module, "count": len(completed),
                              "old_acceptance_retained": prior_acceptance is not None}), flush=True)
        need((sha(ledger) if ledger.exists() else None) == ledger_before, "Acceptance ledger changed")
        for row in completed.values():
            check_files(root, row["files"])
        record["status"] = "FACTORING_PREFIX_READY" if args.phase == "factoring" else "FULL_IMPORT_CLOSURE_READY"
        record["ledger_sha256_before_and_after"] = ledger_before
        bundle = {key: record[key] for key in
                  ("schema", "status", "cache_only", "official_kernel_replays", "new_proof_acceptance",
                   "solver_calls", "ledger_writes", "source_base", "inventory_sha256", "plan_sha256",
                   "producer_sha256", "producer_commit", "compiler_version", "compiler_sha256",
                   "lake_sha256", "llvm_backend", "toolchain", "toolchain_sha256")}
        bundle["scheduling_policy"] = record["scheduling_policy"]
        bundle["scheduling_overlay_sha256"] = record["scheduling_overlay_sha256"]
        bundle["scheduling_overlays_sha256"] = record["scheduling_overlays_sha256"]
        bundle["synchronous_modules"] = record["synchronous_modules"]
        bundle["modules"] = [completed[m] for m in order if m in completed]
        bundle["prior_receipts"] = []

        for group, report, raw in groups:
            covered = [r for r in group["required_modules"] if r["module"] in completed]
            if not covered:
                continue
            member = "prior_receipts/" + group["report_sha256"] + ".json"
            target = output / member
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                need(target.read_bytes() == raw, "Prior receipt payload changed")
            else:
                target.write_bytes(raw)
            bundle["prior_receipts"].append({"artifact_member": member,
                                              "sha256": group["report_sha256"],
                                              "source_commit": group["source_commit"],
                                              "required_modules": covered})
        snapshot = "factoring_prefix_bundle.json" if args.phase == "factoring" else "full_import_bundle.json"
        need(not (output / snapshot).exists(), "Do not overwrite a completed bundle snapshot")
        save(output / snapshot, bundle)
        record["latest_bundle"] = snapshot
        record["latest_bundle_sha256"] = sha(output / snapshot)
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE"
        record["error"] = str(error)
        record["active_module"] = active
        if active in originals:
            original = originals[active]
            paths = helper.object_paths(root, active)
            for suffix in (".olean", ".trace"):
                target = paths[suffix]
                if target.exists():
                    failed = output / "failed_active" / ("generated" + suffix)
                    failed.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(target, failed)
                helper.install_file(original["files"]["module" + suffix], target,
                                    original["identities"]["module" + suffix])
            record["failed_active_original_acceptance_restored"] = True
        raise
    finally:
        save(receipt, record)

if __name__ == "__main__":
    main()
