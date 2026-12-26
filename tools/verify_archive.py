#!/usr/bin/env python3
"""Rebuild math_v7's archived Lean in an isolated, fully registered project.

The historical ZIP remains unchanged. Every archived .lean file, and the exact
active-source dependency closure it imports, goes through the ordinary verifier.
The default address-space limit preserves the repository's 8 GiB per-process
budget. The archive documents some files needing about 9 GB; increasing the
limit is an explicit historical verification choice, not main-branch compliance.
"""
import argparse
import collections
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import subprocess
import sys
import time
import threading
import zipfile

from lean_source import banned_matches, imports, meta_matches, strip

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    tmp.replace(path)


def read_bundle(archive):
    source = {}
    grouped = collections.defaultdict(list)
    prefix = PurePosixPath("math_v7/lean")
    with zipfile.ZipFile(io.BytesIO(archive.read_bytes())) as z:
        for entry in z.infolist():
            if entry.is_dir() or not entry.filename.endswith(".lean"):
                continue
            name = PurePosixPath(entry.filename)
            if name.is_absolute() or ".." in name.parts or "\\" in entry.filename or not name.is_relative_to(prefix):
                raise ValueError(f"unexpected or unsafe Lean archive member: {entry.filename}")
            if stat.S_ISLNK(entry.external_attr >> 16):
                raise ValueError(f"archive Lean source must be a regular file: {entry.filename}")
            rel = name.relative_to(prefix)
            if len(rel.parts) != 3 or rel.parts[0] != "P196":
                raise ValueError(f"unsupported archived module layout: {entry.filename}")
            match = re.match(r"(K[78]C\d{3})", rel.stem)
            if not match:
                raise ValueError(f"cannot assign a certificate package to {entry.filename}")
            directory = "BatchPrefix4" if match.group(1).startswith("K7") else "BatchPrefix4K8"
            if rel.parts[1] != directory:
                raise ValueError(f"unexpected package directory: {entry.filename}")
            mod = ".".join(rel.with_suffix("").parts)
            if mod in source:
                raise ValueError(f"duplicate module name in archive: {mod}")
            source[mod] = z.read(entry)
            grouped[(rel.parts[1], match.group(1))].append(mod)
    if not source:
        raise ValueError("archive contains no supported Lean source")
    archived = set(source)
    needed = set()
    for data in source.values():
        needed.update(m for m in imports(data.decode("utf-8")) if m.startswith("P196.") and m not in archived)
    direct_dependencies = sorted(needed)
    queue = list(needed)
    dependencies = {}
    while queue:
        mod = queue.pop()
        if mod in dependencies or mod in source:
            continue
        path = ROOT / "lean" / (mod.replace(".", "/") + ".lean")
        if not path.is_file():
            raise ValueError(f"active dependency is missing: {mod}")
        data = path.read_bytes()
        dependencies[mod] = data
        queue.extend(m for m in imports(data.decode("utf-8")) if m.startswith("P196."))
    source.update(dependencies)
    owners = {m: package for package, modules in grouped.items() for m in modules}
    for mod, data in source.items():
        for dep in imports(data.decode("utf-8")):
            if dep.split(".")[0] not in {"P196", "Init", "Std", "Lean", "Lake"}:
                raise ValueError(f"import outside selected project or pinned toolchain: {mod} -> {dep}")
            if dep.startswith("P196.") and dep not in source:
                raise ValueError(f"unresolved project import: {mod} -> {dep}")
            if mod in owners and dep in owners and owners[mod] != owners[dep]:
                raise ValueError(f"cross-package import prevents independent verification: {mod} -> {dep}")
    return source, grouped, dependencies, direct_dependencies, archived


def select_bundle(bundle, packages=None):
    source, grouped, _, _, archived = bundle
    known = {stem for _, stem in grouped}
    chosen = known if packages is None else set(packages)
    if not chosen or chosen - known:
        raise ValueError(f"unknown or empty package selection: {sorted(chosen - known)}")
    selected = {key: modules for key, modules in grouped.items() if key[1] in chosen}
    selected_archived = {m for modules in selected.values() for m in modules}
    needed, queue, direct = set(), list(selected_archived), set()
    while queue:
        module = queue.pop()
        for dep in imports(source[module].decode("utf-8")):
            if not dep.startswith("P196."):
                continue
            if dep in archived:
                if dep not in selected_archived:
                    raise ValueError(f"selected source imports another package: {module} -> {dep}")
            else:
                if module in selected_archived:
                    direct.add(dep)
                if dep not in needed:
                    needed.add(dep); queue.append(dep)
    dependencies = {m: source[m] for m in sorted(needed)}
    return ({m: source[m] for m in selected_archived | needed}, selected, dependencies,
            sorted(direct), selected_archived)


def make_registry(bundle):
    source, grouped, dependencies, direct_dependencies, _ = bundle
    original_registry = json.loads((ROOT / "lean/registry.json").read_text())
    if set(original_registry["allowed_axioms"]) != ALLOWED_AXIOMS:
        raise ValueError("active registry changes the fixed permitted axiom set")
    projects = {"ArchiveDependencies": {
        "id": "archived-math-v7-active-dependencies", "title": "Exact active-source dependency closure of math_v7",
        "scope": "Dependency code only; no new result is claimed by this staging entry.",
        "roots": direct_dependencies, "modules": sorted(dependencies), "endpoints": []}}
    for (directory, stem), modules in sorted(grouped.items()):
        final = f"P196.{directory}.{stem}Final"
        if final not in source:
            raise ValueError(f"certificate package has no Final module: {directory}/{stem}")
        text = strip(source[final].decode("utf-8"))
        namespace = "Agent124.Batch." + stem
        if re.findall(r"^namespace\s+(\S+)", text, re.M) != [namespace]:
            raise ValueError(f"unexpected published endpoint namespace: {final}")
        declarations = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][\w']*)", text, re.M)
        printed = re.findall(r"^#print axioms\s+(\S+)", text, re.M)
        published = [e.removeprefix(namespace + ".") for e in printed]
        if (not declarations or len(set(declarations)) != len(declarations) or not published
                or len(set(published)) != len(published) or set(published) - set(declarations)):
            raise ValueError(f"endpoint is missing, duplicated or outside the selected Final: {final}")
        endpoints = [namespace + "." + e for e in declarations]
        projects["ArchiveMathV7" + stem] = {
            "id": "archive-math-v7-" + stem.lower(), "title": "Archived prefix certificate " + stem,
            "scope": "The prefix exclusions in this archived package only; no decimal Lychrel witness is claimed.",
            "roots": [final], "modules": sorted(modules), "endpoints": endpoints,
            "endpoint_modules": {endpoint: final for endpoint in endpoints},
            "historical_print_axioms": [namespace + "." + e for e in published]}
    registry = {k: original_registry[k] for k in ("schema", "toolchain", "allowed_axioms")}
    registry["projects"] = projects
    return registry


def specification(archive, packages=None, bundle=None, archive_digest=None):
    full = bundle or read_bundle(archive)
    selected = select_bundle(full, packages)
    source, grouped, dependencies, direct, archived = selected
    registry = make_registry(selected)
    inputs = {
        "archive_sha256": archive_digest or sha(archive.read_bytes()),
        "selected_packages": sorted(stem for _, stem in grouped),
        "source_modules_sha256": {m: sha(b) for m, b in sorted(source.items())},
        "registry_sha256": sha(json.dumps(registry, sort_keys=True).encode()),
        "toolchain": (ROOT / "lean/lean-toolchain").read_text().strip(),
        "configuration_sha256": {n: sha((ROOT / "lean" / n).read_bytes()) for n in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
        "verification_tools_sha256": {n: sha((ROOT / "tools" / n).read_bytes())
                                      for n in ("verify.py", "lean_source.py", "registry_fragments.py")},
        "archive_runner_sha256": sha(Path(__file__).read_bytes())}
    manifest = {"schema": 2, **inputs,
        "input_fingerprint": sha(json.dumps(inputs, sort_keys=True).encode()),
        "archive_lean_members": len(archived), "archive_total_lean_members": len(full[4]),
        "archive_packages": len(grouped),
        "archive_final_theorems": sum(len(p["endpoints"]) for p in registry["projects"].values()),
        "active_dependency_modules": len(dependencies),
        "direct_active_dependencies": direct, "active_dependency_sha256": {m: sha(b) for m, b in sorted(dependencies.items())},
        "status": "prepared-only; no compilation or kernel verification claimed"}
    return {"bundle": selected, "registry": registry, "manifest": manifest}


def plan(archive):
    """Compatibility summary using the canonical exact preparation contract."""
    spec = specification(archive)
    manifest = spec["manifest"]
    return {
        "archive": str(archive.relative_to(ROOT)) if archive.is_relative_to(ROOT) else archive.name,
        **{key: manifest[key] for key in (
            "archive_sha256", "archive_lean_members", "archive_packages", "archive_final_theorems",
            "active_dependency_modules", "direct_active_dependencies")},
        "total_source_modules": len(spec["bundle"][0]),
        "source_import_status": "all_project_source_imports_resolve",
        "status": "plan-only; no compilation or kernel verification claimed",
    }


def prepare(archive, work, packages=None, bundle=None):
    if work.exists() and any(work.iterdir()):
        raise ValueError("work directory is not empty; choose a fresh directory or use --resume")
    spec = specification(archive, packages, bundle)
    source = spec["bundle"][0]
    for mod, data in source.items():
        path = work / "lean" / (mod.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    write_json(work / "lean/registry.json", spec["registry"])
    for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(ROOT / "lean" / filename, work / "lean" / filename)
    (work / "tools").mkdir(exist_ok=True)
    for filename in ("verify.py", "lean_source.py", "registry_fragments.py"):
        shutil.copyfile(ROOT / "tools" / filename, work / "tools" / filename)
    configuration = ["lean/registry.json", "lean/lakefile.toml", "lean/lake-manifest.json",
                     "lean/lean-toolchain", "tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"]
    manifest = dict(spec["manifest"])
    manifest["staged_configuration_sha256"] = {name: sha((work / name).read_bytes()) for name in configuration}
    write_json(work / "archive-preparation.json", manifest)
    return manifest


def validate_preparation(archive, work, packages=None, bundle=None):
    manifest = json.loads((work / "archive-preparation.json").read_text())
    if manifest["archive_sha256"] != sha(archive.read_bytes()):
        raise ValueError("archive changed since preparation; use a fresh work directory")
    if "staged_configuration_sha256" not in manifest:
        raise ValueError("preparation lacks configuration fingerprints; prepare a fresh work directory")
    selected = manifest.get("selected_packages") if packages is None else packages
    spec = specification(archive, selected, bundle)
    for key, value in spec["manifest"].items():
        if manifest.get(key) != value:
            raise ValueError(f"active dependency, package or verification inputs changed: {key}")
    expected = spec["manifest"]["source_modules_sha256"]
    actual = {".".join(p.relative_to(work / "lean").with_suffix("").parts)
              for p in (work / "lean/P196").rglob("*.lean")}
    if actual != expected.keys():
        raise ValueError("staged module set changed; use a fresh work directory")
    for mod, digest in expected.items():
        path = work / "lean" / (mod.replace(".", "/") + ".lean")
        if sha(path.read_bytes()) != digest:
            raise ValueError(f"staged source changed: {mod}; use a fresh work directory")
    for name, digest in manifest["staged_configuration_sha256"].items():
        if sha((work / name).read_bytes()) != digest:
            raise ValueError(f"staged registry, configuration or verifier changed: {name}; use a fresh work directory")
    for mod, digest in manifest["active_dependency_sha256"].items():
        path = ROOT / "lean" / (mod.replace(".", "/") + ".lean")
        if sha(path.read_bytes()) != digest:
            raise ValueError(f"active dependency changed: {mod}; use a fresh work directory")
    actual_registry = json.loads((work / "lean/registry.json").read_text())
    if actual_registry != spec["registry"]:
        raise ValueError("staged registry differs from the exact selected package contracts")
    for name, digest in spec["manifest"]["configuration_sha256"].items():
        if sha((work / "lean" / name).read_bytes()) != digest:
            raise ValueError(f"staged configuration differs from current input: {name}")
    for name, digest in spec["manifest"]["verification_tools_sha256"].items():
        if sha((work / "tools" / name).read_bytes()) != digest:
            raise ValueError(f"staged verifier differs from current input: {name}")
    return manifest


def source_audit(archive, report_path, packages=None, bundle=None):
    source, grouped, dependencies, direct, archived = select_bundle(bundle or read_bundle(archive), packages)
    errors, seen, duplicate_groups = [], {}, []
    for index, (module, data) in enumerate(sorted(source.items()), 1):
        digest = sha(data)
        if digest in seen:
            duplicate_groups.append([seen[digest], module])
        else:
            seen[digest] = module
        clean = strip(data.decode("utf-8"))
        for hit in list(banned_matches(clean)) + list(meta_matches(clean)):
            errors.append({"module": module, "line": clean.count("\n", 0, hit.start()) + 1,
                           "forbidden_token": hit.group(0).strip()})
        if index % 5000 == 0:
            print(f"[archive rules] scanned {index}/{len(source)} modules", flush=True)
    roots = [f"P196.{directory}.{stem}Final" for directory, stem in sorted(grouped)]
    missing_roots = [module for module in roots if module not in source]
    report = {
        "schema": 1,
        "mode": "archive-source-rules-only",
        "status": "failed" if errors or duplicate_groups or missing_roots else "passed-static-only",
        "archive": archive.name,
        "archive_sha256": sha(archive.read_bytes()),
        "archive_lean_members": len(archived),
        "archive_packages": len(grouped),
        "active_dependency_modules": len(dependencies),
        "total_source_modules_checked": len(source),
        "direct_active_dependencies": direct,
        "active_dependency_sha256": {m: sha(b) for m, b in sorted(dependencies.items())},
        "root_modules": roots,
        "missing_root_modules": missing_roots,
        "duplicate_content_groups": duplicate_groups,
        "source_violations": errors,
        "p196_import_resolution": "complete; every P196 import resolves inside this source bundle",
        "build": "not-run",
        "kernel_replay": "not-run",
        "endpoint_axiom_audit": "not-run",
        "scope": "Source rules and import availability only. No archived Lean compilation or proof verification is claimed.",
    }
    if report_path:
        write_json(report_path, report)
    print(json.dumps({k: report[k] for k in ("status", "archive_lean_members", "active_dependency_modules",
                                            "total_source_modules_checked", "build", "kernel_replay")}, sort_keys=True))
    return 1 if report["status"] == "failed" else 0


def validate_report(report, spec):
    """Require a complete normal-verifier result for exactly the selected inputs."""
    if not isinstance(report, dict):
        return ["verification report is not an object"]
    errors = []
    manifest = spec["manifest"]
    modules = sorted(spec["bundle"][0])
    projects = spec["registry"]["projects"]
    endpoint_count = sum(len(p["endpoints"]) for p in projects.values())
    expected = {"status": "passed", "mode": "full", "errors": [],
        "source_modules_sha256": manifest["source_modules_sha256"],
        "registry_sha256": manifest["registry_sha256"], "toolchain": manifest["toolchain"],
        "allowed_axioms": sorted(ALLOWED_AXIOMS), "requested_build_modules": modules,
        "requested_audit_projects": sorted(projects), "registered_projects": len(projects),
        "registered_endpoint_entries": endpoint_count,
        "verification_script_sha256": manifest["verification_tools_sha256"]["verify.py"],
        "verification_support_sha256": {name: digest for name, digest in manifest["verification_tools_sha256"].items()
                                        if name != "verify.py"}}
    for key, value in expected.items():
        if report.get(key) != value:
            errors.append("verification report mismatch: " + key)
    version = manifest["toolchain"].split(":")[-1].removeprefix("v")
    if not str(report.get("compiler_version", "")).startswith("Lean (version " + version + ","):
        errors.append("actual compiler version differs from pinned toolchain")
    phases = report.get("phases", {})
    if not isinstance(phases, dict):
        return errors + ["malformed verification phases"]
    for name in ("rules", "build", "kernel_replay", "axioms"):
        phase = phases.get(name, {})
        if not isinstance(phase, dict) or phase.get("status") != "passed" or phase.get("errors", []):
            errors.append("phase did not completely pass: " + name)
    build = phases.get("build", {})
    replay = phases.get("kernel_replay", {})
    axiom = phases.get("axioms", {})
    if not all(isinstance(p, dict) for p in (build, replay, axiom)):
        return errors + ["malformed verification phase details"]
    if type(build.get("returncode")) is not int or build.get("returncode") != 0 or build.get("selected_module_count") != len(modules):
        errors.append("build did not cover every selected module")
    accepted = replay.get("accepted_module_keys", {})
    if (not isinstance(accepted, dict) or set(accepted) != set(modules)
            or any(not isinstance(v, str) or not re.fullmatch(r"[0-9a-f]{64}", v) for v in accepted.values())):
        errors.append("kernel replay lacks exact accepted module coverage")
    counts = [replay.get(k) for k in ("accepted_unchanged_count", "requested_replay_count")]
    if (replay.get("module_count") != len(modules) or replay.get("incomplete_count") != 0
            or any(type(v) is not int or v < 0 for v in counts) or sum(counts) != len(modules)):
        errors.append("kernel replay accounting is incomplete")
    if axiom.get("endpoint_entries_checked") != endpoint_count:
        errors.append("axiom audit endpoint count differs")
    audits = report.get("endpoint_audits", {})
    if not isinstance(audits, dict):
        return errors + ["malformed endpoint audit"]
    audited_projects = {name: project for name, project in projects.items() if project["endpoints"]}
    if set(audits) != set(audited_projects):
        errors.append("axiom audit project set differs")
    for name, project in audited_projects.items():
        audit = audits.get(name, {})
        if not isinstance(audit, dict):
            errors.append("malformed project audit: " + name); continue
        observed = audit.get("observed_axioms", {})
        if not isinstance(observed, dict):
            errors.append("malformed observed axioms: " + name); continue
        if audit.get("requested") != project["endpoints"] or set(observed) != set(project["endpoints"]):
            errors.append("exact endpoint set differs: " + name)
        for endpoint, axioms in observed.items():
            if not isinstance(axioms, list) or any(a not in ALLOWED_AXIOMS for a in axioms):
                errors.append("forbidden or malformed axiom list: " + endpoint)
    return errors


def log_evidence(path):
    """Hash the complete current log and identify the verifier's exact final marker."""
    digest = hashlib.sha256()
    found = False
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.rstrip(b"\r\n") == b"ALL CHECKS PASSED":
                found = True
    return digest.hexdigest(), found


def aggregate(archive, receipt_directory, report_path, bundle=None):
    bundle = bundle or read_bundle(archive)
    archive_digest = sha(archive.read_bytes())
    packages = {stem for _, stem in bundle[1]}
    errors, accepted, covered, fingerprints = [], {}, {}, {}
    verified_endpoint_entries = 0
    for path in sorted(receipt_directory.rglob("receipt.json")):
        try:
            receipt = json.loads(path.read_text())
            selected = receipt.get("selected_packages", [])
            if len(selected) != 1 or selected[0] not in packages:
                raise ValueError("receipt must cover exactly one known package")
            package = selected[0]
            if package in accepted:
                raise ValueError("duplicate package receipt: " + package)
            accepted[package] = False
            spec = specification(archive, [package], bundle, archive_digest)
            if (receipt.get("mode") != "archive-package-verification" or receipt.get("status") != "passed"
                    or type(receipt.get("return_code")) is not int or receipt.get("return_code") != 0
                    or receipt.get("validation_errors") != []):
                raise ValueError("package verifier process failed, is incomplete, or lacks a full result")
            if (receipt.get("archive_sha256") != archive_digest
                    or receipt.get("input_fingerprint") != spec["manifest"]["input_fingerprint"]):
                raise ValueError("package input fingerprint differs")
            log_digest, marker = log_evidence(path.with_name("verification.log"))
            if (receipt.get("verification_log_sha256") != log_digest
                    or receipt.get("completion_marker_found") is not True or not marker):
                raise ValueError("verification log digest or exact completion marker differs")
            data = path.with_name("verification.json").read_bytes()
            if sha(data) != receipt.get("verification_report_sha256"):
                raise ValueError("verification report digest differs")
            failures = validate_report(json.loads(data), spec)
            if failures:
                raise ValueError("; ".join(failures))
            accepted[package] = True
            verified_endpoint_entries += spec["manifest"]["archive_final_theorems"]
            fingerprints[package] = spec["manifest"]["input_fingerprint"]
            covered.update({m: spec["manifest"]["source_modules_sha256"][m] for m in spec["bundle"][4]})
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
            errors.append(str(path.relative_to(receipt_directory)) + ": " + str(error))
    missing = sorted(packages - {p for p, passed in accepted.items() if passed})
    if missing:
        errors.append("missing or unverified packages: " + ", ".join(missing))
    expected = {m: sha(bundle[0][m]) for m in bundle[4]}
    if covered != expected:
        errors.append("verified source union does not equal every Lean member of the ZIP")
    report = {"schema": 2, "mode": "archive-complete-coverage", "status": "failed" if errors else "passed",
        "archive_sha256": archive_digest, "expected_packages": sorted(packages),
        "verified_packages": sorted(p for p, passed in accepted.items() if passed),
        "expected_archive_modules": len(expected), "verified_archive_modules": len(covered),
        "expected_final_theorems": sum(len(p["endpoints"]) for p in make_registry(bundle)["projects"].values()),
        "verified_final_theorems": verified_endpoint_entries,
        "verified_source_modules_sha256": dict(sorted(covered.items())),
        "package_input_fingerprints": fingerprints,
        "active_dependency_sha256": {m: sha(b) for m, b in sorted(bundle[2].items())},
        "errors": errors,
        "scope": "Full build, kernel coverage and all final theorem endpoint audits for all math_v7 packages; old Git-tag sources are outside this scope."}
    write_json(report_path, report)
    print(json.dumps({k: report[k] for k in ("status", "expected_archive_modules", "verified_archive_modules", "errors")}))
    return 1 if errors else 0


def run_verification(archive, bundle, work, manifest, report_path, receipt_path,
                     memory_gib, threads, timeout_seconds=None):
    import resource
    spec = specification(archive, manifest["selected_packages"], bundle)
    receipt = {"schema": 2, "mode": "archive-package-verification", "status": "incomplete",
        "started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "selected_packages": manifest["selected_packages"], "input_fingerprint": manifest["input_fingerprint"],
        "archive_sha256": manifest["archive_sha256"], "return_code": None,
        "verification_report_sha256": None, "verification_log_sha256": None,
        "completion_marker_found": False, "validation_errors": []}
    # A previous successful attempt must never survive a failed new invocation.
    report_path.unlink(missing_ok=True)
    write_json(receipt_path, receipt)
    limit = int(memory_gib * 2**30)
    def set_limit():
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads), KERNEL_REPLAY_JOBS=str(threads))
    start = time.monotonic()
    free_before = shutil.disk_usage(work).free
    log_path = receipt_path.with_name("verification.log")
    with log_path.open("wb") as log:
        proc = subprocess.Popen([sys.executable, str(work / "tools/verify.py"), "--report-json", str(report_path)],
                                cwd=work, env=env, preexec_fn=set_limit, start_new_session=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        def copy_output():
            try:
                for line in proc.stdout:
                    log.write(line)
                    log.flush()
                    sys.stdout.write(line.decode("utf-8", errors="replace"))
                    sys.stdout.flush()
            except (OSError, ValueError) as error:
                receipt["validation_errors"].append("verification log capture failed: " + str(error))
        output_thread = threading.Thread(target=copy_output, daemon=True)
        output_thread.start()
        try:
            return_code = proc.wait(timeout=timeout_seconds)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGTERM)
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            return_code = 124
            receipt["validation_errors"].append("verification wall-time budget exceeded")
        output_thread.join(timeout=10)
        if output_thread.is_alive():
            receipt["validation_errors"].append("verification output did not close after process exit")
        else:
            proc.stdout.close()
    receipt["verification_log_sha256"], receipt["completion_marker_found"] = log_evidence(log_path)
    if not receipt["completion_marker_found"]:
        receipt["validation_errors"].append("exact ALL CHECKS PASSED completion marker is missing")
    receipt["return_code"] = return_code
    receipt["finished_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    stage_bytes = sum((Path(dp) / name).stat().st_size for dp, _, names in os.walk(work) for name in names)
    receipt["resources"] = {
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "maximum_child_rss_kib": int(rss / 1024 if sys.platform == "darwin" else rss),
        "rss_scope": "getrusage maximum child RSS, not an aggregate simultaneous-process peak",
        "stage_bytes": stage_bytes, "free_disk_before_bytes": free_before,
        "free_disk_after_bytes": shutil.disk_usage(work).free,
        "address_space_limit_gib_per_process": memory_gib, "lean_threads": threads,
        "kernel_replay_jobs": threads, "kernel_replay_batch_size": env.get("KERNEL_REPLAY_BATCH_SIZE", "25"),
        "timeout_seconds": timeout_seconds}
    if return_code != 0:
        receipt["validation_errors"].append(f"ordinary verifier returned {return_code}")
    try:
        data = report_path.read_bytes()
        receipt["verification_report_sha256"] = sha(data)
        receipt["validation_errors"].extend(validate_report(json.loads(data), spec))
    except (OSError, ValueError, TypeError, AttributeError) as error:
        receipt["validation_errors"].append("missing or malformed current report: " + str(error))
    receipt["status"] = "failed" if receipt["validation_errors"] else "passed"
    write_json(receipt_path, receipt)
    print(json.dumps({"status": receipt["status"], "resources": receipt["resources"]}))
    return 1 if receipt["validation_errors"] else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "calculation/math_v7.zip")
    parser.add_argument("--package", action="append", help="complete package ID; repeat to select several; default all")
    parser.add_argument("--work-dir", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--audit-only", action="store_true")
    modes.add_argument("--plan-json", type=Path, help="write complete deterministic package/input plan, without building")
    modes.add_argument("--aggregate", type=Path, help="directory with a receipt.json/verification.json pair per package")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--memory-gib", type=float, default=8)
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--timeout-seconds", type=float)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--receipt-json", type=Path)
    args = parser.parse_args()
    if args.memory_gib <= 0 or args.threads < 1 or (args.timeout_seconds is not None and args.timeout_seconds <= 0):
        parser.error("memory, thread and time limits must be positive")
    archive = args.archive.resolve()
    try:
        bundle = read_bundle(archive)
        if args.plan_json:
            if args.package or args.prepare_only or args.resume or args.work_dir:
                parser.error("a complete plan is separate from staging and package selection")
            digest = sha(archive.read_bytes())
            packages = sorted(stem for _, stem in bundle[1])
            inputs = {}
            for package in packages:
                spec = specification(archive, [package], bundle, digest)
                inputs[package] = {k: spec["manifest"][k] for k in
                                  ("input_fingerprint", "archive_lean_members", "archive_final_theorems", "active_dependency_modules")}
            plan = {"schema": 2, "mode": "plan-only", "packages": packages,
                    "archive_sha256": digest, "archive_lean_members": len(bundle[4]),
                    "archive_final_theorems": sum(i["archive_final_theorems"] for i in inputs.values()),
                    "package_inputs": inputs, "proof_verification": "not-run"}
            write_json(args.plan_json.resolve(), plan)
            print(json.dumps({"packages": len(packages), "archive_modules": len(bundle[4])}))
            return 0
        if args.aggregate:
            if args.package or args.prepare_only or args.resume or args.work_dir or not args.report_json:
                parser.error("aggregation requires --report-json and covers every package without staging")
            return aggregate(archive, args.aggregate.resolve(), args.report_json.resolve(), bundle)
        specification(archive, args.package, bundle)
        if args.audit_only:
            if args.prepare_only or args.resume:
                parser.error("--audit-only is separate from preparation and resuming")
            return source_audit(archive, args.report_json.resolve() if args.report_json else None, args.package, bundle)
        if args.work_dir is None:
            parser.error("--work-dir is required for preparation or verification")
        work = args.work_dir.resolve()
        if work == ROOT or work.is_relative_to(ROOT):
            parser.error("work directory must be outside the repository")
        manifest = (validate_preparation(archive, work, args.package, bundle) if args.resume
                    else prepare(archive, work, args.package, bundle))
        print(f"Staged {manifest['archive_lean_members']} archived modules in {manifest['archive_packages']} packages, "
              f"with {manifest['active_dependency_modules']} active dependencies.", flush=True)
        if args.prepare_only:
            print("Preparation only: no compilation, kernel replay or axiom audit claimed.")
            return 0
        return run_verification(archive, bundle, work, manifest,
            (args.report_json or work / "verification.json").resolve(),
            (args.receipt_json or work / "receipt.json").resolve(),
            args.memory_gib, args.threads, args.timeout_seconds)
    except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
        parser.error(str(error))


if __name__ == "__main__":
    sys.exit(main())
