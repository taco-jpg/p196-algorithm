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
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import zipfile

from lean_source import banned_matches, imports, meta_matches, strip

ROOT = Path(__file__).resolve().parent.parent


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
            if name.is_absolute() or ".." in name.parts or not name.is_relative_to(prefix):
                raise ValueError(f"unexpected or unsafe Lean archive member: {entry.filename}")
            rel = name.relative_to(prefix)
            if len(rel.parts) != 3 or rel.parts[0] != "P196":
                raise ValueError(f"unsupported archived module layout: {entry.filename}")
            match = re.match(r"(K[78]C\d{3})", rel.stem)
            if not match:
                raise ValueError(f"cannot assign a certificate package to {entry.filename}")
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
    return source, grouped, dependencies, direct_dependencies, archived


def prepare(archive, work):
    if work.exists() and any(work.iterdir()):
        raise ValueError("work directory is not empty; choose a fresh directory or use --resume")
    source, grouped, dependencies, direct_dependencies, archived = read_bundle(archive)
    for mod, data in source.items():
        path = work / "lean" / (mod.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    original_registry = json.loads((ROOT / "lean/registry.json").read_text())
    projects = {
        "ArchiveDependencies": {
            "id": "archived-math-v7-active-dependencies",
            "title": "Exact active-source dependency closure of math_v7",
            "scope": "Dependency code only; no new result is claimed by this staging entry.",
            "roots": direct_dependencies,
            "modules": sorted(dependencies),
            "endpoints": [],
        }
    }
    for (directory, stem), modules in sorted(grouped.items()):
        final = f"P196.{directory}.{stem}Final"
        if final not in source:
            raise ValueError(f"certificate package has no Final module: {directory}/{stem}")
        text = source[final].decode("utf-8")
        namespace = re.search(r"^namespace\s+(\S+)", text, re.M)
        endpoints = re.findall(r"^#print axioms\s+(\S+)", text, re.M)
        if namespace is None or not endpoints:
            raise ValueError(f"cannot recover the archive's published endpoint audits: {final}")
        projects["ArchiveMathV7" + stem] = {
            "id": "archive-math-v7-" + stem.lower(),
            "title": "Archived prefix certificate " + stem,
            "scope": "The prefix exclusions in this archived package only; no decimal Lychrel witness is claimed.",
            "roots": [final],
            "modules": sorted(modules),
            "endpoints": [namespace.group(1) + "." + e for e in endpoints],
        }
    registry = {k: original_registry[k] for k in ("schema", "toolchain", "allowed_axioms")}
    registry["projects"] = projects
    write_json(work / "lean/registry.json", registry)
    for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(ROOT / "lean" / filename, work / "lean" / filename)
    (work / "tools").mkdir(exist_ok=True)
    for filename in ("verify.py", "lean_source.py"):
        shutil.copyfile(ROOT / "tools" / filename, work / "tools" / filename)
    configuration = ["lean/registry.json", "lean/lakefile.toml", "lean/lake-manifest.json",
                     "lean/lean-toolchain", "tools/verify.py", "tools/lean_source.py"]
    manifest = {
        "schema": 1,
        "archive": str(archive.relative_to(ROOT)) if archive.is_relative_to(ROOT) else archive.name,
        "archive_sha256": sha(archive.read_bytes()),
        "archive_lean_members": len(archived),
        "archive_packages": len(grouped),
        "active_dependency_modules": len(dependencies),
        "direct_active_dependencies": direct_dependencies,
        "toolchain": (work / "lean/lean-toolchain").read_text().strip(),
        "source_modules_sha256": {m: sha(b) for m, b in sorted(source.items())},
        "active_dependency_sha256": {m: sha(b) for m, b in sorted(dependencies.items())},
        "staged_configuration_sha256": {name: sha((work / name).read_bytes()) for name in configuration},
        "status": "prepared-only; no compilation or kernel verification claimed",
    }
    write_json(work / "archive-preparation.json", manifest)
    return manifest


def validate_preparation(archive, work):
    manifest = json.loads((work / "archive-preparation.json").read_text())
    if manifest["archive_sha256"] != sha(archive.read_bytes()):
        raise ValueError("archive changed since preparation; use a fresh work directory")
    if "staged_configuration_sha256" not in manifest:
        raise ValueError("preparation lacks configuration fingerprints; prepare a fresh work directory")
    expected = manifest["source_modules_sha256"]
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
    return manifest


def source_audit(archive, report_path):
    source, grouped, dependencies, direct, archived = read_bundle(archive)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "calculation/math_v7.zip")
    parser.add_argument("--work-dir", type=Path, help="isolated directory outside this checkout")
    parser.add_argument("--audit-only", action="store_true", help="check all source in memory; no extraction, build, or proof claim")
    parser.add_argument("--prepare-only", action="store_true", help="inventory and stage all source; do not claim a build")
    parser.add_argument("--resume", action="store_true", help="reuse an unchanged prepared tree and its build/replay cache")
    parser.add_argument("--memory-gib", type=float, default=8, help="address-space limit inherited by each process (default 8)")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--report-json", type=Path, help="defaults to WORK_DIR/verification.json")
    args = parser.parse_args()
    archive = args.archive.resolve()
    if args.audit_only:
        if args.prepare_only or args.resume:
            parser.error("--audit-only is separate from preparation and resuming a build")
        return source_audit(archive, args.report_json.resolve() if args.report_json else None)
    if args.work_dir is None:
        parser.error("--work-dir is required unless --audit-only is used")
    work = args.work_dir.resolve()
    if work == ROOT or work.is_relative_to(ROOT):
        parser.error("work directory must be outside the repository; archived source must not be added to active lean/P196")
    if args.memory_gib <= 0 or args.threads < 1:
        parser.error("memory and thread limits must be positive")
    try:
        if args.resume:
            manifest = validate_preparation(archive, work)
        else:
            manifest = prepare(archive, work)
    except (OSError, ValueError, KeyError, zipfile.BadZipFile) as error:
        parser.error(str(error))
    print(f"Staged {manifest['archive_lean_members']} archived Lean modules in {manifest['archive_packages']} packages, "
          f"with {manifest['active_dependency_modules']} exact active dependencies.", flush=True)
    if args.prepare_only:
        print("Preparation only: no compilation, kernel replay, or axiom audit has been claimed.")
        return 0
    try:
        import resource
    except ImportError:
        parser.error("this resource-limited runner requires a POSIX platform")
    limit = int(args.memory_gib * 2**30)
    def set_limit():
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads), KERNEL_REPLAY_JOBS=str(args.threads))
    report = (args.report_json or work / "verification.json").resolve()
    result = subprocess.run([sys.executable, str(work / "tools/verify.py"), "--report-json", str(report)],
                            cwd=work, env=env, preexec_fn=set_limit)
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())
