#!/usr/bin/env python3
"""Copy an exact P196 import closure after a canonical verification run.

Example (run from the repository root after the unchanged canonical gate):
  python3 -B research/checkpoints/serotine8-nongrowth-20261224/tools/export_dependency_objects.py \
    --report "$RUNNER_TEMP/serotine8-nongrowth-overflow-verification.json" \
    --output "$RUNNER_TEMP/nongrowth-import-closure"

With no MODULE arguments, roots come from the current publication manifest.
--dry-run prints metadata, including missing files, and never writes anything.
Exit 0 means the inventory passed; exit 1 means incomplete or mismatched evidence.
No compiler, checker, subprocess, network request, or ledger mutation is used.
The copied report is evidence supplied by the caller, not authenticated by this
script. Its provenance must be retained by the hosting workflow/artifact receipt.
"""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile


sys.dont_write_bytecode = True
DEFAULT_MANIFEST = "reports/research/Direct196NongrowthOverflow/publication_manifest.json"
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z0-9_']*)+\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
CACHE_LABEL = "compiled import cache, old proof credit retained; no new replay claim"


def identity(path, replay=None):
    digest, size = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
            size += len(block)
            if replay is not None:
                replay.update(block)
    return {"sha256": digest.hexdigest(), "bytes": size}


def read_json(path):
    raw = path.read_bytes()
    value = json.loads(raw)
    if not isinstance(value, dict):
        raise ValueError(f"Expected a JSON object: {path}")
    return value, {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}


def require_contained(path, directory):
    resolved = path.resolve()
    if not resolved.is_relative_to(directory.resolve()):
        raise ValueError(f"Repository input escapes its directory: {path}")
    return resolved


def collect(args):
    root = args.repo_root.resolve()
    report, report_id = read_json(args.report)
    manifest_path = args.manifest or root / DEFAULT_MANIFEST
    manifest, manifest_id = read_json(manifest_path)
    errors, payload, bindings, visiting, visited = [], {}, {}, set(), set()
    order = []

    def error(message):
        errors.append(message)

    def add(path, destination=None, replay=None):
        destination = destination or path.relative_to(root).as_posix()
        if path.is_relative_to(root / "lean/.lake/build"):
            require_contained(path, root / "lean/.lake/build")
        item = {"path": destination, **identity(path, replay)}
        payload[destination] = (path.resolve(), item)
        return item

    def check_module(module):
        if not isinstance(module, str) or not MODULE.fullmatch(module):
            raise ValueError(f"Invalid P196 module name: {module!r}")
        return module

    rows = manifest.get("modules")
    if not isinstance(rows, list) or not rows:
        raise ValueError("The publication manifest has no module rows")
    pins = {}
    for row in rows:
        module = check_module(row["module"])
        if module in pins:
            raise ValueError(f"Duplicate manifest module: {module}")
        pins[module] = row["source_sha256"]
    if manifest.get("source_count", len(pins)) != len(pins):
        error("Publication manifest source_count differs from its module rows")
    roots = sorted({check_module(m) for m in (args.modules or list(pins))})

    hashes = report.get("source_modules_sha256")
    if not isinstance(hashes, dict):
        raise ValueError("Canonical report lacks source_modules_sha256")
    phases = report.get("phases", {})
    if report.get("status") != "passed" or report.get("errors"):
        error("The supplied canonical report did not pass")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        if phases.get(phase, {}).get("status") != "passed":
            error(f"Canonical phase is not passed: {phase}")
    replay = phases.get("kernel_replay", {})
    accepted = replay.get("accepted_module_keys", {})
    if not isinstance(accepted, dict):
        raise ValueError("Canonical accepted_module_keys must be an object")
    if replay.get("incomplete_count") != 0:
        error("Canonical kernel replay is incomplete or absent")
    if replay.get("module_count") != len(accepted):
        error("Canonical accepted keys do not cover the reported replay scope")

    toolchain_path = root / "lean/lean-toolchain"
    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    if toolchain != "leanprover/lean4:v4.19.0" or report.get("toolchain") != toolchain:
        error("Toolchain differs from the canonical report or pinned Lean 4.19.0")
    add(toolchain_path)
    parser_path = root / "tools/lean_source.py"
    require_contained(parser_path, root / "tools")
    parser_id = identity(parser_path)
    if report.get("verification_support_sha256", {}).get("lean_source.py") != parser_id["sha256"]:
        raise ValueError("Import parser differs from the canonical report")
    verifier_id = identity(root / "tools/verify.py")
    if report.get("verification_script_sha256") != verifier_id["sha256"]:
        error("Canonical verifier source differs from the supplied report")
    spec = importlib.util.spec_from_file_location("p196_export_lean_source", parser_path)
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)

    def visit(module):
        check_module(module)
        if module in visited:
            return
        if module in visiting:
            raise ValueError(f"Import cycle at {module}")
        visiting.add(module)
        stem = module.replace(".", "/")
        source = root / f"lean/{stem}.lean"
        require_contained(source, root / "lean")
        row = {"module": module, "root": module in roots, "files": {}, "errors": []}
        bindings[module] = row

        def problem(message):
            row["errors"].append(message)
            error(f"{module}: {message}")

        if not source.is_file():
            problem("Source file is absent; import traversal cannot continue")
            imported = []
        else:
            raw = source.read_bytes()
            source_id = {"path": f"lean/{stem}.lean", "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
            payload[source_id["path"]] = (source.resolve(), source_id)
            row["files"]["source"] = source_id
            row["source_sha256"] = source_id["sha256"]
            if hashes.get(module) != source_id["sha256"]:
                problem("Source SHA256 differs from, or is absent in, source_modules_sha256")
            if module in pins and pins[module] != source_id["sha256"]:
                problem("Source SHA256 differs from the publication manifest")
            dependency_pin = manifest.get("direct_dependency_source_pin", {}).get(module)
            if dependency_pin is not None and dependency_pin != source_id["sha256"]:
                problem("Source SHA256 differs from the manifest dependency pin")
            imported = sorted(set(parser.imports(raw.decode("utf-8"))))
        row["imports"] = [m for m in imported if m == "P196" or m.startswith("P196.")]
        row["external_imports"] = [m for m in imported if m not in row["imports"]]
        for dependency in row["imports"]:
            visit(dependency)

        base = root / f"lean/.lake/build/lib/lean/{stem}"
        object_path, trace_path = Path(str(base) + ".olean"), Path(str(base) + ".trace")
        key = hashlib.sha256(toolchain.encode())
        if object_path.is_file():
            row["files"]["object"] = add(object_path, replay=key)
            if trace_path.is_file():
                row["files"]["trace"] = add(trace_path, replay=key)
            row["computed_object_trace_key"] = key.hexdigest()
        else:
            problem("Compiled .olean is absent; no object is synthesized")
        row["trace_present"] = trace_path.is_file()
        # Genuine optional Lake companions avoid a future build caused only by
        # missing outputs. No trace/hash/compiler output is manufactured here.
        companions = [(f"lib/lean/{stem}{suffix}", suffix) for suffix in
                      (".ilean", ".olean.hash", ".ilean.hash")]
        companions += [(f"ir/{stem}{suffix}", suffix) for suffix in (".c", ".c.hash")]
        row["missing_optional_companions"] = []
        for relative, label in companions:
            path = root / "lean/.lake/build" / relative
            if path.is_file():
                row["files"][label] = add(path)
            else:
                row["missing_optional_companions"].append(relative)

        official = accepted.get(module)
        if module in pins and official is None:
            problem("Manifest module lacks an official accepted key in the supplied report")
        if official is not None:
            row["reported_accepted_key"] = official
            if not isinstance(official, str) or not SHA256.fullmatch(official):
                problem("Malformed official accepted key")
            elif row.get("computed_object_trace_key") != official:
                problem("Actual object/trace bytes do not match the official accepted key")
        row["status"] = ("incomplete_or_mismatched" if row["errors"] else
                         "official_accepted_object_bound" if official is not None else "compiled_import_cache")
        row["credit"] = ("Incomplete evidence; no compiled-object or replay credit claimed" if row["errors"] else
                         "Existing official accepted key retained; exporter performs no new replay"
                         if official is not None else CACHE_LABEL)
        visiting.remove(module)
        visited.add(module)
        order.append(module)

    for module in roots:
        visit(module)
    # Retain original report/manifest bytes, not a regenerated approximation.
    report_file = add(args.report, "evidence/canonical_verification.json")
    manifest_file = add(manifest_path, "evidence/publication_manifest.json")
    if {k: report_file[k] for k in ("sha256", "bytes")} != report_id:
        error("Canonical report changed while the inventory was collected")
    if {k: manifest_file[k] for k in ("sha256", "bytes")} != manifest_id:
        error("Publication manifest changed while the inventory was collected")
    result = {
        "schema": "p196-import-cache-evidence-v1", "status": "incomplete" if errors else "ready",
        "dry_run": args.dry_run, "report_source_commit": report.get("source_commit"),
        "toolchain": toolchain, "canonical_report": report_file, "publication_manifest": manifest_file,
        "parser_identity": parser_id, "verifier_identity": verifier_id,
        "roots": roots, "module_count": len(order),
        "dependency_count": len(set(order) - set(roots)), "dependency_first_order": order,
        "modules": [bindings[module] for module in order],
        "files": [payload[name][1] for name in sorted(payload)], "errors": errors,
        "scope": CACHE_LABEL,
        "acceptance_policy": "Only reported official keys matching actual bytes are retained. No ledger is generated or changed.",
        "restore_policy": "Validate every file digest and checked-out source pin before restoring cache files. Preserve report provenance; run the unchanged canonical gate for new targets.",
    }
    return result, payload


def write_export(output, result, payload):
    output = output.resolve()
    if output.exists():
        raise ValueError(f"Refusing to overwrite an existing output: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix=output.name + ".partial-", dir=output.parent))
    try:
        for relative, (source, expected) in sorted(payload.items()):
            target = staging / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            if identity(target) != {k: expected[k] for k in ("sha256", "bytes")}:
                raise ValueError(f"Input changed during export: {source}")
        result["status"] = "exported"
        (staging / "import_cache_manifest.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        if output.exists():
            raise ValueError(f"Output appeared during export: {output}")
        os.rename(staging, output)
    finally:
        if staging.exists():
            shutil.rmtree(staging)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("modules", nargs="*", metavar="MODULE", help="P196 roots; default: manifest modules")
    cli.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[4])
    cli.add_argument("--report", type=Path, required=True, help="Original successful canonical report")
    cli.add_argument("--manifest", type=Path, help="Publication manifest; default: current current packet")
    cli.add_argument("--output", type=Path, help="New export directory; never overwrites existing output")
    cli.add_argument("--dry-run", action="store_true", help="Print inventory and errors; write no files")
    args = cli.parse_args()
    if not args.dry_run and args.output is None:
        cli.error("--output is required unless --dry-run is used")
    try:
        result, payload = collect(args)
        if not result["errors"] and not args.dry_run:
            write_export(args.output, result, payload)
        print(json.dumps(result, indent=2, sort_keys=True))
        return int(bool(result["errors"]))
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as exc:
        print(json.dumps({"status": "incomplete", "errors": [str(exc)], "dry_run": args.dry_run}, indent=2))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
