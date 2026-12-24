#!/usr/bin/env python3
"""Restore only the125 pinned original X07 dependency objects/traces.

No Lean, Lake, checker, verifier entry point or solver is launched. Only the
original verifier's replay_key AST is evaluated. Native ledger bytes and all
selected sources stay unchanged; missing/conflicting keys fail closed.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
import urllib.parse
import urllib.request
import zipfile

BINDING = {
    "repository": "taco-jpg/p196-algorithm",
    "plan_path": "calculation/direct196_odd_overflow_5c8c/recovery/earlier_history/X07_reuse_plan.json",
    "plan_sha256": "dcf356cd949628907085119795bf68a69d9f714f405dd7b441a6003913ac6623",
    "plan_bytes": 297626,
    "modules": 125, "files": 375, "already_present_sources": 101, "missing_source_pins": 24,
    "toolchain": "leanprover/lean4:v4.19.0",
    "protected": {
        "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
        "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
        "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
        "lean/lakefile.toml": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
        "lean/lake-manifest.json": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331",
    },
}
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
LEDGER = "lean/.lake/kernel-replay-ok.json"
OBJECT_ROOT = "lean/.lake/build/lib/lean"
BLOCK = 1 << 20

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def strict_json(raw):
    def unique(items):
        result = {}
        for key, value in items:
            need(key not in result, "duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=unique)

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def safe_path(root, relative, *, regular=False):
    name = PurePosixPath(relative)
    need(relative == name.as_posix() and not name.is_absolute()
         and ".." not in name.parts and "\\" not in relative and "\0" not in relative,
         "unsafe relative path: " + relative)
    current = root
    for part in name.parts:
        current = current / part
        need(not current.is_symlink(), "symlink component: " + str(current))
    need(current.resolve().is_relative_to(root), "path escapes root: " + relative)
    if regular:
        need(current.is_file(), "missing regular input: " + relative)
    return current

def digest_file(path, expected_bytes=None):
    need(path.is_file() and not path.is_symlink(), "missing regular file: " + str(path))
    digest, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            count += len(block)
            if expected_bytes is not None:
                need(count <= expected_bytes, "oversized file: " + str(path))
            digest.update(block)
    if expected_bytes is not None:
        need(count == expected_bytes, "file size: " + str(path))
    return {"sha256": digest.hexdigest(), "bytes": count}

def pinned_read(path, wanted, size=None, limit=16 << 20):
    need(path.stat().st_size <= limit, "oversized metadata: " + str(path))
    info = digest_file(path, size)
    need(info["sha256"] == wanted, "pinned input digest: " + str(path))
    raw = path.read_bytes()
    need(sha(raw) == wanted and len(raw) == info["bytes"], "input changed while read")
    return raw

def official_key_function(root, verifier_raw):
    """Reuse only the unchanged official replay_key AST, never module startup."""
    parsed = ast.parse(verifier_raw.decode("utf-8"), filename="tools/verify.py")
    matches = [node for node in parsed.body
               if isinstance(node, ast.FunctionDef) and node.name == "replay_key"]
    need(len(matches) == 1, "unique original replay_key")
    function = matches[0]
    need([arg.arg for arg in function.args.args] == ["m"]
         and not function.decorator_list, "original replay_key signature")
    isolated = ast.Module(body=[function], type_ignores=[])
    scope = {"hashlib": hashlib, "os": os, "LEAN": str(root / "lean"),
             "TOOLCHAIN": BINDING["toolchain"]}
    exec(compile(isolated, "pinned-original-replay-key-only", "exec"), scope)
    return scope["replay_key"], sha(ast.get_source_segment(
        verifier_raw.decode("utf-8"), function).encode())

def validate_plan(plan):
    need(plan["schema"] == "p196.exact_accepted_dependency_reuse_plan.v1", "plan schema")
    need(plan["module_count"] == len(plan["modules"]) == BINDING["modules"],
         "module count")
    need(len(plan["files"]) == BINDING["files"] == 3 * BINDING["modules"],
         "three-file closure")
    need(plan["source_files_already_identical"] == BINDING["already_present_sources"]
         and plan["missing_active_source_count"] == BINDING["missing_source_pins"]
         and len(plan["missing_active_source_pins"]) == BINDING["missing_source_pins"]
         and plan["source_conflicts"] == [], "original source inventory")
    need(set(plan["archives"]) == {"base"}
         and plan["archive_file_counts"] == {"base": BINDING["files"]},
         "single original archive")
    archive = plan["archives"]["base"]
    need(isinstance(archive["bytes"], int) and 0 < archive["bytes"] <= 64 << 20
         and HEX64.fullmatch(archive["sha256"])
         and HEX40.fullmatch(archive["git_blob_sha"]), "archive pins")
    files = {}
    for entry in plan["files"]:
        path = entry["path"]
        need(path not in files and entry["archive"] == "base"
             and entry["member"] == path, "duplicate or remapped archive file")
        need(isinstance(entry["bytes"], int) and 0 <= entry["bytes"] <= 64 << 20
             and HEX64.fullmatch(entry["sha256"]), "file descriptor")
        files[path] = entry
    modules, row_files = {}, {}
    for row in plan["modules"]:
        module = row["module"]
        need(MODULE.fullmatch(module) and module not in modules, "module identity")
        modules[module] = row
        stem = "lean/" + module.replace(".", "/")
        wanted = {stem + suffix for suffix in (".lean", ".olean", ".trace")}
        need(len(row["files"]) == 3 and {x["path"] for x in row["files"]} == wanted,
             "module source/object/trace paths: " + module)
        for entry in row["files"]:
            path = entry["path"]
            need(path not in row_files and path in files, "module file inventory")
            need(all(entry[field] == files[path][field] for field in ("sha256", "bytes")),
                 "module/archive descriptor disagreement")
            row_files[path] = entry
        need(row["source_sha256"] == files[stem + ".lean"]["sha256"]
             and row["olean_sha256"] == files[stem + ".olean"]["sha256"],
             "row source/object binding")
    need(set(row_files) == set(files), "complete selected file inventory")
    keys = plan["original_native_keys"]
    need(set(keys) == set(modules), "original125 key scope")
    for module, row in modules.items():
        key = keys[module]
        need(HEX64.fullmatch(key) and row["computed_kernel_key"] == key,
             "original computed key disagreement")
        if row["selected_by_report"]:
            need(row["reported_kernel_key"] == key and row["source_matches_report"],
                 "selected original report disagreement")
    missing = plan["missing_active_source_pins"]
    need(len({x["module"] for x in missing}) == len(missing), "duplicate missing-source pin")
    for item in missing:
        need(item["module"] in modules and HEX40.fullmatch(item["git_blob"]),
             "missing-source identity")
        file = files["lean/" + item["module"].replace(".", "/") + ".lean"]
        need(all(item[field] == file[field] for field in ("path", "bytes", "sha256")),
             "missing-source hash binding")
    # Inspect only the fixed saved closure, without source search or proof work.
    seen = set()
    def visit(module):
        if module in seen:
            return
        need(module in modules, "missing saved import: " + module)
        seen.add(module)
        for dependency in modules[module]["imports"]:
            if dependency.startswith("P196."):
                visit(dependency)
    visit(plan["root"])
    need(seen == set(modules), "saved root closure differs")
    return modules, files

def check_inputs(root, plan, files, ledger_sha256):
    need(HEX64.fullmatch(ledger_sha256), "an exact current original ledger SHA is required")
    snapshots = {}
    for relative, wanted in BINDING["protected"].items():
        path = safe_path(root, relative, regular=True)
        info = digest_file(path)
        need(info["sha256"] == wanted, "protected input: " + relative)
        snapshots[relative] = info
    need(not (root / "lean/lakefile.lean").exists(), "alternate Lake configuration")
    toolchain = safe_path(root, "lean/lean-toolchain", regular=True).read_text().strip()
    need(toolchain == BINDING["toolchain"], "toolchain identity")
    plan_path = safe_path(root, BINDING["plan_path"], regular=True)
    snapshots[BINDING["plan_path"]] = digest_file(plan_path, BINDING["plan_bytes"])
    need(snapshots[BINDING["plan_path"]]["sha256"] == BINDING["plan_sha256"], "plan changed")
    ledger_path = safe_path(root, LEDGER, regular=True)
    ledger_raw = pinned_read(ledger_path, ledger_sha256)
    ledger = strict_json(ledger_raw)
    need(isinstance(ledger, dict), "current original ledger shape")
    snapshots[LEDGER] = {"sha256": ledger_sha256, "bytes": len(ledger_raw)}
    for module, wanted in plan["original_native_keys"].items():
        need(ledger.get(module) == wanted, "missing/conflicting original ledger key: " + module)
    for relative, entry in files.items():
        if relative.endswith(".lean"):
            info = digest_file(safe_path(root, relative, regular=True), entry["bytes"])
            need(info["sha256"] == entry["sha256"], "current selected source: " + relative)
            snapshots[relative] = info
    return ledger, snapshots

def unchanged_inputs(root, snapshots):
    observed = {}
    for relative, expected in snapshots.items():
        actual = digest_file(safe_path(root, relative, regular=True), expected["bytes"])
        need(actual == expected, "input changed during restoration: " + relative)
        observed[relative] = actual
    need(not (root / "lean/lakefile.lean").exists(), "alternate Lake configuration appeared")
    return observed

def check_archive(archive, descriptor):
    need(archive.is_file() and not archive.is_symlink(), "missing regular original archive")
    count, digest = 0, hashlib.sha256()
    git_digest = hashlib.sha1(("blob " + str(descriptor["bytes"]) + "\0").encode())
    with archive.open("rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            count += len(block)
            need(count <= descriptor["bytes"], "oversized original archive")
            digest.update(block)
            git_digest.update(block)
    need(count == descriptor["bytes"] and digest.hexdigest() == descriptor["sha256"],
         "original archive size/digest")
    need(git_digest.hexdigest() == descriptor["git_blob_sha"], "original Git blob identity")
    return {"bytes": count, "sha256": digest.hexdigest(), "git_blob_sha": git_digest.hexdigest()}

def validate_zip_names(archive):
    names = archive.namelist()
    need(len(names) == len(set(names)), "duplicate ZIP member")
    for name in names:
        path = PurePosixPath(name)
        info = archive.getinfo(name)
        need(not path.is_absolute() and ".." not in path.parts
             and "\\" not in name and "\0" not in name
             and not stat.S_ISLNK(info.external_attr >> 16)
             and not (info.flag_bits & 1), "unsafe ZIP member: " + name)

def copy_member(archive, entry, output=None):
    try:
        info = archive.getinfo(entry["member"])
    except KeyError as error:
        raise ValueError("missing required archive member: " + entry["member"]) from error
    need(not info.is_dir() and info.file_size == entry["bytes"], "member size/type")
    digest, count = hashlib.sha256(), 0
    with archive.open(info) as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            count += len(block)
            need(count <= entry["bytes"], "member expanded beyond bound")
            digest.update(block)
            if output is not None:
                output.write(block)
    need(count == entry["bytes"] and digest.hexdigest() == entry["sha256"],
         "member bytes/digest: " + entry["member"])

def destination_name(relative):
    need(relative.startswith("lean/P196/") and relative.endswith((".olean", ".trace")),
         "non-object restore destination")
    return OBJECT_ROOT + "/" + relative.removeprefix("lean/")

def stage_archive(archive_path, descriptor, files, stage):
    first = check_archive(archive_path, descriptor)
    with zipfile.ZipFile(archive_path) as archive:
        validate_zip_names(archive)
        for relative, entry in sorted(files.items()):
            if relative.endswith(".lean"):
                copy_member(archive, entry)
            else:
                path = safe_path(stage, destination_name(relative))
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as output:
                    copy_member(archive, entry, output)
    need(check_archive(archive_path, descriptor) == first, "archive changed during staging")
    return first

def inspect_destinations(root, files):
    result = {}
    for relative, entry in sorted(files.items()):
        if relative.endswith(".lean"):
            continue
        name = destination_name(relative)
        path = safe_path(root, name)
        if path.exists():
            actual = digest_file(path, entry["bytes"])
            need(actual["sha256"] == entry["sha256"], "conflicting existing object/trace: " + name)
            result[name] = "already_identical"
        else:
            result[name] = "missing"
    return result

def install_original(stage, root, relative, entry):
    name = destination_name(relative)
    source = safe_path(stage, name, regular=True)
    target = safe_path(root, name)
    expected = {"sha256": entry["sha256"], "bytes": entry["bytes"]}
    need(digest_file(source, entry["bytes"]) == expected, "staged bytes changed")
    if target.exists():
        need(digest_file(target, entry["bytes"]) == expected, "destination conflict")
        return "already_identical"
    target.parent.mkdir(parents=True, exist_ok=True)
    safe_path(root, name)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(prefix=".x07-original-", dir=target.parent,
                                         delete=False) as output:
            temporary = Path(output.name)
            with source.open("rb") as stream:
                for block in iter(lambda: stream.read(BLOCK), b""):
                    output.write(block)
            output.flush()
            os.fsync(output.fileno())
        need(digest_file(temporary, entry["bytes"]) == expected, "temporary copy differs")
        safe_path(root, name)
        try:
            # Atomic non-overwriting publication. An unrelated racing object is
            # never replaced, even if it appeared after the conflict preflight.
            os.link(temporary, target)
            result = "restored_original"
        except FileExistsError:
            need(digest_file(target, entry["bytes"]) == expected, "racing destination conflict")
            result = "already_identical"
        need(digest_file(target, entry["bytes"]) == expected, "installed bytes differ")
        return result
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        need(urllib.parse.urlsplit(newurl).scheme == "https", "non-TLS redirect")
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None and urllib.parse.urlsplit(request.full_url).netloc != urllib.parse.urlsplit(newurl).netloc:
            result.remove_header("Authorization")
        return result

def download_original(plan, cache):
    """One bounded GET of the exact Git blob; ordinary TLS verification stays on."""
    descriptor = plan["archives"]["base"]
    cache.mkdir(parents=True, exist_ok=True)
    need(not cache.is_symlink(), "symlink download cache")
    target = cache / (descriptor["git_blob_sha"] + ".zip")
    if target.exists():
        check_archive(target, descriptor)
        return target
    url = "https://api.github.com/repos/" + BINDING["repository"] + "/git/blobs/" + descriptor["git_blob_sha"]
    headers = {"Accept": "application/vnd.github.raw+json",
               "Accept-Encoding": "identity", "X-GitHub-Api-Version": "2022-11-28"}
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    request = urllib.request.Request(url, headers=headers)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(prefix=".original-blob-", dir=cache,
                                         delete=False) as output:
            temporary = Path(output.name)
            with urllib.request.build_opener(SafeRedirect()).open(request, timeout=120) as response:
                length = response.headers.get("Content-Length")
                if length is not None:
                    need(int(length) == descriptor["bytes"], "raw Git blob Content-Length")
                count = 0
                while True:
                    block = response.read(min(BLOCK, descriptor["bytes"] + 1 - count))
                    if not block:
                        break
                    count += len(block)
                    need(count <= descriptor["bytes"], "download byte bound exceeded")
                    output.write(block)
                need(count == descriptor["bytes"], "incomplete original Git blob")
        check_archive(temporary, descriptor)
        try:
            os.link(temporary, target)
        except FileExistsError:
            check_archive(target, descriptor)
        return target
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)

def load_plan(root):
    path = safe_path(root, BINDING["plan_path"], regular=True)
    raw = pinned_read(path, BINDING["plan_sha256"], BINDING["plan_bytes"])
    plan = strict_json(raw)
    modules, files = validate_plan(plan)
    return plan, modules, files

def restore(root, archive_path, current_ledger_sha256, *, report=None, staging_parent=None):
    root = root.resolve()
    need(root.is_dir(), "repository root")
    if report is None:
        report = {}
    report.update(
        status="RUNNING", plan_sha256=BINDING["plan_sha256"],
        compiler_or_checker_started=False, native_ledger_entries_created_or_modified=False,
        selected_sources_created_or_modified=False, new_proof_acceptance_claimed=False,
        ref_or_git_mutation=False, restored_destinations=[], unchanged_destinations=[])
    plan, modules, files = load_plan(root)
    ledger, snapshots = check_inputs(root, plan, files, current_ledger_sha256)
    report.update(
        original_acceptance_bindings_from_pinned_plan=plan["original_acceptance"],
        original_archive=plan["archives"]["base"],
        current_original_ledger_sha256=current_ledger_sha256,
        input_snapshot_before=snapshots,
        historical_selected_by_report=sum(bool(row["selected_by_report"]) for row in modules.values()),
        historical_unselected_in_report=sum(not row["selected_by_report"] for row in modules.values()))
    verifier = pinned_read(safe_path(root, "tools/verify.py", regular=True),
                           BINDING["protected"]["tools/verify.py"])
    with tempfile.TemporaryDirectory(prefix="x07-original125-", dir=staging_parent) as temporary:
        stage = Path(temporary).resolve()
        report["archive_observed"] = stage_archive(
            archive_path, plan["archives"]["base"], files, stage)
        key_of, key_source = official_key_function(stage, verifier)
        key_checks = []
        for module in sorted(modules):
            actual = key_of(module)
            wanted = plan["original_native_keys"][module]
            need(actual == wanted == ledger.get(module),
                 "staged bytes/original/current native key mismatch: " + module)
            key_checks.append({"module": module, "original_key": wanted,
                               "staged_native_key": actual, "current_ledger_key": ledger[module]})
        report["original_replay_key_function_sha256"] = key_source
        report["key_checks"] = key_checks
        report["destination_preflight"] = inspect_destinations(root, files)
        unchanged_inputs(root, snapshots)
        # All250 payloads and every destination conflict are checked before the
        # first write. A later interruption may leave only exact original bytes.
        for relative, entry in sorted(files.items()):
            if relative.endswith(".lean"):
                continue
            disposition = install_original(stage, root, relative, entry)
            key = "restored_destinations" if disposition == "restored_original" else "unchanged_destinations"
            report[key].append(destination_name(relative))
        final_keys, same_function = official_key_function(root, verifier)
        need(same_function == key_source, "original replay_key extraction changed")
        for row in key_checks:
            row["installed_native_key"] = final_keys(row["module"])
            need(row["installed_native_key"] == row["original_key"],
                 "installed original native key mismatch: " + row["module"])
        for relative, entry in files.items():
            if relative.endswith(".lean"):
                continue
            actual = digest_file(safe_path(root, destination_name(relative), regular=True), entry["bytes"])
            need(actual["sha256"] == entry["sha256"], "installed file hash mismatch")
        report["input_snapshot_after"] = unchanged_inputs(root, snapshots)
    report.update(
        status="EXACT_ORIGINAL_DEPENDENCIES_RESTORED",
        dependency_modules=len(modules), checked_archive_files=len(files),
        selected_sources_checked=len(modules), object_trace_destinations=2 * len(modules),
        restored_count=len(report["restored_destinations"]),
        already_identical_count=len(report["unchanged_destinations"]),
        inputs_unchanged=True, current_original_ledger_unchanged=True,
        note="Original key reuse only. No ledger import or inferred acceptance; "
             "all sources, toolchain, protected inputs and current ledger are unchanged.")
    return report

def publish_receipt(path, report):
    need(path.suffix == ".json" and not path.exists() and not path.is_symlink(),
         "receipt requires a new .json path")
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = encoded(report)
    with path.open("xb") as stream:
        stream.write(raw)
    return sha(raw)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    archive = parser.add_mutually_exclusive_group(required=True)
    archive.add_argument("--archive", type=Path)
    archive.add_argument("--download-cache", type=Path)
    parser.add_argument("--current-ledger-sha256", required=True,
                        help="Exact original current ledger SHA from its existing accepted provenance")
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--staging-parent", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    receipt = args.receipt.absolute()
    need(not receipt.resolve().is_relative_to(root / "lean")
         and not receipt.resolve().is_relative_to(root / "tools")
         and receipt.resolve() != (root / BINDING["plan_path"]).resolve()
         and not receipt.exists() and not receipt.is_symlink(),
         "receipt may not replace any input or previous result")
    result, code = {"status": "FAILED_BEFORE_RESTORE", "new_proof_acceptance_claimed": False}, 1
    try:
        plan, _, _ = load_plan(root)
        if args.archive is not None:
            source_archive = args.archive.absolute()
        else:
            cache = args.download_cache.absolute()
            need(not cache.resolve().is_relative_to(root / "lean")
                 and not cache.resolve().is_relative_to(root / "tools"),
                 "download cache may not enter source/build/protected trees")
            source_archive = download_original(plan, cache)
        restore(root, source_archive, args.current_ledger_sha256,
                report=result, staging_parent=args.staging_parent)
        code = 0
    except Exception as error:
        result["status"] = "FAILED"
        result["error_type"] = type(error).__name__
        result["error"] = str(error)
        try:
            result["current_original_ledger_unchanged"] = (
                digest_file(safe_path(root, LEDGER, regular=True))["sha256"]
                == args.current_ledger_sha256)
        except Exception:
            result["current_original_ledger_unchanged"] = False
    digest = publish_receipt(receipt, result)
    print(json.dumps({"status": result["status"], "receipt": str(receipt),
                      "receipt_sha256": digest, "restored_count": result.get("restored_count"),
                      "already_identical_count": result.get("already_identical_count"),
                      "error": result.get("error")}, sort_keys=True))
    return code

if __name__ == "__main__":
    sys.exit(main())
