#!/usr/bin/env python3
"""Inspect exact accepted-object bytes in fixed artifacts; never invoke Lean."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

CHUNK = 1024 * 1024
MAX_ENTRY = 256 * 1024 * 1024
MAX_ARTIFACT_EXPANDED = 2 * 1024 * 1024 * 1024
MAX_DEPTH = 3
EXPECTED_MANIFEST = "ecb1858ecb558b66cbd3220f3754167cc1600747ab64c39c6c2f35bef6eb6d77"
EXPECTED_INPUTS = "d4566c2df40f62f645d8a9c7d89712454a3d056eab09dbbbab7c3f42dc686628"
EXPECTED_IDS = {17772155743, 17772542440, 17771400942, 17768702442, 17779893923}

def file_hash(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def atomic_json(path, value):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)

def safe_package_path(package, relative):
    p = (package / relative).resolve()
    if package not in p.parents:
        raise ValueError("Source path escapes the package")
    return p

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl).hostname != "api.github.com":
            new.remove_header("Authorization")
        return new

def download_artifact(repo, artifact, destination, token):
    destination = Path(destination)
    if destination.exists():
        if destination.stat().st_size != artifact["size_in_bytes"]:
            raise ValueError("Existing artifact size differs")
        if file_hash(destination) != artifact["sha256"]:
            raise ValueError("Existing artifact digest differs")
        return "REUSED_EXACT_ZIP"
    url = "https://api.github.com/repos/{}/actions/artifacts/{}/zip".format(
        repo, int(artifact["id"]))
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + token,
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-exact-object-inventory",
    })
    tmp = destination.with_suffix(".download")
    h = hashlib.sha256()
    size = 0
    try:
        opener = urllib.request.build_opener(SafeRedirect())
        with opener.open(request, timeout=120) as response, tmp.open("wb") as out:
            for block in iter(lambda: response.read(CHUNK), b""):
                size += len(block)
                if size > artifact["size_in_bytes"]:
                    raise ValueError("Downloaded artifact exceeds pinned size")
                h.update(block)
                out.write(block)
        if size != artifact["size_in_bytes"] or h.hexdigest() != artifact["sha256"]:
            raise ValueError("Downloaded artifact differs from exact size/digest")
        os.replace(tmp, destination)
        return "DOWNLOADED_EXACT_ZIP"
    finally:
        if tmp.exists():
            tmp.unlink()

def verify_sources(package, manifest):
    if manifest["source_count"] != 222 or len(manifest["modules"]) != 222:
        raise ValueError("Expected the exact222 source set")
    modules = {}
    for row in manifest["modules"]:
        name = row["module"]
        if name in modules:
            raise ValueError("Duplicate module")
        source = safe_package_path(package, row["source_path"])
        if file_hash(source) != row["source_sha256"]:
            raise ValueError("Source bytes differ: " + name)
        text = source.read_text(encoding="utf-8")
        imports = []
        for line in re.findall(r"^import[ \t]+([^\r\n]*)", text, re.MULTILINE):
            imports.extend(re.findall(r"[A-Za-z_][A-Za-z_0-9.']*", line))
        if sorted(imports) != sorted(row["imports"]):
            raise ValueError("Imports differ: " + name)
        if not re.fullmatch(r"[0-9a-f]{64}", row["object_sha256"]):
            raise ValueError("Invalid original object digest")
        modules[name] = row
    emitted = set()
    for row in manifest["modules"]:
        for dep in row["imports"]:
            if dep.startswith("P196.") and dep not in emitted:
                raise ValueError("Missing dependency or non-topological order")
        emitted.add(row["module"])
    return modules

class Inventory:
    def __init__(self, modules, output):
        self.modules = modules
        self.output = output
        self.objects = output / "objects"
        self.staging = output / "staging"
        self.objects.mkdir(parents=True, exist_ok=True)
        self.staging.mkdir(parents=True, exist_ok=True)
        self.object_index = {}
        self.source_index = {}
        for name, row in modules.items():
            self.object_index.setdefault(row["object_sha256"], []).append(name)
            self.source_index.setdefault(row["source_sha256"], []).append(name)
        self.found = {}
        self.source_hits = {}
        self.unmatched_objects = []
        self.unsupported_containers = []

    def scan_zip(self, path, artifact_id, budget, chain=(), depth=0):
        if depth > MAX_DEPTH:
            raise ValueError("Nested archive depth exceeds the inventory limit")
        with zipfile.ZipFile(path) as archive:
            for info in archive.infolist():
                if info.is_dir():
                    continue
                member = "!/".join(chain + (info.filename,))
                lower = info.filename.lower()
                nested = lower.endswith(".zip")
                unsupported = lower.endswith((".tar", ".gz", ".tgz", ".xz", ".bz2",
                                               ".tbz", ".tbz2", ".txz", ".zst",
                                               ".zstd", ".7z", ".rar", ".lz4",
                                               ".lzma", ".cab"))
                if unsupported:
                    self.unsupported_containers.append({
                        "artifact_id": artifact_id, "member": member})
                    continue
                is_object = lower.endswith(".olean")
                is_source = lower.endswith(".lean")
                if not (nested or is_object or is_source):
                    continue
                if info.flag_bits & 1:
                    raise ValueError("Encrypted source/object archive entry")
                if info.file_size > MAX_ENTRY:
                    raise ValueError("Source/object archive entry exceeds the limit")
                tmp = None
                sink = None
                if nested or is_object:
                    fd, name = tempfile.mkstemp(prefix="entry_", dir=self.staging)
                    tmp = Path(name)
                    sink = os.fdopen(fd, "wb")
                h = hashlib.sha256()
                size = 0
                try:
                    with archive.open(info) as stream:
                        for block in iter(lambda: stream.read(CHUNK), b""):
                            size += len(block)
                            budget[0] += len(block)
                            if size > MAX_ENTRY or budget[0] > MAX_ARTIFACT_EXPANDED:
                                raise ValueError("Expanded archive data exceeds the limit")
                            h.update(block)
                            if sink is not None:
                                sink.write(block)
                    if sink is not None:
                        sink.close()
                        sink = None
                    if size != info.file_size:
                        raise ValueError("Archive entry size differs")
                    digest = h.hexdigest()
                    if nested:
                        self.scan_zip(tmp, artifact_id, budget,
                                      chain + (info.filename,), depth + 1)
                    elif is_object:
                        names = self.object_index.get(digest, [])
                        if names:
                            destination = self.objects / (digest + ".olean")
                            if destination.exists():
                                if file_hash(destination) != digest:
                                    raise ValueError("Existing staged object differs")
                            else:
                                os.replace(tmp, destination)
                            origin = {"artifact_id": artifact_id, "member": member,
                                      "sha256": digest, "bytes": size,
                                      "staged_path": "objects/" + digest + ".olean"}
                            for name in names:
                                self.found.setdefault(name, []).append(origin)
                        else:
                            inferred = None
                            p = info.filename.replace("\\", "/")
                            pos = p.rfind("P196/")
                            if pos >= 0:
                                inferred = p[pos:-6].replace("/", ".")
                            self.unmatched_objects.append({
                                "artifact_id": artifact_id, "member": member,
                                "sha256": digest, "bytes": size,
                                "inferred_module": inferred,
                                "expected_sha256_if_named":
                                    self.modules.get(inferred, {}).get("object_sha256")})
                    else:
                        for name in self.source_index.get(digest, []):
                            self.source_hits.setdefault(name, []).append({
                                "artifact_id": artifact_id, "member": member,
                                "sha256": digest, "bytes": size})
                finally:
                    if sink is not None:
                        sink.close()
                    if tmp is not None and tmp.exists():
                        tmp.unlink()

    def result(self, artifacts, errors, manifest_hash, completed_ids):
        complete = (completed_ids == EXPECTED_IDS and not errors
                    and not self.unsupported_containers)
        missing = [
            {"module": name, "source_sha256": row["source_sha256"],
             "object_sha256": row["object_sha256"], "imports": row["imports"]}
            for name, row in self.modules.items() if name not in self.found
        ]
        return {
            "schema": "p196-exact-artifact-only-inventory/v1",
            "status": ("COMPLETE_REQUESTED_ARTIFACT_INVENTORY" if complete
                       else "PARTIAL_INVENTORY_DO_NOT_DECLARE_ABSENCE"),
            "manifest_sha256": manifest_hash,
            "source_count_verified": len(self.modules),
            "source_graph_verified": True,
            "artifact_results": artifacts,
            "fully_scanned_artifact_ids": sorted(completed_ids),
            "expected_artifact_ids": sorted(EXPECTED_IDS),
            "all_requested_artifacts_inspected": complete,
            "matched_exact_accepted_object_count": len(self.found),
            "matched_exact_accepted_objects": self.found,
            "accepted_source_hits_in_artifacts": self.source_hits,
            "missing_exact_object_modules": missing if complete else None,
            "not_found_in_inspected_inputs": missing,
            "absence_scope": "Only the five pinned artifacts and their inspected nested ZIPs",
            "global_unavailability_asserted": False,
            "unmatched_object_entries": self.unmatched_objects,
            "unsupported_container_entries": self.unsupported_containers,
            "errors": errors,
            "proof_execution": {
                "compiler_invoked": False, "official_replay_invoked": False,
                "new_mathematical_credit": False,
                "old_unknown_session_restarted": False},
        }

def safe_error(exc):
    result = {"error_class": type(exc).__name__}
    if isinstance(exc, urllib.error.HTTPError):
        result["http_status"] = exc.code
    elif isinstance(exc, ValueError):
        result["detail"] = str(exc)[:240]
    return result

def separated(a, b):
    return a != b and a not in b.parents and b not in a.parents

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True)
    parser.add_argument("--downloads", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    package = Path(args.package).resolve()
    downloads = Path(args.downloads).resolve()
    output = Path(args.output).resolve()
    if not all(separated(a, b) for a, b in
               [(package, downloads), (package, output), (downloads, output)]):
        raise ValueError("Package, downloads and output paths must be disjoint")
    if output.exists() and any(output.iterdir()):
        raise ValueError("Output must be a fresh empty directory")
    output.mkdir(parents=True, exist_ok=True)
    downloads.mkdir(parents=True, exist_ok=True)
    try:
        manifest_path = package / "manifest.json"
        inputs_path = package / "object_inventory_inputs.json"
        if file_hash(manifest_path) != EXPECTED_MANIFEST:
            raise ValueError("Exact222 manifest hash differs")
        if file_hash(inputs_path) != EXPECTED_INPUTS:
            raise ValueError("Fixed artifact input hash differs")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        inputs = json.loads(inputs_path.read_text(encoding="utf-8"))
        if inputs["repository"] != "taco-jpg/p196-algorithm":
            raise ValueError("Repository differs")
        specs = inputs["artifacts"]
        if len(specs) != 5 or {int(x["id"]) for x in specs} != EXPECTED_IDS:
            raise ValueError("Expected the exact five artifact IDs")
        modules = verify_sources(package, manifest)
        shutil.copytree(package, output / "accepted_source_package")
        atomic_json(output / "source_preflight.json", {
            "status": "EXACT222_SOURCES_AND_IMPORT_GRAPH_VERIFIED",
            "manifest_sha256": EXPECTED_MANIFEST,
            "artifact_inputs_sha256": EXPECTED_INPUTS,
            "module_count": len(modules),
            "source_and_object_pair_pins": [
                {"module": name, "source_sha256": row["source_sha256"],
                 "object_sha256": row["object_sha256"]}
                for name, row in modules.items()],
            "object_bytes_inspected_at_preflight": 0,
            "compiler_or_replay_invoked": False,
        })
    except Exception as exc:
        atomic_json(output / "preflight_failure.json", {
            "status": "SOURCE_PREFLIGHT_FAILED_NO_INVENTORY",
            "error": safe_error(exc),
            "compiler_or_replay_invoked": False,
        })
        return 2

    token = os.environ.get("P196_GITHUB_TOKEN", "")
    inventory = Inventory(modules, output)
    artifacts = []
    errors = []
    completed_ids = set()
    for spec in specs:
        artifact_id = int(spec["id"])
        record = {
            "id": artifact_id, "run_id": spec["run_id"], "name": spec["name"],
            "pinned_zip_sha256": spec["sha256"],
            "pinned_zip_bytes": spec["size_in_bytes"],
            "inspection_status": "NOT_STARTED",
        }
        artifacts.append(record)
        stage = "download"
        try:
            zip_path = downloads / (str(artifact_id) + ".zip")
            if not zip_path.exists() and not token:
                raise ValueError("P196_GITHUB_TOKEN is absent for artifact download")
            record["download_status"] = download_artifact(
                inputs["repository"], spec, zip_path, token)
            stage = "scan"
            budget = [0]
            unsupported_before = len(inventory.unsupported_containers)
            inventory.scan_zip(zip_path, artifact_id, budget)
            record["expanded_bytes_inspected"] = budget[0]
            record["unsupported_containers"] = (
                len(inventory.unsupported_containers) - unsupported_before)
            if record["unsupported_containers"] == 0:
                record["inspection_status"] = "EXACT_ZIP_FULLY_SCANNED"
                completed_ids.add(artifact_id)
            else:
                record["inspection_status"] = "PARTIAL_UNSUPPORTED_CONTAINER"
        except Exception as exc:
            err = {"artifact_id": artifact_id, "stage": stage, **safe_error(exc)}
            errors.append(err)
            record["inspection_status"] = "FAILED_OR_PARTIAL"
            record["error"] = err
        atomic_json(output / "inventory.json", inventory.result(
            artifacts, errors, EXPECTED_MANIFEST, completed_ids))
        print(json.dumps({
            "artifact_id": artifact_id, "status": record["inspection_status"],
            "matched_exact_objects": len(inventory.found)}, sort_keys=True),
            flush=True)

    for name, origins in list(inventory.found.items()):
        expected = modules[name]["object_sha256"]
        staged = output / origins[0]["staged_path"]
        if not staged.is_file() or file_hash(staged) != expected:
            errors.append({"module": name, "stage": "final_object_recheck",
                           "error_class": "ObjectDigestChanged"})
            del inventory.found[name]
    report = inventory.result(
        artifacts, errors, EXPECTED_MANIFEST, completed_ids)
    atomic_json(output / "inventory.json", report)
    atomic_json(output / "restore_map.json", {
        "schema": "p196-exact-object-restore-map/v1",
        "status": report["status"],
        "manifest_sha256": EXPECTED_MANIFEST,
        "modules": [
            {"module": name, "source_sha256": row["source_sha256"],
             "object_sha256": row["object_sha256"],
             "source_path": "accepted_source_package/" + row["source_path"],
             "object_path": ("objects/" + row["object_sha256"] + ".olean"
                             if name in inventory.found else None),
             "target_relative_object_path": name.replace(".", "/") + ".olean",
             "original_acceptance": row["original_acceptance"]}
            for name, row in modules.items()],
        "does_not_recompile_or_promote_any_theorem": True,
    })
    if inventory.staging.exists() and not any(inventory.staging.iterdir()):
        inventory.staging.rmdir()
    atomic_json(output / "output_hashes.json", {
        str(p.relative_to(output)): file_hash(p)
        for p in sorted(output.rglob("*")) if p.is_file()
    })
    print(json.dumps({
        "status": report["status"],
        "matched_exact_accepted_objects": len(inventory.found),
        "missing_within_requested_artifacts": (
            len(report["missing_exact_object_modules"])
            if report["missing_exact_object_modules"] is not None else None),
        "compiler_or_replay_invoked": False,
    }, sort_keys=True), flush=True)
    return 0 if report["all_requested_artifacts_inspected"] else 2

if __name__ == "__main__":
    raise SystemExit(main())
