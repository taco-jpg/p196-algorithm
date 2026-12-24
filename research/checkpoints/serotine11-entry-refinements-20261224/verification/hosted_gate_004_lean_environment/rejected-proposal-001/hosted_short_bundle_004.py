"""Source-only proposal: restore exact accepted bytes and run one authorized gate.

No work occurs on import. The unchanged sealed native controller owns all Lean
processes, the 2 GiB limit, the 60-second aggregate limit, and endpoint validation.
This bootstrap never builds a dependency or tool and never creates a Git ref.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import copy
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = "taco-jpg/p196-algorithm"


def now():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise RuntimeError("Pinned byte mismatch: " + str(path))


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or "\\" in name or not path.parts:
        raise RuntimeError("Invalid relative path")
    return path


def transfer(stream, target, expected, maximum):
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with stream, target.open("xb") as output:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(block)
            if count > maximum:
                raise RuntimeError("Input exceeded its declared size cap")
            output.write(block)
    check(target, expected)
    return target


def copy_exact(source, target, expected):
    check(source, expected)
    return transfer(Path(source).open("rb"), target, expected, Path(source).stat().st_size)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


class Inputs:
    def __init__(self, config, checkout, directory, token):
        self.config, self.checkout, self.directory, self.token = config, checkout, directory, token
        self.cache, self.records = {}, []
        directory.mkdir(exist_ok=False)
        self.opener = urllib.request.build_opener(NoRedirect())

    def api(self, suffix, accept="application/vnd.github+json"):
        request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + "/" + suffix,
            headers={"Authorization": "Bearer " + self.token, "Accept": accept,
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-pinned-gate"})
        try:
            return self.opener.open(request, timeout=60)
        except urllib.error.HTTPError as exc:
            if exc.code not in (301, 302, 303, 307, 308):
                raise RuntimeError("GitHub read failed, HTTP " + str(exc.code)) from None
            location = exc.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            if parsed.scheme != "https" or not parsed.hostname or parsed.username or parsed.password:
                raise RuntimeError("Invalid artifact redirect") from None
            # A new anonymous request avoids forwarding the GitHub token.
            # Never record the signed redirect URL or authentication headers.
            try:
                return urllib.request.urlopen(location, timeout=60)
            except (urllib.error.URLError, TimeoutError):
                raise RuntimeError("Anonymous artifact transfer failed") from None
        except (urllib.error.URLError, TimeoutError):
            raise RuntimeError("GitHub read failed before receiving bytes") from None

    def fetch(self, spec, target, expected, maximum):
        kind = spec["kind"]
        if kind == "carrier_file":
            result = copy_exact(self.checkout / relative(spec["path"]), target, expected)
        elif kind == "repository_file":
            if not re.fullmatch(r"[0-9a-f]{40}", spec["commit"]):
                raise RuntimeError("Repository input is not an immutable commit")
            suffix = "contents/" + urllib.parse.quote(str(relative(spec["path"])), safe="/")
            result = transfer(self.api(suffix + "?ref=" + spec["commit"], "application/vnd.github.raw+json"),
                              target, expected, maximum)
        elif kind == "artifact":
            identifier = spec["artifact_id"]
            if not isinstance(identifier, int):
                raise RuntimeError("Artifact ID must be an integer")
            with self.api("actions/artifacts/" + str(identifier)) as stream:
                meta = json.load(stream)
            run = meta.get("workflow_run", {})
            if meta.get("id") != identifier or meta.get("expired") is not False:
                raise RuntimeError("Pinned artifact is missing or expired")
            if run.get("id") != spec["run_id"] or run.get("head_sha") != spec["source_commit"]:
                raise RuntimeError("Artifact run/source identity changed")
            if meta.get("digest") not in (None, "sha256:" + expected):
                raise RuntimeError("Artifact digest metadata changed")
            result = transfer(self.api("actions/artifacts/" + str(identifier) + "/zip"), target, expected, maximum)
        else:
            raise RuntimeError("Unknown download provider")
        self.records.append({"provider": spec, "sha256": expected, "bytes": result.stat().st_size})
        return result

    def archive(self, key):
        if key not in self.cache:
            spec = self.config["archives"][key]
            path = self.directory / (key + (".zip" if spec["format"] == "zip" else ".tar.gz"))
            self.fetch(spec, path, spec["sha256"], spec["download_limit_bytes"])
            self.cache[key] = path
        return self.cache[key]

    def member(self, key, name, target, expected, maximum):
        relative(name)
        path = self.archive(key)
        if self.config["archives"][key]["format"] == "zip":
            with zipfile.ZipFile(path) as archive:
                names = archive.namelist()
                if len(set(names)) != len(names):
                    raise RuntimeError("Duplicate archive member")
                info = archive.getinfo(name)
                if info.is_dir() or stat.S_ISLNK(info.external_attr >> 16) or info.file_size > maximum:
                    raise RuntimeError("Invalid selected ZIP member")
                return transfer(archive.open(info), target, expected, maximum)
        with tarfile.open(path, "r:gz") as archive:
            members = archive.getmembers()
            names = [item.name for item in members]
            if len(set(names)) != len(names):
                raise RuntimeError("Duplicate archive member")
            info = archive.getmember(name)
            if not info.isfile() or info.size > maximum:
                raise RuntimeError("Invalid selected tar member")
            return transfer(archive.extractfile(info), target, expected, maximum)

    def materialize(self, provider, target, expected, maximum):
        if provider["kind"] == "archive_member":
            return self.member(provider["archive"], provider["member"], target, expected, maximum)
        return self.fetch(provider, target, expected, maximum)


def restore_runtime(inputs, work):
    spec = inputs.config["runtime"]
    manifest_path = inputs.member(spec["archive"], spec["manifest_member"], work / "runtime_manifest.json",
                                  spec["manifest_sha256"], 8 * 1024 ** 2)
    manifest = json.loads(manifest_path.read_text())
    if manifest["checker_commit"] != spec["checker_commit"]:
        raise RuntimeError("Official checker source identity changed")
    if manifest["p196_compilations"] != 0 or manifest["p196_replays"] != 0:
        raise RuntimeError("Runtime export provenance has unexpected mathematical scope")
    tar_path = inputs.member(spec["archive"], spec["tar_member"], work / "runtime.tar.gz",
                             spec["tar_sha256"], 700 * 1024 ** 2)
    destination = work / "runtime-extraction"
    destination.mkdir(exist_ok=False)
    with tarfile.open(tar_path, "r:gz") as archive:
        def permitted():
            for item in archive:
                path = relative(item.name)
                if path.parts[0] != "runtime" or not (item.isfile() or item.isdir() or item.issym()):
                    raise RuntimeError("Unexpected runtime tar member")
                yield item
        archive.extractall(destination, members=permitted(), filter="data")
    checked = 0
    for item in manifest["files"]:
        path = destination / relative(item["path"])
        if item["type"] == "file":
            if path.is_symlink() or not path.is_file() or path.stat().st_size != item["bytes"]:
                raise RuntimeError("Runtime file shape changed")
            check(path, item["sha256"])
            checked += 1
        elif item["type"] == "symlink":
            if not path.is_symlink() or os.readlink(path) != item["target"]:
                raise RuntimeError("Runtime symlink changed")
            path.resolve().relative_to(destination)
        elif item["type"] != "directory" or not path.is_dir() or path.is_symlink():
            raise RuntimeError("Runtime directory changed")
    if checked != spec["regular_file_count"]:
        raise RuntimeError("Runtime inventory changed")
    return destination


def prepare(config, checkout, work, inputs, export):
    frozen = config["frozen_bundle"]
    original = {}
    for role in ("manifest", "runner", "seal", "audit"):
        item = frozen[role]
        original[role] = checkout / relative(item["path"])
        copy_exact(original[role], export / "original" / original[role].name, item["sha256"])
    plan = json.loads(original["manifest"].read_text())
    old_seal = json.loads(original["seal"].read_text())
    if old_seal["manifest_sha256"] != frozen["manifest"]["sha256"] or old_seal["runner_sha256"] != frozen["runner"]["sha256"]:
        raise RuntimeError("Original seal does not bind the original manifest/controller")
    if len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 15:
        raise RuntimeError("Three-target endpoint scope changed")
    if plan["policy"]["historical_dependency_rebuilds"] is not False:
        raise RuntimeError("Historical dependency rebuilding is prohibited")
    if {item["module"] for item in plan["dependencies"]} != set(config["dependencies"]):
        raise RuntimeError("Remote dependency coverage is not exact")
    if {item["module"] for item in plan["targets"]} != set(config["targets"]):
        raise RuntimeError("Remote target coverage is not exact")
    root = work / "checkpoint"
    root.mkdir(exist_ok=False)
    verification = root / "verification"
    verification.mkdir()
    relocated = copy.deepcopy(plan)
    changes = []

    def replace(item, key, value, pointer):
        changes.append({"field": pointer, "original": item[key], "relocated": str(value)})
        item[key] = str(value)

    replace(relocated, "checkpoint_root", root, "/checkpoint_root")
    records = {}
    for item in config["acceptance_records"]:
        target = root / "accepted-records" / (item["sha256"] + ".json")
        copy_exact(checkout / relative(item["path"]), target, item["sha256"])
        records[item["sha256"]] = target
    for index, item in enumerate(relocated["dependencies"]):
        providers = config["dependencies"][item["module"]]
        name = item["module"].replace(".", "/")
        source, obj = root / "accepted" / (name + ".lean"), root / "accepted" / (name + ".olean")
        inputs.materialize(providers["source"], source, item["source_sha256"], item["source_bytes"])
        inputs.materialize(providers["object"], obj, item["object_sha256"], item["object_bytes"])
        replace(item, "source_path", source, f"/dependencies/{index}/source_path")
        replace(item, "object_path", obj, f"/dependencies/{index}/object_path")
        replace(item, "acceptance_record", records[item["acceptance_record_sha256"]], f"/dependencies/{index}/acceptance_record")
        source.chmod(0o444)
        obj.chmod(0o444)
    for index, item in enumerate(relocated["targets"]):
        name = item["module"].replace(".", "/")
        source = root / "target-sources" / (name + ".lean")
        inputs.materialize(config["targets"][item["module"]], source, item["source_sha256"], item["source_bytes"])
        replace(item, "source_path", source, f"/targets/{index}/source_path")
        copy_exact(source, export / "target-sources" / (name + ".lean.txt"), item["source_sha256"])
    runtime_root = restore_runtime(inputs, work)
    for role, item in relocated["toolchain"].items():
        replace(item, "path", runtime_root / relative(config["runtime"][role + "_path"]), "/toolchain/" + role + "/path")
        check(item["path"], item["sha256"])
    for index, item in enumerate(relocated["standard_imports"]):
        path = runtime_root / "runtime/toolchain/lib/lean" / (item["module"].replace(".", "/") + ".olean")
        replace(item, "path", path, f"/standard_imports/{index}/path")
        check(path, item["sha256"])
    audit = copy_exact(original["audit"], verification / relative(frozen["audit"]["installed_name"]), relocated["audit_source"]["sha256"])
    replace(relocated["audit_source"], "path", audit, "/audit_source/path")
    manifest_path = verification / relative(frozen["manifest"]["installed_name"])
    runner = copy_exact(original["runner"], verification / relative(frozen["runner"]["installed_name"]), frozen["runner"]["sha256"])
    save(manifest_path, relocated)
    relocation = export / "relocation-map.json"
    save(relocation, {"status": "PATHS_RELOCATED_BYTE_IDENTITIES_PRESERVED",
        "original_manifest_sha256": frozen["manifest"]["sha256"],
        "relocated_manifest_sha256": digest(manifest_path),
        "unchanged_controller_sha256": frozen["runner"]["sha256"],
        "original_seal_sha256": frozen["seal"]["sha256"], "changes": changes,
        "dependencies": config["dependencies"], "targets": config["targets"],
        "native_commands_run_during_preparation": []})
    new_seal = copy.deepcopy(old_seal)
    new_seal.update({"manifest_path": str(manifest_path), "manifest_sha256": digest(manifest_path),
        "runner_path": str(runner), "prepared_at_utc": now(),
        "relocated_from_seal_sha256": frozen["seal"]["sha256"],
        "relocation_map_sha256": digest(relocation), "status": "RELOCATED_FOR_ONE_AUTHORIZED_HOSTED_ATTEMPT"})
    seal_path = verification / relative(frozen["seal"]["installed_name"])
    save(seal_path, new_seal)
    for path in (manifest_path, seal_path):
        copy_exact(path, export / "relocated" / path.name, digest(path))
    return root, runner, seal_path, relocated


def export_attempt(config, root, attempt, export):
    directory = root / "verification" / (config["attempt_directory_prefix"] + attempt)
    if not directory.is_dir():
        return None
    saved = export / "attempt"
    saved.mkdir(exist_ok=False)
    for item in sorted(directory.iterdir()):
        if item.is_file() and item.suffix == ".json":
            copy_exact(item, saved / item.name, digest(item))
        elif item.name == "logs" and item.is_dir():
            for log in sorted(item.iterdir()):
                if log.is_file():
                    copy_exact(log, saved / "logs" / log.name, digest(log))
    for module in config["targets"]:
        name = module.replace(".", "/") + ".olean"
        source = directory / "root" / name
        if source.is_file():
            # Preserve failed/partial objects too, without assigning acceptance.
            copy_exact(source, saved / "produced-objects" / name, digest(source))
    result = directory / "bundle-result.json"
    return json.loads(result.read_text()) if result.is_file() else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--execute", action="store_true")
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--allocation", required=True)
    parser.add_argument("--config-sha256", required=True)
    args = parser.parse_args()
    if not args.execute:
        parser.error("A separately authorized hosted execution is required")
    config_path = HERE / "hosted-config.json.txt"
    check(config_path, args.config_sha256)
    config = json.loads(config_path.read_text())
    check(Path(__file__), config["hosted_runner_sha256"])
    if os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("GITHUB_REPOSITORY") != REPOSITORY:
        parser.error("Execution is restricted to the prepared repository workflow")
    if os.environ.get("GITHUB_EVENT_NAME") != "push" or os.environ.get("GITHUB_REF") != "refs/heads/" + config["activation_branch"]:
        parser.error("Execution is restricted to the separately authorized activation branch")
    run_id, run_attempt = os.environ.get("GITHUB_RUN_ID", ""), os.environ.get("GITHUB_RUN_ATTEMPT", "")
    if not run_id.isdigit() or run_attempt != "1":
        parser.error("Only the first attempt of the explicitly authorized hosted run is allowed")
    if args.allocation != "github-actions:" + run_id + ":" + run_attempt or args.attempt != "github-" + run_id + "-" + run_attempt:
        parser.error("Allocation and attempt must identify this actual hosted run")
    if not re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")):
        parser.error("Carrier checkout must be an immutable commit")
    token = os.environ.get("GITHUB_TOKEN", "")
    if not token:
        parser.error("Read-only repository/artifact authentication is required")
    checkout = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    base = Path(os.environ["RUNNER_TEMP"]) / "p196-hosted-short-bundle-004"
    base.mkdir(exist_ok=True)
    export = base / "export"
    export.mkdir(exist_ok=True)
    work = base / "work"
    work.mkdir(exist_ok=False)
    receipt = {"status": "STARTED", "started_at_utc": now(), "repository": REPOSITORY,
        "carrier_commit": os.environ["GITHUB_SHA"], "allocation_reference": args.allocation,
        "attempt": args.attempt, "config_sha256": args.config_sha256,
        "new_dependency_builds": 0, "new_tool_builds": 0}
    inputs, root, result = None, None, None
    try:
        copy_exact(config_path, export / "hosted-config.json", args.config_sha256)
        copy_exact(Path(__file__), export / Path(__file__).name, config["hosted_runner_sha256"])
        inputs = Inputs(config, checkout, work / "inputs", token)
        root, runner, seal, plan = prepare(config, checkout, work, inputs, export)
        save(export / "preflight-complete.json", {
            "status": "ALL_PINNED_BYTES_MATERIALIZED_NO_NATIVE_EXECUTION_YET",
            "accepted_dependencies": len(plan["dependencies"]), "targets": 3, "endpoints": 15,
            "relocated_seal_sha256": digest(seal), "allocation_reference": args.allocation,
            "native_commands_run": [], "downloads": inputs.records})
        command = [sys.executable, str(runner), "--execute", "--attempt", args.attempt,
                   "--allocation", args.allocation, "--seal-sha256", digest(seal)]
        environment = os.environ.copy()
        for key in ("GITHUB_TOKEN", "GH_TOKEN"):
            environment.pop(key, None)
        # Sole native-controller invocation; no historical reconstruction or retry.
        with (export / "native-controller.log").open("xb") as log:
            process = subprocess.run(command, cwd=root, env=environment, check=False,
                                     stdout=log, stderr=subprocess.STDOUT)
        result = export_attempt(config, root, args.attempt, export)
        receipt["controller_exit_code"] = process.returncode
        if process.returncode != 0 or result is None or result["status"] != "PASSED_ALL_TARGETS":
            raise RuntimeError("The one native attempt failed or is incomplete; no retry was made")
        if result["native_process_count"] != 11 or result["aggregate_native_wall_seconds"] > 60.0:
            raise RuntimeError("Native sequence or budget differs from the sealed plan")
        if set(result["produced_objects"]) != set(config["targets"]):
            raise RuntimeError("Native object inventory changed")
        if set(result["imported_endpoint_axioms"]) != set(plan["endpoint_inventory"]):
            raise RuntimeError("Imported endpoint inventory changed")
        receipt["status"] = "PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT"
        receipt["native_result"] = result
    except Exception as exc:
        receipt["status"] = "FAILED_OR_INCOMPLETE_NO_RETRY"
        receipt["failure"] = str(exc)
        if root is not None and not (export / "attempt").exists():
            result = export_attempt(config, root, args.attempt, export)
        receipt["native_result"] = result
    finally:
        receipt["finished_at_utc"] = now()
        receipt["downloads"] = inputs.records if inputs is not None else []
        save(export / "hosted-result.json", receipt)
        save(export / "export-index.json", {
            str(path.relative_to(export)): {"sha256": digest(path), "bytes": path.stat().st_size}
            for path in sorted(export.rglob("*")) if path.is_file()})
    print(json.dumps({"status": receipt["status"], "receipt": str(export / "hosted-result.json")}), flush=True)
    return 0 if receipt["status"] == "PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT" else 1


if __name__ == "__main__":
    sys.exit(main())
