#!/usr/bin/env python3
"""Independently bind two completed hosted reports to exact Git sources.
Read-only Git/GitHub operations only. No Lean, Lake, solver, or native execution.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/f86-independent-evidence-audit-20261224"

def require(value, message):
    if not value:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def git(*args):
    require(args[0] in {"rev-parse", "show", "ls-tree", "merge-base", "bundle"},
            "Non-read-only Git command refused")
    p = subprocess.run(["git", "--no-replace-objects", *args], capture_output=True)
    require(p.returncode == 0, "Read-only Git command failed: " + repr(args))
    return p.stdout

def ancestor(a, b):
    require(HEX40.fullmatch(a) and HEX40.fullmatch(b), "Invalid commit identity")
    p = subprocess.run(["git", "--no-replace-objects", "merge-base", "--is-ancestor", a, b],
                       capture_output=True)
    require(p.returncode == 0, "Required Git ancestry not established")

def api(path, output):
    require(path.startswith("repos/" + REPO + "/"), "Unexpected API repository")
    with output.open("xb") as stream:
        p = subprocess.run(["gh", "api", "--method", "GET", path],
                           stdout=stream, stderr=subprocess.PIPE)
    require(p.returncode == 0, "Read-only GitHub API request failed: " + path)
    return output

def api_json(path, output):
    api(path, output)
    return json.loads(output.read_bytes())

class Blobs:
    def __init__(self):
        self.p = subprocess.Popen(["git", "--no-replace-objects", "cat-file", "--batch"],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE)
        self.hashes = {}
        self.bodies = {}

    def read(self, oid, keep=False):
        require(HEX40.fullmatch(oid), "Invalid Git blob identity")
        if oid in self.hashes and (not keep or oid in self.bodies):
            return self.hashes[oid], self.bodies.get(oid)
        self.p.stdin.write((oid + "\n").encode())
        self.p.stdin.flush()
        fields = self.p.stdout.readline().strip().split()
        require(len(fields) == 3 and fields[0].decode() == oid and fields[1] == b"blob",
                "Missing or unexpected Git blob")
        remaining = int(fields[2])
        h = hashlib.sha256()
        parts = [] if keep else None
        while remaining:
            block = self.p.stdout.read(min(remaining, 1024 * 1024))
            require(block, "Truncated Git blob")
            remaining -= len(block)
            h.update(block)
            if keep:
                parts.append(block)
        require(self.p.stdout.read(1) == b"\n", "Invalid Git batch framing")
        value = (h.hexdigest(), int(fields[2]))
        self.hashes[oid] = value
        if keep:
            self.bodies[oid] = b"".join(parts)
        return value, self.bodies.get(oid)

    def close(self):
        self.p.stdin.close()
        require(self.p.wait(timeout=30) == 0, "Git blob reader did not finish cleanly")

def git_tree(ref):
    require(HEX40.fullmatch(ref), "Invalid source commit")
    entries = {}
    for row in git("ls-tree", "-rz", "--full-tree", ref).split(b"\0"):
        if not row:
            continue
        meta, name = row.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        path = name.decode("utf-8")
        require(path not in entries, "Duplicate Git path")
        entries[path] = {"mode": mode, "kind": kind, "oid": oid}
    return entries

def body(blobs, tree, path):
    row = tree.get(path)
    require(row and row["kind"] == "blob" and row["mode"] in {"100644", "100755"},
            "Required regular Git source missing: " + path)
    return blobs.read(row["oid"], keep=True)[1]

def check_bundle(folder, source, base):
    path = folder / "checked_source.bundle"
    receipt = json.loads((folder / "bundle_receipt.json").read_bytes())
    require(receipt["head"] == source and receipt["prerequisite"] == base,
            "Bundle receipt source mismatch")
    require(path.stat().st_size == receipt["bytes"] and file_digest(path) == receipt["sha256"],
            "Bundle bytes changed")
    prerequisites, refs = [], []
    with path.open("rb") as stream:
        require(stream.readline().startswith(b"# v2 git bundle"), "Unexpected bundle format")
        for _ in range(20000):
            line = stream.readline()
            require(line, "Truncated bundle header")
            if line == b"\n":
                break
            text = line.decode("utf-8").rstrip("\n")
            if text.startswith("-"):
                oid = text[1:].split(" ", 1)[0]
                ancestor(oid, base)
                prerequisites.append(oid)
            else:
                oid, name = text.split(" ", 1)
                require(HEX40.fullmatch(oid), "Invalid bundle ref identity")
                refs.append({"commit": oid, "ref": name})
        else:
            raise ValueError("Oversized bundle header")
    require(len(refs) == 1 and refs[0]["commit"] == source, "Bundle source ref mismatch")
    git("bundle", "verify", str(path))
    return {"sha256": receipt["sha256"], "bytes": receipt["bytes"],
            "prerequisites": prerequisites, "refs": refs, "git_bundle_verify_exit": 0}

def extract_zip(archive, destination):
    destination.mkdir()
    records, names, total = [], set(), 0
    with zipfile.ZipFile(archive) as z:
        require(len(z.infolist()) <= 2000, "Unexpected artifact member count")
        for entry in z.infolist():
            p = PurePosixPath(entry.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in entry.filename
                    and p.parts and p.as_posix() == entry.filename.rstrip("/"),
                    "Unsafe artifact member path")
            require(entry.filename not in names, "Duplicate artifact member")
            names.add(entry.filename)
            mode = entry.external_attr >> 16
            require(not stat.S_ISLNK(mode), "Artifact symlink refused")
            target = destination.joinpath(*p.parts)
            if entry.is_dir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            require(stat.S_IFMT(mode) in {0, stat.S_IFREG}, "Nonregular artifact member")
            total += entry.file_size
            require(total <= 512 * 1024 * 1024, "Artifact exceeds bounded data budget")
            target.parent.mkdir(parents=True, exist_ok=True)
            h, count = hashlib.sha256(), 0
            with z.open(entry) as source, target.open("xb") as out:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    out.write(block)
                    h.update(block)
                    count += len(block)
            require(count == entry.file_size, "Artifact member length mismatch")
            records.append({"path": p.as_posix(), "bytes": count, "sha256": h.hexdigest()})
    return records

def bind_report(blobs, target, folder, number, config, audit_output):
    spec = target["rounds"][number - 1]
    report_path = folder / "verification.json"
    report_raw = report_path.read_bytes()
    report = json.loads(report_raw)
    source_receipt = json.loads((folder / "source_receipt.json").read_bytes())
    source = spec["source_commit"]
    require(source_receipt["status"] == "SOURCE_PREPARED_GATE_NOT_YET_RUN"
            and source_receipt["round"] == number
            and source_receipt["bootstrap"] == target["bootstrap"]
            and source_receipt["base"] == target["gate_base"]
            and source_receipt["commit"] == source, "Prepared-source receipt mismatch")
    require(source_receipt["tree"] == git("rev-parse", source + "^{tree}").decode().strip(),
            "Actual Git tree mismatch")
    require(source_receipt["parents"] ==
            git("show", "-s", "--format=%P", source).decode().strip().split(),
            "Actual Git parents mismatch")
    ancestor(source_receipt["main_before_gate"], source)
    tree = git_tree(source)
    require(report["status"] == "passed" and report["errors"] == []
            and report["mode"] == "changed" and report["base"] == target["gate_base"]
            and report["source_commit"] == source, "Report is not the exact completed changed gate")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", "Incomplete report phase")
        require(report["phases"][phase].get("errors", []) == [], "Report phase has errors")
    require(report["phases"]["build"]["returncode"] == 0, "Build did not succeed")
    actual = {}
    source_bindings = []
    for path, row in sorted(tree.items()):
        if path.startswith("lean/P196/") and path.endswith(".lean"):
            require(row["kind"] == "blob" and row["mode"] in {"100644", "100755"},
                    "Nonregular active Lean source")
            (sha, size), _ = blobs.read(row["oid"])
            module = path[5:-5].replace("/", ".")
            actual[module] = sha
            source_bindings.append({"module": module, "path": path, "git_blob": row["oid"],
                                    "bytes": size, "sha256": sha})
    require(report["source_modules_sha256"] == actual, "Full active-source hash map differs")
    registry = json.loads(body(blobs, tree, "lean/registry.json"))
    for path in sorted(tree):
        if path.startswith("lean/registry.d/") and path.endswith(".json"):
            require(len(PurePosixPath(path).parts) == 3, "Unexpected nested registry fragment")
            fragment = json.loads(body(blobs, tree, path))
            name = PurePosixPath(path).stem
            require(set(fragment) == {name} and name not in registry["projects"],
                    "Invalid or duplicate registry project")
            registry["projects"].update(fragment)
    registry_hash = digest(json.dumps(registry, sort_keys=True).encode())
    require(report["registry_sha256"] == registry_hash, "Merged registry identity differs")
    projects = registry["projects"]
    registered = {m for project in projects.values() for m in project["modules"]}
    require(registered == set(actual), "Source/registry coverage differs")
    require(set(registry["allowed_axioms"]) == ALLOWED
            and report["allowed_axioms"] == sorted(ALLOWED), "Axiom policy differs")
    require(report["registered_projects"] == len(projects)
            and report["registered_endpoint_entries"] ==
            sum(len(p["endpoints"]) for p in projects.values()), "Registry totals differ")
    toolchain_raw = body(blobs, tree, "lean/lean-toolchain")
    toolchain = toolchain_raw.decode().strip()
    require(toolchain == "leanprover/lean4:v4.19.0" and report["toolchain"] == toolchain,
            "Toolchain differs")
    require(re.search(r"\bversion 4\.19\.0(?:,|\))", report["compiler_version"]),
            "Compiler version report differs")
    for path, expected in config["verification_inputs"].items():
        require(digest(body(blobs, tree, path)) == expected, "Verification input differs: " + path)
    require(report["verification_script_sha256"] == config["verification_inputs"]["tools/verify.py"]
            and report["verification_support_sha256"] ==
            {"lean_source.py": config["verification_inputs"]["tools/lean_source.py"]},
            "Report verification script pins differ")
    source_tree_hash = digest(json.dumps({"modules": actual, "registry": registry_hash,
                                          "toolchain": toolchain}, sort_keys=True).encode())
    require(report["source_tree_sha256"] == source_tree_hash, "Combined source identity differs")
    requested = report["requested_build_modules"]
    require(len(requested) == len(set(requested)) == spec["selected_modules"]
            and set(requested) <= set(actual), "Requested build coverage differs")
    require(report["phases"]["build"]["selected_module_count"] == len(requested),
            "Build selected count differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == len(requested) and replay["incomplete_count"] == 0
            and replay["requested_replay_count"] == spec["fresh_replays"]
            and replay["accepted_unchanged_count"] == spec["unchanged_replays"]
            and replay["requested_replay_count"] + replay["accepted_unchanged_count"] == len(requested),
            "Replay coverage differs")
    require(set(replay["accepted_module_keys"]) == set(requested)
            and all(HEX64.fullmatch(x) for x in replay["accepted_module_keys"].values()),
            "Missing accepted replay keys")
    audit_projects = report["requested_audit_projects"]
    require(len(audit_projects) == len(set(audit_projects)) and set(audit_projects) <= set(projects),
            "Requested endpoint-project set differs")
    expected_audits = {n for n in audit_projects if projects[n]["endpoints"]}
    require(set(report["endpoint_audits"]) == expected_audits, "Endpoint audit coverage differs")
    for name, count in target["required_projects"].items():
        require(name in expected_audits and len(projects[name]["endpoints"]) == count,
                "Original contribution endpoint project is absent")
    endpoint_count = 0
    for name in sorted(expected_audits):
        audit = report["endpoint_audits"][name]
        endpoints = projects[name]["endpoints"]
        require(audit["requested"] == endpoints
                and set(audit["observed_axioms"]) == set(endpoints), "Endpoint contract differs")
        require(all(set(axioms) <= ALLOWED for axioms in audit["observed_axioms"].values()),
                "Unpermitted axiom reported")
        endpoint_count += len(endpoints)
    require(endpoint_count == spec["endpoint_entries"] ==
            report["phases"]["axioms"]["endpoint_entries_checked"], "Endpoint totals differ")
    intake_path = target["checkpoint_root"] + "/intake.json"
    intake_raw = body(blobs, tree, intake_path)
    require(digest(intake_raw) == target["intake_sha256"], "Original intake bytes differ")
    intake = json.loads(intake_raw)
    require(intake["base"] == target["gate_base"] and intake["P196_resolved"] is False,
            "Original intake scope differs")
    for row in intake["payload"]:
        if row["path"].startswith("lean/P196/") and row["path"].endswith(".lean"):
            require(row["path"][5:-5].replace("/", ".") in requested,
                    "Original new proof source is absent from selected replay coverage")
        raw = body(blobs, tree, row["path"])
        require(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
                "Original contribution payload differs: " + row["path"])
    for path, expected in target["execution_sources"].items():
        require(digest(body(blobs, tree, path)) == expected, "Original execution source differs")
    bundle = check_bundle(folder, source, target["gate_base"])
    pub = json.loads((folder / "publication_receipt.json").read_bytes())
    require(pub["commit"] == source and pub["force"] is False, "Publication identity differs")
    if number < len(target["rounds"]):
        require(pub["status"] == "NOT_PUSHED_MAIN_ADVANCED"
                and pub["expected_main"] == source_receipt["main_before_gate"],
                "Earlier round publication state differs")
    else:
        require(pub["status"] == "PUSH_SUCCEEDED_READBACK_MATCH"
                and pub["readback"] == source == target["published_source"]
                and pub["expected_previous"] == source_receipt["main_before_gate"]
                and pub["report_sha256"] == digest(report_raw) == target["final_report_sha256"]
                and pub["P196_resolved"] is False, "Final publication readback differs")
    result = {"round": number, "source_commit": source, "source_tree": source_receipt["tree"],
              "report_sha256": digest(report_raw), "all_active_source_count": len(actual),
              "registry_sha256": registry_hash, "source_tree_sha256": source_tree_hash,
              "selected_modules": len(requested), "fresh_replays": replay["requested_replay_count"],
              "unchanged_replays": replay["accepted_unchanged_count"],
              "endpoint_entries": endpoint_count, "bundle": bundle,
              "publication": pub, "all_source_bytes_bound": True,
              "new_Lean_execution_by_this_audit": False}
    audit_output.mkdir()
    save(audit_output / "source_bindings.json", source_bindings)
    save(audit_output / "binding.json", result)
    return result, source_receipt, pub

def audit_target(blobs, target, out, config):
    directory = out / target["key"]
    directory.mkdir()
    prefix = "repos/" + REPO
    run = api_json(prefix + "/actions/runs/" + str(target["run_id"]), directory / "run.json")
    require(run["id"] == target["run_id"] and run["status"] == "completed"
            and run["conclusion"] == "success" and run["head_sha"] == target["bootstrap"]
            and run["run_attempt"] == 1, "Original workflow is not the pinned completed run")
    artifact = api_json(prefix + "/actions/artifacts/" + str(target["artifact_id"]),
                        directory / "artifact.json")
    require(artifact["id"] == target["artifact_id"] and artifact["name"] == target["artifact_name"]
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == target["run_id"]
            and artifact["workflow_run"]["head_sha"] == target["bootstrap"]
            and artifact["digest"] == "sha256:" + target["artifact_sha256"]
            and artifact["size_in_bytes"] == target["artifact_bytes"], "Artifact metadata differs")
    archive = api(prefix + "/actions/artifacts/" + str(target["artifact_id"]) + "/zip",
                  directory / "original_artifact.zip")
    require(archive.stat().st_size == target["artifact_bytes"]
            and file_digest(archive) == target["artifact_sha256"], "Original artifact ZIP differs")
    contents = directory / "contents"
    members = extract_zip(archive, contents)
    save(directory / "original_members.json", members)
    folders = sorted(p for p in contents.glob("round_*") if p.is_dir())
    require([p.name for p in folders] ==
            ["round_%04d" % i for i in range(1, len(target["rounds"]) + 1)],
            "Original round inventory differs")
    results, sources, publications = [], [], []
    for number, folder in enumerate(folders, 1):
        result, source, publication = bind_report(blobs, target, folder, number, config,
                                                  directory / ("round_%04d_audit" % number))
        results.append(result)
        sources.append(source)
        publications.append(publication)
    for i in range(len(results) - 1):
        ancestor(publications[i]["observed_main"], sources[i + 1]["main_before_gate"])
        require(sources[i + 1]["parents"][0] == results[i]["source_commit"],
                "Round continuation parent differs")
    root_publication = json.loads((contents / "publication_receipt.json").read_bytes())
    require(root_publication == publications[-1], "Top-level publication differs")
    current = api_json(prefix + "/git/ref/heads/main", directory / "main_observation.json")
    current_sha = current["object"]["sha"]
    require(HEX40.fullmatch(current_sha), "Invalid current main observation")
    comparison = api_json(prefix + "/compare/" + target["published_source"] + "..." + current_sha,
                          directory / "publication_ancestry.json")
    require(comparison["base_commit"]["sha"] == target["published_source"]
            and comparison["merge_base_commit"]["sha"] == target["published_source"]
            and comparison["status"] in {"ahead", "identical"},
            "Published source is not established in observed main ancestry")
    result = {"key": target["key"], "status": "PASS_ORIGINAL_ARTIFACT_AND_GIT_SOURCE_BINDING",
              "run_id": target["run_id"], "artifact_id": target["artifact_id"],
              "artifact_sha256": target["artifact_sha256"], "artifact_bytes": target["artifact_bytes"],
              "published_source": target["published_source"], "observed_main": current_sha,
              "rounds": results,
              "scope": "Independent source/receipt integrity audit. Original official build/replay/axiom outcomes are retained; no Lean or scientific computation was rerun."}
    save(directory / "result.json", result)
    return result

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF_NAME") == BRANCH, "Unexpected audit workflow identity")
    config_path, out = Path(sys.argv[1]), Path(sys.argv[2])
    require(not out.exists(), "Audit output already exists")
    out.mkdir(parents=True)
    config = json.loads(config_path.read_bytes())
    require(config["schema"] == 1 and config["repository"] == REPO, "Audit contract differs")
    require(file_digest(Path(__file__)) == config["audit_script_sha256"], "Audit source pin differs")
    shutil.copyfile(config_path, out / "audit_contract.json")
    shutil.copyfile(Path(__file__), out / "audit.py")
    save(out / "audit_invocation.json", {"status": "RUNNING", "audit_commit": os.environ["GITHUB_SHA"],
          "audit_script_sha256": config["audit_script_sha256"], "contract_sha256": file_digest(config_path),
          "Lean_rebuild": False, "remote_mutations": False})
    blobs = Blobs()
    try:
        results = [audit_target(blobs, t, out, config) for t in config["targets"]]
        blobs.close()
        save(out / "result.json", {"status": "PASS_ALL_PINNED_ORIGINAL_ARTIFACT_BINDINGS",
              "audit_commit": os.environ["GITHUB_SHA"], "results": results,
              "Lean_rebuild": False, "remote_mutations": False,
              "scope": "Changed-gate source/receipt binding only; no new whole-repository proof success is inferred."})
        print(json.dumps({"status": "PASS_ALL_PINNED_ORIGINAL_ARTIFACT_BINDINGS",
                          "targets": [x["key"] for x in results]}, sort_keys=True))
    except Exception as exc:
        save(out / "failure.json", {"status": "FAILED_OR_INCOMPLETE",
              "error_type": type(exc).__name__, "message": str(exc),
              "Lean_rebuild": False, "remote_mutations": False})
        raise

if __name__ == "__main__":
    main()
