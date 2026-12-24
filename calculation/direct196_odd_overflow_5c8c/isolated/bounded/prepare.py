#!/usr/bin/env python3
"""Authenticate original History289 and copy the exact required source/object closure."""
import argparse, hashlib, importlib.util, json, os, re, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CHUNK = 1024 * 1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def load_module(path, expected, name):
    require(path.is_file() and not path.is_symlink() and digest(path) == expected,
            "pinned Python input: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def current_bytes(root, relative, wanted):
    path = root / relative
    require(path.is_file() and not path.is_symlink(), "regular source: " + relative)
    raw = path.read_bytes()
    require(sha(raw) == wanted, "source hash: " + relative)
    return raw

def copy_member(z, member, binding, destination):
    require(not destination.exists(), "output collision: " + str(destination))
    destination.parent.mkdir(parents=True, exist_ok=True)
    h, count = hashlib.sha256(), 0
    with z.open(member) as source, destination.open("xb") as target:
        for block in iter(lambda: source.read(CHUNK), b""):
            count += len(block)
            require(count <= binding["bytes"], "growing ZIP member")
            target.write(block)
            h.update(block)
    require(count == binding["bytes"] and h.hexdigest() == binding["sha256"],
            "copied original member mismatch: " + member)
    destination.chmod(0o444)

def prepare(root, out, policy, policy_raw):
    require(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
            os.environ["GITHUB_REF_NAME"] == policy["branch"] and
            os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact isolated workflow")
    require(sha(policy_raw) == os.environ["PINS_SHA256"], "policy bytes")
    for relative, wanted in policy["program_sha256"].items():
        current_bytes(root, relative, wanted)
    old = policy["original"]
    reader = load_module(root / old["reader_path"], old["reader_sha256"],
                         "unchanged_history_reader")
    parser = load_module(root / "tools/lean_source.py",
                         old["protected_sha256"]["tools/lean_source.py"],
                         "unchanged_import_parser")
    base = "https://api.github.com/repos/" + policy["repository"]
    original = out / "original"
    original.mkdir()
    for name, suffix in (("artifact.json", "/actions/artifacts/" + str(old["artifact_id"])),
                         ("run.json", "/actions/runs/" + str(old["run_id"])),
                         ("job.json", "/actions/jobs/" + str(old["job_id"]))):
        (original / name).write_bytes(reader.get(base + suffix))
    artifact = json.loads((original / "artifact.json").read_bytes())
    run = json.loads((original / "run.json").read_bytes())
    job = json.loads((original / "job.json").read_bytes())
    require(artifact["id"] == old["artifact_id"] and artifact["name"] == old["artifact_name"]
            and not artifact["expired"] and artifact["size_in_bytes"] == old["artifact_bytes"]
            and artifact["digest"] == "sha256:" + old["zip_sha256"]
            and artifact["workflow_run"]["id"] == old["run_id"]
            and artifact["workflow_run"]["head_sha"] == old["source_commit"],
            "original artifact identity")
    require(run["id"] == old["run_id"] and run["head_sha"] == old["source_commit"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["run_attempt"] == 1, "original accepted run")
    require(job["id"] == old["job_id"] and job["run_id"] == old["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "success",
            "original accepted job")
    archive = original / "dependencies.zip"
    raw = reader.get(base + "/actions/artifacts/" + str(old["artifact_id"]) + "/zip")
    require(len(raw) == old["artifact_bytes"] and sha(raw) == old["zip_sha256"],
            "original complete ZIP bytes")
    archive.write_bytes(raw)
    del raw
    pins = {k: old[k] for k in ("repository", "artifact_id", "artifact_name",
            "source_commit", "run_id", "run_attempt", "zip_sha256", "report_sha256",
            "selected_modules", "protected_sha256")}
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        require(len(infos) <= 10000 and sum(i.file_size for i in infos) <= 1073741824
                and all(i.file_size <= 268435456 for i in infos), "bounded original archive")
        for name, field in (("manifest.json", "manifest_sha256"),
                            ("verification.json", "report_sha256"),
                            ("native_replay_ledger_binding.json", "binding_sha256"),
                            ("kernel-replay-ok.json", "ledger_sha256")):
            raw = z.read(name)
            if field == "report_sha256":
                require(sha(raw) == old["report_sha256"], "original known report")
            pins[field] = sha(raw)
            (original / name).write_bytes(raw)
    _unused, original_ledger, validation = reader.validate(archive, pins, root)
    # Preserve authentic original metadata in the bounded job log before any per-module check.
    # These are the unchanged archive member bytes, not inferred acceptance records.
    for name in ("manifest.json", "native_replay_ledger_binding.json", "kernel-replay-ok.json"):
        metadata = (original / name).read_bytes()
        print("BEGIN_ORIGINAL_METADATA " + json.dumps(
            {"file": name, "bytes": len(metadata), "sha256": sha(metadata)},
            sort_keys=True), flush=True)
        print(metadata.decode("utf-8"), end="", flush=True)
        if not metadata.endswith(b"\n"):
            print(flush=True)
        print("END_ORIGINAL_METADATA " + name, flush=True)
    manifest = json.loads((original / "manifest.json").read_bytes())
    report = json.loads((original / "verification.json").read_bytes())
    ledger = json.loads(original_ledger)
    require(validation["dependency_modules"] == 289 and validation["checked_files"] == 867
            and sum(len(a["requested"]) for a in report["endpoint_audits"].values()) == 79,
            "original289/867/79 scope")
    require(report["toolchain"] == policy["runtime"]["toolchain"], "original toolchain")
    rows = {row["module"]: row for row in manifest["modules"]}
    require(len(rows) == 289, "unique original modules")
    targets = policy["targets"]
    require(len(targets) == 4 and len(policy["target_order"]) == 4
            and set(policy["target_order"]) == set(targets)
            and sum(len(t["endpoints"]) for t in targets.values()) == 11,
            "exact new4/11 scope")
    require(not set(targets).intersection(rows), "new targets already archived")
    visited, imports = set(), {}
    def visit(name):
        if name in visited:
            return
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name) is not None, "module name")
        visited.add(name)
        relative = "lean/" + name.replace(".", "/") + ".lean"
        wanted = targets[name]["source_sha256"] if name in targets else rows[name]["source_sha256"]
        raw = current_bytes(root, relative, wanted)
        deps = parser.imports(raw.decode("utf-8"))
        imports[name] = deps
        for dep in deps:
            if dep.startswith("P196."):
                require(dep in targets or dep in rows, "unaccepted dependency: " + dep)
                visit(dep)
    for name in policy["target_order"]:
        visit(name)
    accepted = visited - set(targets)
    require(len(visited) == 291 and len(accepted) == 287
            and accepted == set(policy["required_original_modules"]), "exact parsed closure")
    require(set(rows) - accepted == {"P196.Direct196Overflow.FirstHitSharpAllTimes",
            "P196.Direct196Overflow.AZeroNineNineEntrance"}, "only two unused original modules")
    ready = set(accepted)
    for name in policy["target_order"]:
        require(imports[name] == targets[name]["imports"]
                and all(d in ready for d in imports[name] if d.startswith("P196.")),
                "new target order: " + name)
        ready.add(name)
    payload = out / "payload"
    (payload / "sources").mkdir(parents=True)
    (payload / "lib").mkdir()
    bindings = {}
    with zipfile.ZipFile(archive) as z:
        for name in sorted(accepted):
            row = rows[name]
            require(row["source_matches_report"] is True
                    and ledger.get(name) == row["computed_kernel_key"],
                    "original recorded acceptance key absent/mismatched: " + name)
            require(row["imports"] == [d for d in imports[name] if d.startswith("P196.")],
                    "original parsed imports: " + name)
            stem = name.replace(".", "/")
            files = {item["path"]: item for item in row["files"]}
            require(set(files) == {"lean/" + stem + ext for ext in (".lean",".olean",".trace")},
                    "complete original triple")
            source, obj = "sources/" + stem + ".lean", "lib/" + stem + ".olean"
            copy_member(z, "lean/" + stem + ".lean", files["lean/" + stem + ".lean"], payload / source)
            copy_member(z, "lean/" + stem + ".olean", files["lean/" + stem + ".olean"], payload / obj)
            bindings[name] = {"source": source, "object": obj, "imports": imports[name],
                "source_sha256": row["source_sha256"], "object_sha256": row["olean_sha256"],
                "original_stored_kernel_key": row["computed_kernel_key"],
                "new_compilation": False, "new_replay": False}
    audits = out / "audits"
    audits.mkdir()
    for name in policy["target_order"]:
        target = targets[name]
        raw = current_bytes(root, target["source_file"], target["source_sha256"])
        destination = payload / target["source"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        destination.chmod(0o444)
        require(not (payload / target["object"]).exists(), "preexisting new output")
        audit = current_bytes(root, target["audit_file"], target["audit_sha256"])
        (audits / (name.rsplit(".",1)[1] + ".lean")).write_bytes(audit)
    (out / "policy.json").write_bytes(policy_raw)
    atomic(out / "accepted_inputs.json", bindings)
    atomic(out / "original_pins.json", pins)
    atomic(out / "parsed_imports.json", imports)
    receipt = {"schema":"p196.bounded-gap.original-isolated-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"], "policy_sha256":sha(policy_raw),
        "original_validation":validation, "original_pins":pins,
        "accepted_inputs":287, "new_targets":4, "endpoints":11,
        "protected_parser_executed":True, "all_original_files_validated":867,
        "original_ledger_bytes_unchanged":sha((original/"kernel-replay-ok.json").read_bytes()) == pins["ledger_sha256"],
        "original_ledger_entries_created":False, "traces_created":False,
        "auxiliaries_required":False, "cache_writes":False, "Lean_invocations":0,
        "new_proof_acceptance_claimed":False}
    atomic(out / "intake.json", receipt)
    print(json.dumps(receipt, sort_keys=True), flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--policy", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    root = Path.cwd().resolve()
    out = Path(args.out).resolve()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    require(out.is_relative_to(temp) and not out.is_relative_to(root) and not out.exists(),
            "fresh output under RUNNER_TEMP")
    out.mkdir()
    raw = Path(args.policy).read_bytes()
    try:
        prepare(root, out, json.loads(raw), raw)
    except BaseException as error:
        atomic(out / "intake_failure.json", {"status":"REJECTED", "error":repr(error),
               "Lean_invocations":0, "new_proof_acceptance_claimed":False})
        raise

if __name__ == "__main__":
    main()
