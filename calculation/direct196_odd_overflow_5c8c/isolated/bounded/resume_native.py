#!/usr/bin/env python3
"""Stage one original passed native leaf; its complete-type audit is still mandatory."""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True

MODULE = "P196.Direct196Overflow.AZeroSecondHold"
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/bounded"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1048576), b""):
            h.update(data)
    return h.hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def check_audit_alpha(root, policy):
    refs = policy["resume_native"]["audit_reference_files"]
    need(set(refs) == set(policy["targets"]), "all four original expected types")
    for name, ref in refs.items():
        original = root / ref["path"]
        current = root / policy["targets"][name]["audit_file"]
        need(sha(original) == ref["sha256"] and
             sha(current) == policy["targets"][name]["audit_sha256"], "pinned complete audit")
        raw = current.read_bytes()
        restored, count = re.subn(rb"\((_h[A-Za-z0-9_]+)(\s*:)",
            lambda m: b"(" + m.group(1)[1:] + m.group(2), raw)
        need(count == ref["renamed_occurrences"] and restored == original.read_bytes(),
             "only unused expected-type binder names changed")

def validate_native(target, runtime, old_policy, policy):
    r = policy["resume_native"]
    b = policy["targets"][MODULE]
    need(r["module"] == MODULE and policy["target_order"][0] == MODULE, "one first native leaf")
    need(target["module"] == MODULE and target["status"] == "passed" and
         target["stage"] == "complete", "original three native phases passed")
    need(target["source_sha256"] == b["source_sha256"] == r["source_sha256"]
         and target["object_sha256"] == r["object_sha256"], "same source and object")
    need(target["endpoints"] == b["endpoints"] and
         target["completed_predecessors"] == [] and target["predecessor_objects"] == {},
         "exact original four endpoint scope")
    for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(target[flag] is True, "original immutable object: " + flag)
    need(target["axioms"] == target["build_axioms"] == r["expected_axioms"],
         "original standard axiom map")
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"], "same verified runtime")
    need(old_policy["utility_sha256"] == policy["utility_sha256"] and
         old_policy["original"] == policy["original"] and
         old_policy["prior_acceptance"] == policy["prior_acceptance"] and
         old_policy["runtime"] == policy["runtime"] and
         old_policy["limits"] == policy["limits"] and
         old_policy["required_original_modules"] == policy["required_original_modules"],
         "same original proof environment")
    old_binding = dict(old_policy["targets"][MODULE])
    new_binding = dict(b)
    old_binding.pop("audit_sha256")
    new_binding.pop("audit_sha256")
    need(old_binding == new_binding, "only the missing full-type audit pin differs")
    for key, filename in PHASE_LOGS.items():
        a = target[key]
        need(a["status"] == "passed" and a["exit_code"] == 0 and
             a["wall_timeout"] is False and a["LEAN_NUM_THREADS"] == "1" and
             a["cpu_limit_seconds"] == 1200 and a["wall_limit_seconds"] == 1200 and
             a["address_space_limit_bytes"] == 8589934592 and len(a["cpu_affinity"]) == 1,
             "original bounded native action: " + key)
        need(Path(a["log"]).name == filename, "original native log name")
    need(target["build"]["command"] == [runtime["compiler"], "-j1",
         "-DwarningAsError=true", "-o", target["object"], target["source"]],
         "original strict compile command")
    need(target["replay"]["command"] == [runtime["checker"], MODULE],
         "original official same-object checker command")
    audit = str(Path(target["endpoint_audit"]["log"]).parent / "AuditTarget0.lean")
    need(target["endpoint_audit"]["command"] == [runtime["compiler"], "-j1",
         "-DwarningAsError=true", audit], "original imported endpoint audit command")

def check_api(a, r, j, expected):
    need(a["id"] == expected["artifact_id"] and a["name"] == expected["artifact_name"] and
         a["size_in_bytes"] == expected["artifact_bytes"] and
         a["digest"] == "sha256:" + expected["artifact_sha256"] and not a["expired"] and
         a["workflow_run"]["id"] == expected["run_id"] and
         a["workflow_run"]["head_sha"] == expected["source_commit"], "exact artifact origin")
    need(r["id"] == expected["run_id"] and r["head_sha"] == expected["source_commit"] and
         r["run_attempt"] == 1 and r["status"] == "completed" and
         r["conclusion"] == expected["conclusion"], "exact original run")
    need(j["id"] == expected["job_id"] and j["run_id"] == expected["run_id"] and
         j["status"] == "completed" and j["conclusion"] == expected["conclusion"], "exact original job")

def validate_saved(root, out, policy, object_required=True):
    r = policy["resume_native"]
    base = out / "native_resume"
    original = base / "original"
    archive = base / "original-diagnostics.zip"
    need(sha(archive) == r["transport"]["artifact_sha256"], "exact original transport ZIP")
    expected = set(r["files"]) | set(META)
    need(len(r["files"]) == 17, "exact seventeen original inputs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100, "unique bounded transport")
        need({x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete exact exported original member set")
        for name in expected:
            p = original / name
            need(p.is_file() and not p.is_symlink(), "original member present")
            info = z.getinfo(name)
            need(info.file_size <= 16 * 1048576, "bounded original member")
            with z.open(name) as stream:
                h = hashlib.sha256()
                for data in iter(lambda: stream.read(1048576), b""):
                    h.update(data)
            need(h.hexdigest() == sha(p) and info.file_size == p.stat().st_size,
                 "unchanged original member: " + name)
            if name in r["files"]:
                pin = r["files"][name]
                need(sha(p) == pin["sha256"] and p.stat().st_size == pin["bytes"],
                     "fixed original input identity: " + name)
    exported = read_json(original / "receipt.json")
    origin = r["original"]
    need(exported["status"] == "EXACT_FAILED_DIAGNOSTICS_EXTRACTED" and
         exported["source_commit"] == origin["source_commit"] and
         exported["run_id"] == origin["run_id"] and exported["job_id"] == origin["job_id"] and
         exported["artifact_id"] == origin["artifact_id"] and
         exported["artifact_sha256"] == origin["artifact_sha256"] and
         exported["artifact_bytes"] == origin["artifact_bytes"] and
         exported["Lean_invocations"] == 0 and exported["ledger_writes"] == 0 and
         exported["ref_updates"] == 0 and exported["new_acceptance_claimed"] is False,
         "exact read-only transport receipt")
    observed = {x["member"].removeprefix("bounded-isolated/"):
                {"bytes": x["bytes"], "sha256": x["sha256"]} for x in exported["members"]}
    need(len(exported["members"]) == 17 and observed == r["files"], "all original export identities")
    check_api(read_json(original / "artifact.original.json"), read_json(original / "run.original.json"),
              read_json(original / "job.original.json"), origin)
    for kind in ("original", "transport"):
        check_api(read_json(base / ("api-" + kind + "-artifact.json")),
                  read_json(base / ("api-" + kind + "-run.json")),
                  read_json(base / ("api-" + kind + "-job.json")), r[kind])
    need((original / "accepted_inputs.json").read_bytes() == (out / "accepted_inputs.json").read_bytes(),
         "identical complete 287-input map")
    target = read_json(original / r["target_receipt"])
    runtime = read_json(original / "runtime.json")
    old_policy = read_json(original / "policy.json")
    validate_native(target, runtime, old_policy, policy)
    local = read_json(original / "targets/00_AZeroSecondHold/execution.json")
    global_receipt = read_json(original / "execution.json")
    need(local["completed_targets"] == [MODULE] and local["targets"][MODULE] == target and
         local["actions"] == [target["build"], target["replay"], target["endpoint_audit"]],
         "original same-object native sequence")
    need(global_receipt["status"] == "FAILED_INCOMPLETE" and
         global_receipt["completed_targets"] == [] and
         local["full_type_audit"]["status"] == "failed" and
         local["full_type_audit"]["exit_code"] == 1 and
         local["full_type_audit"]["log_sha256"] ==
           r["files"]["targets/00_AZeroSecondHold/explicit-full-type-and-axiom-audit.log"]["sha256"],
         "retain missing full-type audit and failed overall status")
    for key, filename in PHASE_LOGS.items():
        need(sha(original / "targets/00_AZeroSecondHold" / filename) == target[key]["log_sha256"],
             "same native action log")
    need(sha(original / "targets/00_AZeroSecondHold/AuditTarget0.lean") ==
         target["audit_source_sha256"], "same imported audit source")
    b = policy["targets"][MODULE]
    source = out / "payload" / b["source"]
    need(source.is_file() and not source.is_symlink() and
         source.read_bytes() == (original / r["source_member"]).read_bytes() and
         sha(root / b["source_file"]) == sha(source) == r["source_sha256"], "same current source")
    if object_required:
        obj = out / "payload" / b["object"]
        need(obj.is_file() and not obj.is_symlink() and
             sha(obj) == r["object_sha256"], "same staged native object")
    check_audit_alpha(root, policy)
    return target

def validate_staged(root, out, policy):
    target = validate_saved(root, out, policy)
    status = read_json(out / "native_resume/receipt.json")
    need(status["status"] == "ORIGINAL_NATIVE_PHASES_STAGED_FULL_TYPE_AUDIT_PENDING" and
         status["source_commit"] == os.environ["GITHUB_SHA"] and
         status["policy_sha256"] == os.environ["PINS_SHA256"] and
         status["object_sha256"] == target["object_sha256"] and
         status["source_sha256"] == target["source_sha256"] and
         status["Lean_invocations"] == 0 and status["ledger_writes"] == 0,
         "current read-only native staging")
    return target

def fixed_inputs(out):
    base = out / "native_resume"
    return {p: sha(p) for p in base.rglob("*") if p.is_file()}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--policy", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    root, out = Path.cwd().resolve(), Path(args.out).resolve()
    policy_path = Path(args.policy).resolve()
    policy = read_json(policy_path)
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
         subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() ==
           os.environ["GITHUB_SHA"], "exact current workflow")
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root), "isolated original input root")
    need(sha(policy_path) == os.environ["PINS_SHA256"] == sha(out / "policy.json"), "frozen policy")
    need(read_json(out / "intake.json")["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
         "original dependency intake completed")
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_native.py"],
         "pinned native staging program")
    reader_path = root / READER
    need(sha(reader_path) == READER_SHA, "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_original_reader", reader_path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    base = out / "native_resume"
    need(not base.exists(), "fresh native receipt staging")
    base.mkdir()
    r = policy["resume_native"]
    api = "https://api.github.com/repos/" + policy["repository"]
    for kind in ("original", "transport"):
        cfg, got = r[kind], {}
        for label, path in (("artifact", "/actions/artifacts/" + str(cfg["artifact_id"])),
                            ("run", "/actions/runs/" + str(cfg["run_id"])),
                            ("job", "/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        check_api(got["artifact"], got["run"], got["job"], cfg)
    cfg = r["transport"]
    need(cfg["artifact_bytes"] <= 2 * 1048576, "small authenticated transport only")
    raw = reader.get(api + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and hashlib.sha256(raw).hexdigest() == cfg["artifact_sha256"],
         "complete authenticated transport bytes")
    archive = base / "original-diagnostics.zip"
    archive.write_bytes(raw)
    del raw
    original = base / "original"
    original.mkdir()
    expected = set(r["files"]) | set(META)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected, "exact transport members")
        for name in sorted(expected):
            need(not Path(name).is_absolute() and ".." not in Path(name).parts, "fixed relative member")
            info = z.getinfo(name)
            need(info.file_size <= 16 * 1048576, "bounded original input")
            dest = original / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(name) as src, dest.open("xb") as dst:
                total = 0
                for data in iter(lambda: src.read(1048576), b""):
                    total += len(data)
                    need(total <= info.file_size, "bounded original stream")
                    dst.write(data)
            need(total == info.file_size, "complete original stream")
    target = validate_saved(root, out, policy, object_required=False)
    obj = out / "payload" / policy["targets"][MODULE]["object"]
    need(not obj.exists() and not obj.is_symlink(), "never replace any native object")
    obj.parent.mkdir(parents=True, exist_ok=True)
    with (original / r["object_member"]).open("rb") as src, obj.open("xb") as dst:
        shutil.copyfileobj(src, dst, length=1048576)
    need(sha(obj) == r["object_sha256"], "exact original object copied")
    obj.chmod(0o444)
    status = {"status":"ORIGINAL_NATIVE_PHASES_STAGED_FULL_TYPE_AUDIT_PENDING",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "module":MODULE,"source_sha256":target["source_sha256"],
        "object_sha256":target["object_sha256"],"native_receipt_sha256":
            r["files"][r["target_receipt"]]["sha256"],
        "original_run":r["original"]["run_id"],"transport_run":r["transport"]["run_id"],
        "current_accepted_dependency_count":287,"native_phases_repeated":False,
        "full_expected_type_audit_required":True,"Lean_invocations":0,
        "ledger_writes":0,"traces_created":False,"mathematical_acceptance_claimed":False}
    (base / "receipt.json").write_text(json.dumps(status,indent=2,sort_keys=True)+"\n")
    validate_staged(root, out, policy)
    print(json.dumps(status,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
