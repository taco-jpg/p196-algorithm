#!/usr/bin/env python3
"""Stage the exact completed full-type audit for an already verified native leaf."""
import argparse, hashlib, importlib.util, json, os, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True

MODULE = "P196.Direct196Overflow.AZeroSecondHold"
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/bounded"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def load_pinned(root, rel, wanted, label):
    path = root / rel
    need(path.is_file() and not path.is_symlink() and sha(path) == wanted,
         "pinned helper: " + label)
    spec = importlib.util.spec_from_file_location(label, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_audit(local, full, runtime, old_policy, policy, native_target):
    r = policy["resume_complete"]
    b = policy["targets"][MODULE]
    old_native = policy["resume_native"]
    need(r["module"] == MODULE and policy["target_order"][0] == MODULE,
         "one exact completed first leaf")
    need(b["source_sha256"] == r["source_sha256"] == native_target["source_sha256"] and
         r["object_sha256"] == native_target["object_sha256"] and
         b["audit_sha256"] == r["audit_sha256"], "complete source/object/audit identity")
    need(local["status"] == "ISOLATED_ACCEPTANCE" and
         local["completed_targets"] == [MODULE] and local["targets"] == {} and
         local["actions"] == [], "original completed audit without repeated native actions")
    reference = {"module": MODULE, "source_sha256": r["source_sha256"],
        "object_sha256": r["object_sha256"], "original_run": old_native["original"]["run_id"],
        "receipt": "native_resume/original/" + old_native["target_receipt"],
        "receipt_sha256": old_native["files"][old_native["target_receipt"]]["sha256"],
        "three_native_phases_repeated": False}
    need(local["reused_native"] == reference and full["resumed_native"] == reference,
         "same original three-phase native receipt")
    need(full["source_commit"] == r["original"]["source_commit"] and
         str(full["run_id"]) == str(r["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == r["original_policy_sha256"] and
         full["status"] == "FAILED_INCOMPLETE" and
         full["active_target"] == policy["target_order"][1],
         "retain exact original later-leaf failure")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == [MODULE] and
         full["completed_full_type_audits"] == [MODULE] and
         full["reused_native_modules"] == [MODULE] and full["fresh_native_modules"] == [] and
         set(full["targets"]) == {MODULE}, "only one original completed leaf")
    need(full["accepted_inputs"] == 287 and
         full["accepted_provenance_counts"] == {
             "original_history_native_ledger": 218, "original_Gate12_official_report": 69} and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["old_compilation"] is False and full["old_replay"] is False,
         "same isolated acceptance contract")
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same authenticated compiler and checker")
    for key in ("utility_sha256", "original", "prior_acceptance", "runtime", "limits",
                "required_original_modules", "target_order", "resume_native"):
        need(old_policy[key] == policy[key], "same original proof environment: " + key)
    need(old_policy["targets"][MODULE] == b, "same completed full expected-type contract")
    action = local["full_type_audit"]
    need(action["name"] == "explicit-full-type-and-axiom-audit" and
         action["status"] == "passed" and action["exit_code"] == 0 and
         action["wall_timeout"] is False and action["LEAN_NUM_THREADS"] == "1" and
         action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1200 and
         action["address_space_limit_bytes"] == 8589934592 and len(action["cpu_affinity"]) == 1,
         "original bounded successful full-type audit")
    original_out = Path(action["cwd"]).parent.parent
    need(Path(action["cwd"]) == original_out / "payload/sources" and
         action["LEAN_PATH"] == str(original_out / "payload/lib") and
         action["log"] == str(original_out / r["audit_log"]) and
         action["command"] == [runtime["compiler"], "-j1", "-DwarningAsError=true",
             str(original_out / r["audit_source"])] and
         action["log_sha256"] == r["files"][r["audit_log"]]["sha256"],
         "exact original imported full-type audit command and log")
    leaf = full["targets"][MODULE]
    need(leaf == {"status": "ISOLATED_ACCEPTANCE", "source_sha256": r["source_sha256"],
        "object_sha256": r["object_sha256"], "endpoints": b["endpoints"],
        "axioms": native_target["axioms"], "full_type_audit_sha256": r["audit_sha256"],
        "native_verification": "original_three_phases_reused",
        "receipt": r["local_receipt"],
        "receipt_sha256": r["files"][r["local_receipt"]]["sha256"]},
        "exact completed leaf receipt and endpoint binding")
    return leaf

def validate_saved(root, out, policy):
    r = policy["resume_complete"]
    native_rel = CONTROL + "/resume_native.py"
    native = load_pinned(root, native_rel, policy["program_sha256"][native_rel],
                         "unchanged_original_native_resume")
    native_target = native.validate_staged(root, out, policy)
    base = out / "complete_resume"
    original = base / "original"
    archive = base / "original-diagnostics.zip"
    need(sha(archive) == r["transport"]["artifact_sha256"] and
         archive.stat().st_size == r["transport"]["artifact_bytes"], "exact full-audit transport ZIP")
    expected = set(r["files"]) | set(META)
    need(len(r["files"]) == 14, "exact fourteen original text inputs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete unique original audit member set")
        for name in expected:
            path = original / name
            need(path.is_file() and not path.is_symlink(), "original audit member present")
            info = z.getinfo(name)
            need(info.file_size <= 1048576, "bounded original audit text")
            with z.open(name) as stream:
                h = hashlib.sha256()
                for block in iter(lambda: stream.read(1048576), b""):
                    h.update(block)
            need(info.file_size == path.stat().st_size and h.hexdigest() == sha(path),
                 "unchanged original audit member: " + name)
            if name in r["files"]:
                pin = r["files"][name]
                need(path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"],
                     "fixed original audit bytes: " + name)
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
         "exact read-only completed-audit transport receipt")
    observed = {x["member"].removeprefix("bounded-isolated/"):
        {"bytes": x["bytes"], "sha256": x["sha256"]} for x in exported["members"]}
    need(len(exported["members"]) == 14 and observed == r["files"],
         "all fourteen original audit identities")
    native.check_api(read_json(original / "artifact.original.json"),
        read_json(original / "run.original.json"), read_json(original / "job.original.json"), origin)
    for kind in ("original", "transport"):
        native.check_api(read_json(base / ("api-" + kind + "-artifact.json")),
            read_json(base / ("api-" + kind + "-run.json")),
            read_json(base / ("api-" + kind + "-job.json")), r[kind])
    need((original / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same complete 287 accepted inputs")
    need(sha(original / "policy.json") == r["original_policy_sha256"],
         "exact original completed-audit policy")
    leaf = validate_audit(read_json(original / r["local_receipt"]),
        read_json(original / r["global_receipt"]), read_json(original / "runtime.json"),
        read_json(original / "policy.json"), policy, native_target)
    b = policy["targets"][MODULE]
    current_audit = out / "audits/AZeroSecondHold.lean"
    need(current_audit.is_file() and not current_audit.is_symlink() and
         current_audit.read_bytes() == (original / r["audit_source"]).read_bytes() and
         sha(root / b["audit_file"]) == sha(current_audit) == r["audit_sha256"],
         "exact same complete expected-type audit source")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_complete_audit_parser")
    observed_axioms = utility.audit_axioms((original / r["audit_log"]).read_text(), b["endpoints"])
    need(observed_axioms == native_target["axioms"] == leaf["axioms"],
         "same original imported full-type axiom map")
    return leaf

def validate_staged(root, out, policy):
    leaf = validate_saved(root, out, policy)
    r = policy["resume_complete"]
    record = read_json(out / "complete_resume/receipt.json")
    need(record["status"] == "ORIGINAL_COMPLETE_LEAF_STAGED_NO_LEAN" and
         record["source_commit"] == os.environ["GITHUB_SHA"] and
         record["policy_sha256"] == os.environ["PINS_SHA256"] and
         record["module"] == MODULE and record["source_sha256"] == leaf["source_sha256"] and
         record["object_sha256"] == leaf["object_sha256"] and
         record["audit_sha256"] == r["audit_sha256"] and
         record["original_completed_receipt_sha256"] == r["files"][r["local_receipt"]]["sha256"] and
         record["Lean_invocations"] == 0 and record["ledger_writes"] == 0 and
         record["native_phases_repeated"] is False and record["full_type_audit_repeated"] is False,
         "current read-only complete-leaf staging")
    return leaf

def fixed_inputs(out):
    return {p: sha(p) for p in (out / "complete_resume").rglob("*") if p.is_file()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--policy", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    root, out = Path.cwd().resolve(), Path(args.out).resolve()
    policy_path = Path(args.policy).resolve()
    policy = read_json(policy_path)
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
         subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() ==
             os.environ["GITHUB_SHA"], "exact current workflow")
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root), "isolated completed-audit input root")
    need(sha(policy_path) == os.environ["PINS_SHA256"] == sha(out / "policy.json"),
         "frozen current policy")
    need(read_json(out / "intake.json")["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
         "original dependency intake completed")
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_complete.py"],
         "pinned complete-leaf staging program")
    native_rel = CONTROL + "/resume_native.py"
    native = load_pinned(root, native_rel, policy["program_sha256"][native_rel],
                         "unchanged_native_before_complete_resume")
    native.validate_staged(root, out, policy)
    reader = load_pinned(root, READER, READER_SHA, "unchanged_complete_resume_reader")
    base = out / "complete_resume"
    need(not base.exists(), "fresh completed-audit staging")
    base.mkdir()
    r = policy["resume_complete"]
    api = "https://api.github.com/repos/" + policy["repository"]
    for kind in ("original", "transport"):
        cfg, got = r[kind], {}
        for label, path in (("artifact", "/actions/artifacts/" + str(cfg["artifact_id"])),
                           ("run", "/actions/runs/" + str(cfg["run_id"])),
                           ("job", "/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        native.check_api(got["artifact"], got["run"], got["job"], cfg)
    cfg = r["transport"]
    need(cfg["artifact_bytes"] <= 1048576, "small completed-audit transport only")
    raw = reader.get(api + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and hashlib.sha256(raw).hexdigest() ==
         cfg["artifact_sha256"], "authenticated complete original audit transport")
    archive = base / "original-diagnostics.zip"
    archive.write_bytes(raw)
    del raw
    original = base / "original"
    original.mkdir()
    expected = set(r["files"]) | set(META)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "exact original text transport members")
        for name in sorted(expected):
            need(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 "fixed relative original member")
            info = z.getinfo(name)
            need(info.file_size <= 1048576, "bounded original text")
            dest = original / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(name) as source, dest.open("xb") as target:
                total = 0
                for block in iter(lambda: source.read(1048576), b""):
                    total += len(block)
                    need(total <= info.file_size, "bounded original text stream")
                    target.write(block)
            need(total == info.file_size, "complete original text stream")
    leaf = validate_saved(root, out, policy)
    record = {"status": "ORIGINAL_COMPLETE_LEAF_STAGED_NO_LEAN",
        "source_commit": os.environ["GITHUB_SHA"], "policy_sha256": os.environ["PINS_SHA256"],
        "module": MODULE, "source_sha256": leaf["source_sha256"],
        "object_sha256": leaf["object_sha256"], "audit_sha256": r["audit_sha256"],
        "original_completed_receipt_sha256": r["files"][r["local_receipt"]]["sha256"],
        "original_audit_run": r["original"]["run_id"], "transport_run": r["transport"]["run_id"],
        "original_whole_gate_status": "FAILED_INCOMPLETE", "current_accepted_dependency_count": 287,
        "native_phases_repeated": False, "full_type_audit_repeated": False,
        "Lean_invocations": 0, "ledger_writes": 0, "traces_created": False,
        "new_mathematical_acceptance_claimed": False}
    (base / "receipt.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    validate_staged(root, out, policy)
    print(json.dumps(record, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
