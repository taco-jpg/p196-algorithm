#!/usr/bin/env python3
"""Preserve three original NineRun phases pending full-type audit; never run Lean."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "2c499e6393007eacdb17b5973cb27f5688faf7b3"
RUN = 51879167300
JOB = 160394228876
ARTIFACT = 17885077143
NAME = "direct196-post36-stage1-isolated-51879167300-1"
SIZE = 460053459
ZIP_SHA = "73e2a48ebfca6b3af632b18e5c25ef9d6a5720e9533f97585b9d28118380b433"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post36-stage1-isolated/"
MEMBERS = (
    "targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_post17/original_pins.json",
    "parsed_imports.json",
    "completed36/staging_receipt.json",
    "full_high_original/receipt.json",
    "complete_resume/receipt.json",
    "targets/04_AZeroZeroOneNineRun/execution.json",
    "targets/04_AZeroZeroOneNineRun/target-0.json",
    "targets/04_AZeroZeroOneNineRun/strict-build-0.log",
    "targets/04_AZeroZeroOneNineRun/official-same-object-replay-0.log",
    "targets/04_AZeroZeroOneNineRun/audit-imported-endpoints-0.log",
    "targets/04_AZeroZeroOneNineRun/AuditTarget0.lean",
    "audits/AZeroZeroOneNineRun.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean",
)
AUDIT_SHA = "32721dc224dd19e8cf61fd51413af0f3b496e4d27ed9bc1bfb7c20c1b07c3476"

MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
NODE = "targets/04_AZeroZeroOneNineRun/"
SOURCE_MEMBER = "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean"
FULL_AUDIT_MEMBER = "audits/AZeroZeroOneNineRun.lean"
POLICY_SHA = "135559b2e47ceb9b7158c69641afc94d108aba872f80c41d72aa1e446e6c56a2"
SOURCE_SHA = "c51b80295b95af3e82c64bb875c23e3bf242040fa0f6eb23112846b609ba119d"
FULL_AUDIT_SHA = "aab0a2d3d096e50276770848a1d27d02824b10509828f40319a46bdd761a32a9"
REUSED = json.loads("[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\"]")
PASSED_ACTIONS = json.loads("[{\"name\":\"strict-build-0\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":2.8749015430000213,\"cpu_user_seconds\":2.794989,\"cpu_system_seconds\":0.06,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/strict-build-0.log\",\"log_sha256\":\"616e6671b856274460099239be4f9d0cb4e364a23b46105b4cd4b0eb9abb10fb\",\"status\":\"passed\"},{\"name\":\"official-same-object-replay-0\",\"command\":[\"/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":1.3206052600000078,\"cpu_user_seconds\":1.1849359999999995,\"cpu_system_seconds\":0.12199399999999999,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/official-same-object-replay-0.log\",\"log_sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"status\":\"passed\"},{\"name\":\"audit-imported-endpoints-0\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/AuditTarget0.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":0.3683241580000072,\"cpu_user_seconds\":0.26525599999999994,\"cpu_system_seconds\":0.05104900000000001,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/audit-imported-endpoints-0.log\",\"log_sha256\":\"616e6671b856274460099239be4f9d0cb4e364a23b46105b4cd4b0eb9abb10fb\",\"status\":\"passed\"}]")
FAILED_ACTION = json.loads("{\"name\":\"explicit-full-type-and-axiom-audit\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"/home/runner/work/_temp/post36-stage1-isolated/audits/AZeroZeroOneNineRun.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":1,\"wall_timeout\":false,\"seconds\":0.518451051999989,\"cpu_user_seconds\":0.422663,\"cpu_system_seconds\":0.047961000000000004,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log\",\"log_sha256\":\"32721dc224dd19e8cf61fd51413af0f3b496e4d27ed9bc1bfb7c20c1b07c3476\",\"status\":\"failed\"}")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def authenticate_partial_records(out):
    read = lambda name: json.loads((out / name).read_bytes())
    policy, full = read("policy.json"), read("execution.json")
    local, native = read(NODE + "execution.json"), read(NODE + "target-0.json")
    accepted = read("accepted_inputs.json")
    staging = read("complete_resume/receipt.json")
    need(sha((out / "policy.json").read_bytes()) == POLICY_SHA and
         sha((out / SOURCE_MEMBER).read_bytes()) == SOURCE_SHA and
         sha((out / FULL_AUDIT_MEMBER).read_bytes()) == FULL_AUDIT_SHA,
         "exact original current policy, compiled source and failed full audit")
    need(full["source_commit"] == SOURCE and str(full["run_id"]) == str(RUN) and
         full["run_attempt"] == 1 and full["policy_sha256"] == POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and full["active_target"] == MODULE,
         "exact original incomplete run")
    need(full["completed_targets"] == REUSED and
         full["completed_full_type_audits"] == REUSED and
         full["reused_native_modules"] == REUSED and full["fresh_native_modules"] == [] and
         set(full["targets"]) == set(REUSED) and
         full["original_completed_actions_reused"] == 16 and
         full["original_actions_repeated"] == 0 and
         full["canonical_full_gate_pass"] is False,
         "four originals only; no fifth complete contract")
    need(staging["modules"] == REUSED and staging["original_completed_actions"] == 16 and
         staging["current_accepted_dependency_count"] == 323 and
         staging["Lean_invocations"] == 0 and
         staging["native_phases_repeated"] is False and
         staging["full_type_audits_repeated"] is False,
         "original four remain reuse-only")
    need(local["completed_targets"] == [MODULE] and set(local["targets"]) == {MODULE} and
         local["targets"][MODULE] == native and local["actions"] == PASSED_ACTIONS and
         local["full_type_audit"] == FAILED_ACTION,
         "exact three original action records and failed fourth action")
    need(native["status"] == "passed" and native["stage"] == "complete" and
         native["module"] == MODULE and native["source_sha256"] == SOURCE_SHA and
         native["endpoints"] == policy["targets"][MODULE]["endpoints"] and
         native["build"] == PASSED_ACTIONS[0] and native["replay"] == PASSED_ACTIONS[1] and
         native["endpoint_audit"] == PASSED_ACTIONS[2],
         "original three-phase target receipt; not a full-type contract")
    need(all(native[key] is True for key in (
         "object_unchanged_after_replay", "source_unchanged", "object_unchanged",
         "strict_object_and_replayed_object_identical")),
         "same original compiled and replayed object")
    need(type(accepted) is dict and len(accepted) == 323 and
         full["accepted_inputs"] == 323 and
         native["completed_predecessors"] == [] and native["predecessor_objects"] == {},
         "original shared input context and unchanged one-target utility schema")
    for action in PASSED_ACTIONS:
        need(action["status"] == "passed" and action["exit_code"] == 0 and
             sha((out / (NODE + action["name"] + ".log")).read_bytes()) ==
             action["log_sha256"], "exact successful original phase log")
    need(FAILED_ACTION["status"] == "failed" and FAILED_ACTION["exit_code"] == 1 and
         FAILED_ACTION["log_sha256"] == AUDIT_SHA and
         sha((out / (NODE + "AuditTarget0.lean")).read_bytes()) ==
         native["audit_source_sha256"], "failed final audit and original generated probe")
    wanted = native["object_sha256"]
    need(type(wanted) is str and len(wanted) == 64 and
         all(c in "0123456789abcdef" for c in wanted), "original partial object hash")
    return wanted

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-suffix-outputs5-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate4-partial-outputs"
    need(not out.exists(), "fresh bounded output")
    out.mkdir()
    api = "https://api.github.com/repos/" + REPO
    meta = {}
    for label, endpoint in (("artifact", "/actions/artifacts/" + str(ARTIFACT)),
                            ("run", "/actions/runs/" + str(RUN)),
                            ("job", "/actions/jobs/" + str(JOB))):
        raw = reader.get(api + endpoint)
        (out / (label + ".original.json")).write_bytes(raw)
        meta[label] = json.loads(raw)
    a, r, j = meta["artifact"], meta["run"], meta["job"]
    need(a["id"] == ARTIFACT and a["name"] == NAME and a["size_in_bytes"] == SIZE
         and a["digest"] == "sha256:" + ZIP_SHA and not a["expired"]
         and a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == SOURCE,
         "exact completed artifact")
    need(r["id"] == RUN and r["head_sha"] == SOURCE and r["run_attempt"] == 1
         and r["status"] == "completed" and r["conclusion"] == "failure",
         "exact completed run")
    need(j["id"] == JOB and j["run_id"] == RUN and j["status"] == "completed"
         and j["conclusion"] == "failure", "exact completed job")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate4-original-failed.zip"
    need(not archive.exists(), "fresh original archive copy")
    archive.write_bytes(raw)
    del raw
    records = []
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) <= 10000 and len(names) == len(set(names)), "bounded unique ZIP paths")
        for member in MEMBERS:
            full = PREFIX + member
            need(z.getinfo(full).file_size <= 1048576, "bounded original diagnostic")
            data = z.read(full)
            if member == MEMBERS[0]:
                need(sha(data) == AUDIT_SHA, "original failed full-type audit log identity")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            record = {"member": full, "bytes": len(data), "sha256": sha(data)}
            records.append(record)
            print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(record, sort_keys=True), flush=True)
            print(data.decode("utf-8"), end="", flush=True)
            if not data.endswith(b"\n"):
                print(flush=True)
            print("END_ORIGINAL_DIAGNOSTIC " + full, flush=True)
        partial_object_sha = authenticate_partial_records(out)
        for member in BINARY_MEMBERS:
            full = PREFIX + member
            info = z.getinfo(full)
            need(0 < info.file_size <= 16 * 1048576, "bounded exact original binary input")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            total = 0
            with z.open(full) as source, dest.open("xb") as target:
                while True:
                    data = source.read(1048576)
                    if not data:
                        break
                    total += len(data)
                    need(total <= info.file_size, "declared input size")
                    h.update(data)
                    target.write(data)
            need(total == info.file_size and h.hexdigest() == partial_object_sha,
                 "complete same original three-phase object; full audit still pending")
            record = {"member": full, "bytes": total, "sha256": h.hexdigest()}
            records.append(record)
            print("ORIGINAL_BINARY_INPUT " + json.dumps(record, sort_keys=True), flush=True)
    receipt = {"status": "EXACT_FAILED_FULL_AUDIT_PARTIAL_PHASE_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False,
        "partial_module": MODULE, "original_successful_phases": 3,
        "original_failed_phase": "explicit-full-type-and-axiom-audit",
        "partial_object_sha256": partial_object_sha,
        "full_type_contract_complete": False, "original_complete_contracts": 4,
        "original_complete_actions": 16, "successful_actions_repeated": 0}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
