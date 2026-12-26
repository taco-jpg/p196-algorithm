#!/usr/bin/env python3
"""Preserve the completed mixed-origin NineRun contract; never run Lean or repeat actions."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "74cabcf990c25eba3d11651a9f1841b42a0c9ffb"
RUN = 51882875562
JOB = 160406135996
ARTIFACT = 17885589010
NAME = "direct196-post36-stage1-isolated-51882875562-1"
SIZE = 461102989
ZIP_SHA = "1753b53c10005ddf1d874f7572e961004861b6ee1baae8c675bdf0f07875e2d3"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post36-stage1-isolated/"
MEMBERS = (
    "targets/05_AZeroFourteenNineForced/strict-build-0.log",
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
    "partial_resume/receipt.json",
    "targets/04_AZeroZeroOneNineRun/execution.json",
    "targets/04_AZeroZeroOneNineRun/target-0.json",
    "targets/04_AZeroZeroOneNineRun/strict-build-0.log",
    "targets/04_AZeroZeroOneNineRun/official-same-object-replay-0.log",
    "targets/04_AZeroZeroOneNineRun/audit-imported-endpoints-0.log",
    "targets/04_AZeroZeroOneNineRun/AuditTarget0.lean",
    "targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroZeroOneNineRun.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean",
    "targets/05_AZeroFourteenNineForced/execution.json",
    "audits/AZeroFourteenNineForced.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFourteenNineForced.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean",
    "complete_resume/original-outputs.zip",
    "partial_resume/original-outputs.zip",
)
AUDIT_SHA = "0ef8aef65571fc5511d9ca6f67d4ae762cada085eeb95dbdab61cad2b788aed6"

MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
NODE = "targets/04_AZeroZeroOneNineRun/"
SOURCE_MEMBER = "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean"
FULL_AUDIT_MEMBER = "audits/AZeroZeroOneNineRun.lean"
POLICY_SHA = "6feb7361e6ee3e53ffea2508bf03cf55e66d85c9dbbfeb8b5ff246f46b30a870"
SOURCE_SHA = "c51b80295b95af3e82c64bb875c23e3bf242040fa0f6eb23112846b609ba119d"
FULL_AUDIT_SHA = "9eb3ced4ef2f6cf232f293c59245d0f535fd532e89aacf9995b2a8e54a4884ee"
REUSED = json.loads("[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\"]")
PASSED_ACTIONS = json.loads("[{\"name\":\"strict-build-0\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":2.8749015430000213,\"cpu_user_seconds\":2.794989,\"cpu_system_seconds\":0.06,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/strict-build-0.log\",\"log_sha256\":\"616e6671b856274460099239be4f9d0cb4e364a23b46105b4cd4b0eb9abb10fb\",\"status\":\"passed\"},{\"name\":\"official-same-object-replay-0\",\"command\":[\"/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":1.3206052600000078,\"cpu_user_seconds\":1.1849359999999995,\"cpu_system_seconds\":0.12199399999999999,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/official-same-object-replay-0.log\",\"log_sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"status\":\"passed\"},{\"name\":\"audit-imported-endpoints-0\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/AuditTarget0.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":0.3683241580000072,\"cpu_user_seconds\":0.26525599999999994,\"cpu_system_seconds\":0.05104900000000001,\"max_child_rss_so_far_kib\":500084,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/audit-imported-endpoints-0.log\",\"log_sha256\":\"616e6671b856274460099239be4f9d0cb4e364a23b46105b4cd4b0eb9abb10fb\",\"status\":\"passed\"}]")
FULL_ACTION = json.loads("{\"name\":\"explicit-full-type-and-axiom-audit\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"/home/runner/work/_temp/post36-stage1-isolated/audits/AZeroZeroOneNineRun.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"wall_timeout\":false,\"seconds\":0.5689706180000087,\"cpu_user_seconds\":0.47414399999999995,\"cpu_system_seconds\":0.059017999999999994,\"max_child_rss_so_far_kib\":441748,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log\",\"log_sha256\":\"616e6671b856274460099239be4f9d0cb4e364a23b46105b4cd4b0eb9abb10fb\",\"status\":\"passed\"}")
FAILED_ACTION = json.loads("{\"name\":\"strict-build-0\",\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib/P196/Direct196Overflow/AZeroFourteenNineForced.olean\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources/P196/Direct196Overflow/AZeroFourteenNineForced.lean\"],\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":1,\"wall_timeout\":false,\"seconds\":19.454813755999993,\"cpu_user_seconds\":19.279016000000002,\"cpu_system_seconds\":0.129986,\"max_child_rss_so_far_kib\":928708,\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"wall_limit_seconds\":1200,\"address_space_limit_bytes\":8589934592,\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/05_AZeroFourteenNineForced/strict-build-0.log\",\"log_sha256\":\"0ef8aef65571fc5511d9ca6f67d4ae762cada085eeb95dbdab61cad2b788aed6\",\"status\":\"failed\"}")
BINARY_PINS = json.loads("{\"payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean\":{\"bytes\":1189752,\"sha256\":\"9aa30ad33d334e20b18f0474f51524c12eb839f49fde21dc6133ef5ec66017b9\"},\"complete_resume/original-outputs.zip\":{\"bytes\":687273,\"sha256\":\"e0b677af8ede73afcb2a80c5ab579c06afb914147a0ed74add0feab7478ca10c\"},\"partial_resume/original-outputs.zip\":{\"bytes\":520019,\"sha256\":\"0268ce700bff1ba5cf314a3d45a5db86a841c99e14cdd8b94b1bc318c11b67b4\"}}")
COMPLETE_STAGING = json.loads("{\"Lean_invocations\":0,\"bindings\":{\"P196.Direct196Overflow.AZeroZeroOneFullExit\":{\"audit_sha256\":\"e07c56a880f57bdeb0e612cf3cd1acdf6df84c052357c95d54468ffa19cfe879\",\"object_sha256\":\"a3ec0499c83210a71ece5d9d877947a1143e0910187aeb9738056f68ce6d3867\",\"original_receipt_sha256\":\"53318ceafa8175551f71be857a6382f470ca24368d54e87628dfc0cb5611a2c8\",\"source_sha256\":\"6d4c69c386d2821811c0ff70317305f7292e0e545a813fe5474fbe404ad02e1d\"},\"P196.Direct196Overflow.AZeroZeroOneNineBalance\":{\"audit_sha256\":\"4554a8658fd91198b50e52169f9bb62e98faa4e1001b6e5a272b2004898440f3\",\"object_sha256\":\"96971f1cd55e5555e17a066da9dc6f36b0251ab04f200eb1f6b7ff66e129fc08\",\"original_receipt_sha256\":\"5e19a9dfe1d68ceebec547a82be221ce578026e37206c9b1c7ad9e6ba1438449\",\"source_sha256\":\"63050d4ad9fe9fc0e73bb788e037d1afe4435852e693d1ae8acf5e1da3d2c260\"},\"P196.Direct196Overflow.AZeroZeroOneNineExit\":{\"audit_sha256\":\"d6fb0eec7290729314118259170a31482cec1b52494d1866fe645f73484a5046\",\"object_sha256\":\"3aa89fb0759d7126e4b0f8a6dd0deac0ad16f93638dc17fb985a20c748be4e13\",\"original_receipt_sha256\":\"8c257876ee1ee43e7a5973491c8d121442303920e46984fbb5dfaa70cde16680\",\"source_sha256\":\"f4112b2a68a2a330fc6d9a3b6a17b87704908617ecb1db4288fd77581d0972ca\"},\"P196.Direct196Overflow.AZeroZeroOneNineTail\":{\"audit_sha256\":\"298d42c357badb64e5f349d544cae7fa76d4747622a96c76acc393d981b93bcc\",\"object_sha256\":\"696b50d4cf444740d152fc33cd4c26dcd341048947601a7390c8bc535851ed5b\",\"original_receipt_sha256\":\"969890979380c118eabaffdc71b6fcf5cbaaac9734fd60b425fd95bda49eb077\",\"source_sha256\":\"7b6bfd9e38b3be77b922683059e23c188972b42ed3ae6c67dd99b417e926f4a7\"}},\"current_accepted_dependency_count\":323,\"full_type_audits_repeated\":false,\"ledger_writes\":0,\"modules\":[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\"],\"native_phases_repeated\":false,\"new_mathematical_acceptance_claimed\":false,\"original_completed_actions\":16,\"original_run\":51875073175,\"original_whole_gate_status\":\"FAILED_INCOMPLETE\",\"policy_sha256\":\"6feb7361e6ee3e53ffea2508bf03cf55e66d85c9dbbfeb8b5ff246f46b30a870\",\"source_commit\":\"74cabcf990c25eba3d11651a9f1841b42a0c9ffb\",\"status\":\"ORIGINAL_COMPLETE_TARGETS_STAGED_NO_LEAN\",\"traces_created\":false,\"transport_run\":51876709824}")
PARTIAL_STAGING = json.loads("{\"Lean_invocations\":0,\"full_type_contract_complete\":false,\"ledger_writes\":0,\"module\":\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"new_mathematical_acceptance_claimed\":false,\"object_sha256\":\"9aa30ad33d334e20b18f0474f51524c12eb839f49fde21dc6133ef5ec66017b9\",\"original_complete_actions\":16,\"original_complete_contracts\":4,\"original_full_type_audit_sha256\":\"aab0a2d3d096e50276770848a1d27d02824b10509828f40319a46bdd761a32a9\",\"original_local_receipt_sha256\":\"f3b3a868c9c8d563f8f2c8e1dc68ece59eda66018b4e3876d4ef4019fd947f8c\",\"original_run\":51879167300,\"original_successful_actions\":3,\"original_target_receipt_sha256\":\"26b6ba762ccfed3b57d79c0f6257cb897dabfd0caf460e61cff0e121bcf208d2\",\"original_whole_gate_status\":\"FAILED_INCOMPLETE\",\"policy_sha256\":\"6feb7361e6ee3e53ffea2508bf03cf55e66d85c9dbbfeb8b5ff246f46b30a870\",\"selected_full_type_audit_sha256\":\"9eb3ced4ef2f6cf232f293c59245d0f535fd532e89aacf9995b2a8e54a4884ee\",\"source_commit\":\"74cabcf990c25eba3d11651a9f1841b42a0c9ffb\",\"source_sha256\":\"c51b80295b95af3e82c64bb875c23e3bf242040fa0f6eb23112846b609ba119d\",\"status\":\"ORIGINAL_THREE_PHASES_STAGED_FULL_AUDIT_PENDING_NO_LEAN\",\"successful_actions_repeated\":0,\"traces_created\":false,\"transport_run\":51881124015}")
FAILED_MODULE = "P196.Direct196Overflow.AZeroFourteenNineForced"
FAILED_SOURCE_SHA = "c35b018565fea32aabb4d3db9204e75b9eb2cea1a69021e76e97704c254480e6"
FAILED_AUDIT_SHA = "fa8c804759a437e8edbb88b62e463c8f2c0e49ff66504d64bde187b52f58f390"
ACCEPTED_SHA = "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def authenticate_completed_records(out):
    read = lambda name: json.loads((out / name).read_bytes())
    policy, full = read("policy.json"), read("execution.json")
    local, native = read(NODE + "execution.json"), read(NODE + "target-0.json")
    accepted = read("accepted_inputs.json")
    r = policy["resume_nine_run_partial"]
    binding, pin = policy["targets"][MODULE], r["target"]
    need(sha((out / "policy.json").read_bytes()) == POLICY_SHA and
         sha((out / SOURCE_MEMBER).read_bytes()) == SOURCE_SHA and
         sha((out / FULL_AUDIT_MEMBER).read_bytes()) == FULL_AUDIT_SHA and
         sha((out / "accepted_inputs.json").read_bytes()) == ACCEPTED_SHA,
         "exact current policy, compiled original source, repaired full audit and inputs")
    need(full["source_commit"] == SOURCE and str(full["run_id"]) == str(RUN) and
         full["run_attempt"] == 1 and full["policy_sha256"] == POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and full["active_target"] == FAILED_MODULE,
         "exact original incomplete run after one new full audit")
    need(full["completed_targets"] == REUSED + [MODULE] and
         full["completed_full_type_audits"] == REUSED + [MODULE] and
         full["reused_native_modules"] == REUSED and full["fresh_native_modules"] == [] and
         full["reused_partial_native_modules"] == [MODULE] and
         full["partial_full_audit_completed_modules"] == [MODULE] and
         set(full["targets"]) == set(REUSED + [MODULE]) and
         full["original_completed_actions_reused"] == 16 and
         full["original_partial_actions_reused"] == 3 and
         full["original_actions_repeated"] == 0 and full["canonical_full_gate_pass"] is False,
         "four complete originals plus mixed-origin NineRun; no repeated successful action")
    need(read("complete_resume/receipt.json") == COMPLETE_STAGING and
         read("partial_resume/receipt.json") == PARTIAL_STAGING,
         "exact original four and partial staging stdout receipts")
    origin = {"source_commit":r["original"]["source_commit"],
        "run_id":r["original"]["run_id"], "job_id":r["original"]["job_id"],
        "target_receipt_sha256":r["files"][NODE + "target-0.json"]["sha256"],
        "successful_original_actions_reused":3, "successful_actions_repeated":0,
        "original_full_type_audit_passed":False}
    need(local["status"] == "ISOLATED_ACCEPTANCE" and
         local["completed_targets"] == [MODULE] and local["targets"] == {MODULE:native} and
         local["actions"] == PASSED_ACTIONS and local["full_type_audit"] == FULL_ACTION and
         local["partial_phase_origin"] == origin,
         "exact three old phases and one new complete-type audit")
    need(full["reused_partial_phase_origin"] == {
        "source_commit":origin["source_commit"], "run_id":origin["run_id"],
        "job_id":origin["job_id"], "target_receipt_sha256":origin["target_receipt_sha256"],
        "original_successful_actions":3, "original_full_type_audit_passed":False},
         "exact separate phase-origin record")
    for filename in ("target-0.json", "AuditTarget0.lean", "strict-build-0.log",
                     "official-same-object-replay-0.log", "audit-imported-endpoints-0.log"):
        need(sha((out / (NODE + filename)).read_bytes()) ==
             r["files"][NODE + filename]["sha256"], "byte-identical original phase file")
    need(native["status"] == "passed" and native["stage"] == "complete" and
         native["module"] == MODULE and native["source_sha256"] == SOURCE_SHA and
         native["object_sha256"] == pin["object_sha256"] == BINARY_PINS[BINARY_MEMBERS[0]]["sha256"] and
         native["endpoints"] == binding["endpoints"] and
         native["build"] == PASSED_ACTIONS[0] and native["replay"] == PASSED_ACTIONS[1] and
         native["endpoint_audit"] == PASSED_ACTIONS[2] and
         native["axioms"] == native["build_axioms"] == pin["expected_axioms"],
         "original target receipt, same object and standard axiom map")
    need(all(native[key] is True for key in (
         "object_unchanged_after_replay", "source_unchanged", "object_unchanged",
         "strict_object_and_replayed_object_identical")),
         "same original compiled and replayed object")
    need(type(accepted) is dict and len(accepted) == 323 and full["accepted_inputs"] == 323 and
         native["completed_predecessors"] == [] and native["predecessor_objects"] == {},
         "unchanged original input context and one-target utility schema")
    for action in PASSED_ACTIONS + [FULL_ACTION]:
        need(action["status"] == "passed" and action["exit_code"] == 0 and
             sha((out / (NODE + action["name"] + ".log")).read_bytes()) ==
             action["log_sha256"], "exact successful action log")
    need(sha((out / (NODE + "AuditTarget0.lean")).read_bytes()) ==
         native["audit_source_sha256"], "unchanged generated endpoint probe")
    leaf = {"status":"ISOLATED_ACCEPTANCE",
        "verification_role":binding["verification_role"],
        "new_mathematical_credit":bool(binding["new_endpoints"]),
        "new_module_name":MODULE in policy["new_mathematical_modules"],
        "new_endpoints":binding["new_endpoints"], "retained_endpoints":binding["retained_endpoints"],
        "source_sha256":SOURCE_SHA, "object_sha256":native["object_sha256"],
        "endpoints":binding["endpoints"], "axioms":native["axioms"],
        "full_type_audit_sha256":FULL_AUDIT_SHA, "receipt":NODE + "execution.json",
        "receipt_sha256":sha((out / (NODE + "execution.json")).read_bytes()),
        "reused_partial_phase_origin":origin}
    need(full["targets"][MODULE] == leaf, "complete mixed-origin contract leaf")
    need(sha((out / "payload/sources/P196/Direct196Overflow/AZeroFourteenNineForced.lean").read_bytes()) ==
         FAILED_SOURCE_SHA and sha((out / "audits/AZeroFourteenNineForced.lean").read_bytes()) ==
         FAILED_AUDIT_SHA and FAILED_ACTION["status"] == "failed" and
         FAILED_ACTION["exit_code"] == 1 and FAILED_ACTION["log_sha256"] == AUDIT_SHA,
         "failed next source and audit retained; no failed object selected")
    need(set(BINARY_PINS) == set(BINARY_MEMBERS) and
         BINARY_PINS["complete_resume/original-outputs.zip"] == {
             "bytes":policy["resume_four"]["transport"]["artifact_bytes"],
             "sha256":policy["resume_four"]["transport"]["artifact_sha256"]} and
         BINARY_PINS["partial_resume/original-outputs.zip"] == {
             "bytes":r["transport"]["artifact_bytes"], "sha256":r["transport"]["artifact_sha256"]},
         "two exact prior carriers retained without re-extraction")
    return BINARY_PINS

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
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate5-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate5-original-failed.zip"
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
                need(sha(data) == AUDIT_SHA, "original failed next-target strict log identity")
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
        binary_pins = authenticate_completed_records(out)
        for member in BINARY_MEMBERS:
            full = PREFIX + member
            info = z.getinfo(full)
            need(0 < info.file_size <= 16 * 1048576 and
                 info.file_size == binary_pins[member]["bytes"], "bounded exact original binary input")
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
            need(total == info.file_size and h.hexdigest() == binary_pins[member]["sha256"],
                 "complete original same object or exact prior carrier")
            record = {"member": full, "bytes": total, "sha256": h.hexdigest()}
            records.append(record)
            print("ORIGINAL_BINARY_INPUT " + json.dumps(record, sort_keys=True), flush=True)
    receipt = {"status": "EXACT_FAILED_RUN_MIXED_ORIGIN_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False,
        "completed_mixed_origin_module": MODULE, "original_successful_phases_reused": 3,
        "original_phase_run": 51879167300, "original_full_type_audit_run": RUN,
        "same_original_object_sha256": BINARY_PINS[BINARY_MEMBERS[0]]["sha256"],
        "full_type_contract_complete": True, "original_complete_contracts": 5,
        "original_complete_actions": 20, "successful_actions_repeated": 0}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
