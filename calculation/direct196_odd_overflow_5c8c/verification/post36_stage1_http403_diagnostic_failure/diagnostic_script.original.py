#!/usr/bin/env python3
"""Extract the fixed original metadata prefix of one failed restoration; no Lean."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/direct196-a-suffix-outputs5-5c8c105226cc"
SOURCE = "fe1df23fc1c8e52f677349b0738c7cf1c4165d88"
RUN, JOB, ARTIFACT = 51886614724, 160418171046, 17886949613
NAME = "direct196-post36-stage1-isolated-51886614724-1"
SIZE = 298767
ZIP_SHA = "6c805fd6bb1a989b201a8709d2052b12920d5bf52b0741810a5867fc4a4bbe73"
POLICY_SHA = "4c5d8feff7aefbb26e85e60cd4671392e2cb34ff13bfe5f7acb17c60d37d2d32"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post36-stage1-isolated/"
API_PREFIX = PREFIX + "original_post17/original/"
ORIGINS = [
  [
    "original-history",
    {
      "source_commit": "5489657dad776ea2b8241b3f4adad6cfe9c4189a",
      "run_id": 51672306143,
      "job_id": 159727422027,
      "conclusion": "success",
      "artifact_id": 17802523155,
      "artifact_name": "direct196-a-history-dependency-closure-51672306143-1",
      "artifact_bytes": 56254409,
      "artifact_sha256": "50d85d3a70f101ae0d3c97620221b8f46e5aa739f83a1e66237f3d6618c73cad"
    }
  ]
]
FIXED = [
  [
    "post36-stage1-original-inputs.log",
    "84eca0820203c81d6ad2fb650496289c7e9d715b0a7bad56d2d1b3a6495bb5e6"
  ],
  [
    "post36-stage1-isolated/original_post17/intake_failure.json",
    ""
  ]
]
RULES_MEMBERS = {"post36-stage1-rules.json", "post36-stage1-rules.log"}
PROGRAM_PINS = {
  "calculation/direct196_odd_overflow_5c8c/isolated/post17/prepare.py": "a19f464784eef476a7bcf11e2d638328b4beec75015122d6b0469b6894a3e41e",
  "calculation/direct196_odd_overflow_5c8c/isolated/post17/policy.json": "9bf38d3cc4716f396a186012be8bc1677309253b4d067b983ed3fdcfa19a7f6c",
  "calculation/direct196_odd_overflow_5c8c/isolated/follower11/prepare.py": "f836ee3c5c7a26438380d58955bec2033a737d89888055558057f3372db34be4",
  "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/policy.json": "4c5d8feff7aefbb26e85e60cd4671392e2cb34ff13bfe5f7acb17c60d37d2d32"
}
REQUESTS = tuple((kind, label, endpoint + str(cfg[key]), cfg)
    for kind, cfg in ORIGINS
    for label, endpoint, key in (
        ("artifact", "/actions/artifacts/", "artifact_id"),
        ("run", "/actions/runs/", "run_id"),
        ("job", "/actions/jobs/", "job_id")))
API_MEMBERS = tuple(API_PREFIX + label + ".json"
                    for kind, label, _, _ in REQUESTS)

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def classify_prefix(names):
    present = {name for name in names if name.startswith(API_PREFIX)}
    need(present <= set(API_MEMBERS), "no unlisted original API member")
    count = len(present)
    need(count < len(API_MEMBERS), "one metadata GET must remain missing")
    need(present == set(API_MEMBERS[:count]), "saved API files form the exact loop prefix")
    return count

def check_saved_metadata(label, value, cfg):
    if label == "artifact":
        need(value["id"] == cfg["artifact_id"] and
             value["name"] == cfg["artifact_name"] and
             value["size_in_bytes"] == cfg["artifact_bytes"] and
             value["digest"] == "sha256:" + cfg["artifact_sha256"] and
             type(value["expired"]) is bool and
             value["workflow_run"]["id"] == cfg["run_id"] and
             value["workflow_run"]["head_sha"] == cfg["source_commit"],
             "saved original artifact identity")
    elif label == "run":
        need(value["id"] == cfg["run_id"] and
             value["head_sha"] == cfg["source_commit"] and
             value["run_attempt"] == 1 and value["status"] == "completed" and
             value["conclusion"] == cfg["conclusion"], "saved original run identity")
    else:
        need(label == "job" and value["id"] == cfg["job_id"] and
             value["run_id"] == cfg["run_id"] and value["status"] == "completed" and
             value["conclusion"] == cfg["conclusion"], "saved original job identity")

def self_test():
    for n in (0, 1, 2):
        need(classify_prefix(API_MEMBERS[:n]) == n, "valid prefix fixture")
    for names in ((API_MEMBERS[1],), (API_MEMBERS[0], API_MEMBERS[2]),
                  (API_PREFIX + "unlisted.json",), API_MEMBERS):
        try:
            classify_prefix(names)
        except ValueError:
            pass
        else:
            raise AssertionError("rejection fixture")
    print("API_PREFIX_FIXTURES_PASSED 7", flush=True)

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO and
         os.environ["GITHUB_REF_NAME"] == BRANCH and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact owned diagnostics workflow")
    for program, wanted in PROGRAM_PINS.items():
        current = Path(program)
        need(current.is_file() and not current.is_symlink() and
             sha(current.read_bytes()) == wanted, "unchanged original control: " + program)
    old_policy = json.loads(Path("calculation/direct196_odd_overflow_5c8c/isolated/post17/policy.json").read_bytes())
    old = old_policy["original"]
    expected_history = {"source_commit":old["source_commit"],"run_id":old["run_id"],
        "job_id":old["job_id"],"conclusion":"success","artifact_id":old["artifact_id"],
        "artifact_name":old["artifact_name"],"artifact_bytes":old["artifact_bytes"],
        "artifact_sha256":old["zip_sha256"]}
    need(ORIGINS == [["original-history",expected_history]],
         "exact unchanged original History metadata loop and identities")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-http403-original-api"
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
    cfg = {"artifact_id":ARTIFACT,"artifact_name":NAME,"artifact_bytes":SIZE,
           "artifact_sha256":ZIP_SHA,"source_commit":SOURCE,"run_id":RUN,
           "job_id":JOB,"conclusion":"failure"}
    for label, value in meta.items():
        check_saved_metadata(label, value, cfg)
    need(meta["artifact"]["expired"] is False, "current failed artifact is available")
    steps = {step["name"]:step for step in meta["job"]["steps"]}
    need(steps["Bind exact reviewed controls and run original and new prerequisite fixtures"]["conclusion"] == "success" and
         steps["Run unchanged protected source and registry rules only"]["conclusion"] == "success" and
         steps["Authenticate the unchanged original 314-input preparation without Lean"]["conclusion"] == "failure" and
         steps["Authenticate original36 and original FullHigh and stage exact 323 selected inputs without Lean"]["conclusion"] == "skipped" and
         steps["Authenticate five complete original contracts and their mixed execution origins"]["conclusion"] == "skipped" and
         steps["Install the original pinned Lean release"]["conclusion"] == "skipped" and
         steps["Run only the 33 remaining native targets"]["conclusion"] == "skipped",
         "exact pre-native failure after all1119 prerequisites")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-http403-original-failed.zip"
    need(not archive.exists(), "fresh original archive")
    archive.write_bytes(raw)
    del raw
    records, documents = [], {}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) <= 10000 and len(names) == len(set(names)),
             "bounded unique original ZIP paths")
        observed = [{"member":name,"bytes":z.getinfo(name).file_size}
                    for name in API_MEMBERS if name in names]
        (out / "observed_api_members.json").write_text(
            json.dumps(observed,indent=2,sort_keys=True) + "\n")
        count = classify_prefix(names)
        need(set(names) == {member for member, _ in FIXED} | RULES_MEMBERS | set(API_MEMBERS[:count]),
             "only exact failure texts, rules metadata and the original strict API prefix")
        # Rules bodies are not opened; only their original names and declared sizes are recorded.
        (out / "original_zip_inventory.json").write_text(json.dumps([
            {"member":name,"bytes":z.getinfo(name).file_size} for name in names
        ],indent=2,sort_keys=True)+"\n")
        selections = FIXED + [[name, ""] for name in API_MEMBERS[:count]]
        for member, wanted in selections:
            info = z.getinfo(member)
            need(0 <= info.file_size <= 1048576, "bounded original text member")
            data = z.read(member)
            need(len(data) == info.file_size and (not wanted or sha(data) == wanted),
                 "exact original text identity")
            text = data.decode("utf-8")
            dest = out / "original" / member
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(data)
            documents[member] = text
            record = {"member":member,"bytes":len(data),"sha256":sha(data)}
            records.append(record)
            print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(record,sort_keys=True),flush=True)
            print(text,end="",flush=True)
            if not data.endswith(b"\n"):
                print(flush=True)
            print("END_ORIGINAL_DIAGNOSTIC " + member,flush=True)
    failure = json.loads(documents[PREFIX + "original_post17/intake_failure.json"])
    need(failure == {"status":"REJECTED","error":"<HTTPError 403: 'Forbidden'>",
                     "Lean_invocations":0,"new_proof_acceptance_claimed":False},
         "exact original preparation failure, zero Lean or proof acceptance")
    for index in range(count):
        _, label, _, original = REQUESTS[index]
        check_saved_metadata(label, json.loads(documents[API_MEMBERS[index]]), original)
    kind, label, endpoint, _ = REQUESTS[count]
    receipt = {"status":"ORIGINAL_HTTP403_METADATA_PREFIX_EXTRACTED",
        "source_commit":SOURCE,"run_id":RUN,"job_id":JOB,"artifact_id":ARTIFACT,
        "artifact_bytes":SIZE,"artifact_sha256":ZIP_SHA,
        "saved_original_api_count":count,"first_missing_original_api_member":API_MEMBERS[count],
        "failing_request_by_original_loop_order":{"kind":kind,"label":label,"url":api+endpoint},
        "http_status_from_original_traceback":403,
        "original_control_sha256":PROGRAM_PINS,"current_policy_sha256":POLICY_SHA,
        "diagnostic_provider_requests":4,"historical_requests_replayed":0,
        "retained_complete_contracts":5,"retained_full_assertions":14,
        "retained_successful_actions":20,
        "http_response_body_or_headers":"not preserved by the original failing reader",
        "failure_cause":"not inferred from status alone",
        "members":records,"Lean_invocations":0,"native_actions":0,
        "ledger_writes":0,"ref_updates":0,"new_acceptance_claimed":False}
    (out / "receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True),flush=True)

if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    else:
        need(not sys.argv[1:], "only fixed diagnostic mode")
        main()
