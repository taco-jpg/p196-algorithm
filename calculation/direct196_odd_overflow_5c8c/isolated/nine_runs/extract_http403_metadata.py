#!/usr/bin/env python3
"""Extract the fixed original metadata prefix of one failed restoration; no Lean."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/direct196-a-suffix-outputs5-5c8c105226cc"
SOURCE = "229c764800cade414caab7fa8ad0e0c425e6f1f2"
RUN, JOB, ARTIFACT = 51779700054, 160076030004, 17845768933
NAME = "direct196-nine-runs17-isolated-51779700054-1"
SIZE = 115411351
ZIP_SHA = "6b0910637c66badd48644a115249bc0ba1e7c9a0b99a1f8172574459bdb36f8a"
POLICY_SHA = "e643c9424dd3bb3aa51c6f86aea8ff05f8a77cb9f35e5aa25d7b95eea412c1d1"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "nine-runs17-isolated/"
API_PREFIX = PREFIX + "complete_resume/api-"
ORIGINS = [
  [
    "original",
    {
      "source_commit": "c61f0c4009e030fffe9de84836eaae5b9b3a324d",
      "run_id": 51776092459,
      "job_id": 160064456173,
      "conclusion": "failure",
      "artifact_id": 17844323300,
      "artifact_name": "direct196-nine-runs17-isolated-51776092459-1",
      "artifact_bytes": 124474901,
      "artifact_sha256": "d6e541d4247be4c54ccbac14451717538a00f3ef0cc003ce9e90d810822999e8"
    }
  ],
  [
    "transport",
    {
      "source_commit": "86ea27c7c629ff1c12cf322abec87cbac3b0d5bc",
      "run_id": 51778146764,
      "job_id": 160071065023,
      "conclusion": "success",
      "artifact_id": 17844898165,
      "artifact_name": "nine-runs17-isolated4-original-outputs-51778146764",
      "artifact_bytes": 3209432,
      "artifact_sha256": "4df7a0d50aef3180b9cbbae15478e74ce744fe84b0db12b7b0a0e71597cc487c"
    }
  ],
  [
    "prior-original",
    {
      "source_commit": "40a34be9a51846b1e0342292961b7dd74b76fddb",
      "run_id": 51772226297,
      "job_id": 160052079293,
      "conclusion": "failure",
      "artifact_id": 17843602319,
      "artifact_name": "direct196-nine-runs17-isolated-51772226297-1",
      "artifact_bytes": 120147643,
      "artifact_sha256": "99ae5bf191c5027c25adadce8b6e1dfe815a729f2c75448c3036130781d0ee62"
    }
  ],
  [
    "prior-transport",
    {
      "source_commit": "2074332960564f53760c07539d6367c09d85f421",
      "run_id": 51773748031,
      "job_id": 160057055792,
      "conclusion": "success",
      "artifact_id": 17843462620,
      "artifact_name": "nine-runs17-isolated3-original-outputs-51773748031",
      "artifact_bytes": 2369464,
      "artifact_sha256": "2386a132aa375a666dc0db980778e7e2a9514165479898ece132ee66e4a04276"
    }
  ],
  [
    "earlier-original",
    {
      "source_commit": "163253dc91eb814c9bce4f5b7f456c8c7e71fd9a",
      "run_id": 51768333095,
      "job_id": 160039493806,
      "conclusion": "failure",
      "artifact_id": 17842066832,
      "artifact_name": "direct196-nine-runs17-isolated-51768333095-1",
      "artifact_bytes": 116860693,
      "artifact_sha256": "d2891f431c9d9a1a2f2bb75d0ddf80be508c5484bfa9639d2cf18c2b317f11c5"
    }
  ],
  [
    "earlier-transport",
    {
      "source_commit": "62f12a7f7fdc165811d961541ff8dcbe73c2660e",
      "run_id": 51770024416,
      "job_id": 160044890635,
      "conclusion": "success",
      "artifact_id": 17842497766,
      "artifact_name": "nine-runs17-isolated2-original-outputs-51770024416",
      "artifact_bytes": 1196316,
      "artifact_sha256": "a69651652eb729271de5fffeff5c4159583d24de4915c56da48ffc9a02678470"
    }
  ],
  [
    "earliest-original",
    {
      "source_commit": "c05642da7cacf281f97d09dc6046a9d96992fe81",
      "run_id": 51764085335,
      "job_id": 160025799857,
      "conclusion": "failure",
      "artifact_id": 17840310694,
      "artifact_name": "direct196-nine-runs17-isolated-51764085335-1",
      "artifact_bytes": 115531786,
      "artifact_sha256": "3d772b628b840306566acd8421d96eca1f9ba47541dcc0c9da4f9784bf0d04d0"
    }
  ],
  [
    "earliest-transport",
    {
      "source_commit": "c93c96b22ba32b7d077b9ce06ace1be759d64618",
      "run_id": 51766638306,
      "job_id": 160034052192,
      "conclusion": "success",
      "artifact_id": 17841660058,
      "artifact_name": "nine-runs17-isolated1-original-outputs-51766638306",
      "artifact_bytes": 197843,
      "artifact_sha256": "05f5c04651314b8f59a2117b3b781bb12526fa3481048cabbe07f5db6881a171"
    }
  ]
]
FIXED = [
  [
    "nine-runs17-isolated/policy.json",
    "e643c9424dd3bb3aa51c6f86aea8ff05f8a77cb9f35e5aa25d7b95eea412c1d1"
  ],
  [
    "nine-runs17-isolated/accepted_inputs.json",
    "33484a86f0b07bfbc7058a453cfa735a951f183e937a1313a2ab31de0e131083"
  ],
  [
    "nine-runs17-isolated/parsed_imports.json",
    "25ae6653a4e36275ae56da88a5ce33e50d96eb08e0d89fb1463d26f7852c0f34"
  ],
  [
    "nine-runs17-isolated/original_pins.json",
    "c96aedba3572fbba2a2700721188c131569b4156f1dcf43b1f7c0baebc223592"
  ],
  [
    "nine-runs17-isolated/intake.json",
    ""
  ],
  [
    "nine-runs17-complete-resume.log",
    "fbafc6ee387a36bb52d1dce0576b236822ec768425e4c127b8d4f80c0d5792a1"
  ]
]
REQUESTS = tuple((kind, label, endpoint + str(cfg[key]), cfg)
    for kind, cfg in ORIGINS
    for label, endpoint, key in (
        ("artifact", "/actions/artifacts/", "artifact_id"),
        ("run", "/actions/runs/", "run_id"),
        ("job", "/actions/jobs/", "job_id")))
API_MEMBERS = tuple(API_PREFIX + kind + "-" + label + ".json"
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
             not value["expired"] and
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
    for n in (0, 1, 23):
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
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "nine-runs17-http403-original-api"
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
    steps = {step["name"]:step for step in meta["job"]["steps"]}
    need(steps["Authenticate original archives and contracts and stage seventeen exact accepted inputs"]["conclusion"] == "success" and
         steps["Authenticate and stage ten original complete contracts without Lean"]["conclusion"] == "failure" and
         steps["Install the original pinned Lean release"]["conclusion"] == "skipped" and
         steps["Verify only seven pending leaves after reusing ten complete contracts"]["conclusion"] == "skipped",
         "exact pre-native failure")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "nine-runs17-http403-original-failed.zip"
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
        need(PREFIX + "complete_resume/original-outputs.zip" not in names and
             PREFIX + "complete_resume/receipt.json" not in names and
             PREFIX + "execution.json" not in names, "metadata loop failed before staging or proof")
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
    policy = json.loads(documents[PREFIX + "policy.json"])
    expected = [
        ["original",policy["resume_ten"]["original"]],
        ["transport",policy["resume_ten"]["transport"]],
        ["prior-original",policy["resume_eight"]["original"]],
        ["prior-transport",policy["resume_eight"]["transport"]],
        ["earlier-original",policy["resume_six"]["original"]],
        ["earlier-transport",policy["resume_six"]["transport"]],
        ["earliest-original",policy["resume_completed"]["original"]],
        ["earliest-transport",policy["resume_completed"]["transport"]]]
    need(expected == ORIGINS, "exact original source loop order and identities")
    intake = json.loads(documents[PREFIX + "intake.json"])
    need(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
         intake["source_commit"] == SOURCE and intake["policy_sha256"] == POLICY_SHA,
         "original input intake binding")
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
