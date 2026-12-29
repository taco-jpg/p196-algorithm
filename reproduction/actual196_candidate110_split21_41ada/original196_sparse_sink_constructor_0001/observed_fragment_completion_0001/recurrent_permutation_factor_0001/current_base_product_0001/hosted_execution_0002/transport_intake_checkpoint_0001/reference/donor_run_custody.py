#!/usr/bin/env python3
"""Inert complete-byte snapshot and separate immutable publication for one continuation.
Only prepare/publish CLI entries exist. The result JSON is never parsed here.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile

HERE = Path(__file__).absolute().parent
COMMON_SHA = "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c"
PARTS_SHA = "25891045210d514ca251ef19f6947b12d47b6d8ee51fa42f219d5f9564073e42"
for name, expected in (("cohort_common.py", COMMON_SHA),
                       ("continuation_archive_parts.py", PARTS_SHA)):
    if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != expected:
        raise RuntimeError("TRANSPORT_DEPENDENCY_SOURCE_IDENTITY")
from cohort_common import (CohortError, HEX40, HEX64, need, integer, relative, parse,
    encode, pin, file_pin, compare, read, regular, write_new, save, inventory)
from continuation_archive_parts import (PartsPublisher, NoRedirect, canonical_name,
    absolute_plain, new_directory, fetch_metadata_once, download_once, zip_inventory,
    copy_member, safe_error, PART_BYTES, MAX_BLOB_POSTS, RESULT_PREFIX, EXPANDED_CAP)

MIB = 1048576
WORKSPACE = Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE_REL = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/partial_continuation_0001/hosted_continuation_0001"
PACKAGE = WORKSPACE / PACKAGE_REL
SCOPE = "original196-partial-continuation-0001"
BRANCH = "research/41ada-original196-partial-continuation-0001"
WORKFLOW = ".github/workflows/research-41ada-original196-partial-continuation-0001.yml"
OUTPUT = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-output")
PREPARE = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-local-publication")
SNAPSHOT = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-snapshot")
EXPORT = Path("/home/runner/work/_temp/p196-original196-partial-continuation-0001-publication")
MANIFEST_NAME = "continuation_manifest.json"
MANIFEST_CAP = 4 * MIB
RAW_BUNDLE_CAP = 576 * MIB
SOURCE_FILE_CAP = 1024
TOTAL_FILE_CAP = 1088
MAX_PART_REFERENCES = 3392
RESULT_CAP = 128 * MIB
SMALL_CAP = MIB
MAX_SAFE = 9007199254740991
STATE = {"phase":"NOT_ENTERED","mode":None,"subject_calls":0,
         "current_jobs_GET":0,"artifact_metadata_GET":0,"archive_API_GET":0,
         "signed_redirect_GET":0,"publication_entered":False}
EVIDENCE = None
PUBLICATION = None

def phase(name):
    STATE["phase"] = name
    if EVIDENCE is not None:
        sequence = len(list((EVIDENCE / "phases").glob("*.json"))) if (EVIDENCE / "phases").exists() else 0
        save(EVIDENCE / "phases" / ("%03d.json" % (sequence + 1)),
             {"phase":name,"state":dict(STATE),"monotonic":time.monotonic()})

def bounded_raw(path, maximum):
    q = file_pin(path)
    need(q["bytes"] <= maximum, "COMPLETE_SMALL_FILE_CAP")
    return read(path, q, maximum), q

def plain_actual(role):
    need(Path(os.environ.get("GITHUB_WORKSPACE", "")) == WORKSPACE and
         HERE == PACKAGE / "transport", "EXACT_CURRENT_WORKSPACE")
    env = {"candidate_sha":os.environ.get("GITHUB_SHA"),
           "run_id":os.environ.get("GITHUB_RUN_ID"),
           "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
           "event":os.environ.get("GITHUB_EVENT_NAME"),
           "branch":os.environ.get("GITHUB_REF_NAME"),
           "repository":os.environ.get("GITHUB_REPOSITORY"),
           "logical_job":os.environ.get("GITHUB_JOB")}
    need(env["repository"] == "taco-jpg/p196-algorithm" and
         env["branch"] == BRANCH and env["event"] == "push" and env["attempt"] == "1" and
         env["logical_job"] == role and type(env["candidate_sha"]) is str and
         HEX40.fullmatch(env["candidate_sha"]) and type(env["run_id"]) is str and
         env["run_id"].isdigit() and str(int(env["run_id"])) == env["run_id"] and
         0 < int(env["run_id"]) <= MAX_SAFE, "EXACT_CURRENT_ENVIRONMENT")
    need(os.environ.get("GITHUB_WORKFLOW_REF") ==
         "taco-jpg/p196-algorithm/" + WORKFLOW + "@refs/heads/" + BRANCH,
         "EXACT_CURRENT_WORKFLOW")
    output = subprocess.run(["git","rev-parse","HEAD","HEAD^@"], cwd=WORKSPACE,
        capture_output=True, text=True, timeout=10, check=True).stdout.splitlines()
    need(len(output) == 2 and output[0] == env["candidate_sha"] and
         HEX40.fullmatch(output[1]), "CURRENT_CANDIDATE_SINGLE_PARENT")
    return env, output[1]

def full_actual(env, parent, role, job_id):
    return {"candidate_sha":env["candidate_sha"],"source_parent":parent,
            "run_id":int(env["run_id"]),"job_id":job_id,"attempt":1,"event":"push",
            "branch":BRANCH,"workflow_path":WORKFLOW,"job_name":role}

def controls(env, parent):
    plan_raw, plan_pin = bounded_raw(PACKAGE / "continuation_plan.json", SMALL_CAP)
    need(plan_pin["sha256"] == os.environ.get("P196_CONTINUATION_PLAN_SHA256"),
         "CURRENT_PLAN_WORKFLOW_PIN")
    plan = parse(plan_raw)
    need(plan.get("schema") == "p196.original196.partial_continuation.hosted_plan.v1" and
         plan.get("scope") == SCOPE and
         plan.get("status") == "READY_FOR_SINGLE_ROOT_RESERVED_CONTINUATION" and
         plan.get("source_only") is False and plan.get("execution_authorized") is True,
         "INACTIVE_PREPARATION_CANNOT_ENTER")
    raw, auth_pin = bounded_raw(PACKAGE / "Root_continuation_reservation.json", 128 * 1024)
    need(auth_pin["sha256"] == os.environ.get("P196_CONTINUATION_RESERVATION_SHA256"),
         "ROOT_RESERVATION_WORKFLOW_PIN")
    auth = parse(raw)
    need(auth.get("schema") == "p196.root.original196.partial_continuation.hosted_reservation.v1" and
         auth.get("status") == "ROOT_RESERVED_ONE_ORIGINAL196_PARTIAL_CONTINUATION_HOSTED" and
         auth.get("authorized") is True and auth.get("source_only") is False and
         auth.get("scope") == SCOPE and auth.get("operations_commit") == parent and
         auth.get("plan_sha256") == plan_pin["sha256"] and auth.get("branch") == BRANCH and
         auth.get("workflow") == WORKFLOW and auth.get("event") == "push" and
         auth.get("run_attempt") == 1 and auth.get("one_shot") is True and
         auth.get("retry_budget") == 0 and auth.get("proof_acceptance") is False and
         type(auth.get("Root_reservation_commit")) is str and
         HEX40.fullmatch(auth["Root_reservation_commit"]), "ROOT_CURRENT_CONTROL_AUTHORITY")
    expected_reviews = {
      "independent":("p196.independent.original196.partial_continuation.operations_review.v1",
                     "PASS_ORIGINAL196_PARTIAL_CONTINUATION_OPERATIONS_SOURCE_ONLY"),
      "Root":("p196.root.original196.partial_continuation.operations_adoption.v1",
              "ACCEPTED_ORIGINAL196_PARTIAL_CONTINUATION_OPERATIONS_SOURCE_ONLY")}
    required = plan.get("required_runtime_review_fields")
    need(type(required) is dict and required, "CONCRETE_CURRENT_TYPED_FIELDS")
    for name, (schema, status) in expected_reviews.items():
        d = auth["review_pins"][name]
        relative(d["path"])
        review = parse(read(PACKAGE / d["path"], d, SMALL_CAP))
        need(review.get("schema") == schema and review.get("status") == status and
             review.get("reviewed_commit") == parent and
             review.get("continuation_plan_sha256") == plan_pin["sha256"] and
             type(review.get("reviewed_fields")) is dict and
             all(k in review["reviewed_fields"] and
                 type(review["reviewed_fields"][k]) is type(v) and
                 review["reviewed_fields"][k] == v for k,v in required.items()),
             "CURRENT_OPERATIONS_REVIEW_FIELDS")
    before = {}
    for d in plan.get("frozen_files", []):
        name = relative(d["path"])
        need(name not in before and not name.startswith("predecessor_parts/"),
             "UNIQUE_FROZEN_CONTROL_PATH")
        before[name] = compare(file_pin(PACKAGE / name), d)
    need(before and all(x["path"] in before for x in plan["computational_sources"]),
         "CURRENT_EXECUTABLE_SOURCE_SET")
    need(auth.get("publication") == plan.get("publication_runtime_policy") and
         type(auth["publication"]) is dict, "SEPARATE_EXACT_PUBLICATION_POLICY")
    policy = auth["publication"]
    need(policy.get("source_only") is False and policy.get("authorized") is True and
         policy.get("subject_prepare_limit") == 1 and policy.get("current_jobs_GET_limit") == 1 and
         policy.get("artifact_metadata_GET_limit") == 1 and policy.get("archive_API_GET_limit") == 1 and
         policy.get("signed_redirect_GET_limit") == 1 and policy.get("publication_limit") == 1 and
         policy.get("blob_POST_limit") == 3393 and policy.get("tree_POST_limit") == 1 and
         policy.get("commit_POST_limit") == 1 and policy.get("ref_limit") == 0 and
         policy.get("retry_budget") == 0 and policy.get("subject_calls_in_export") == 0 and
         policy.get("result_semantics_admitted") is False and
         policy.get("maximum_raw_bundle_bytes") == RAW_BUNDLE_CAP and
         policy.get("maximum_files") == TOTAL_FILE_CAP and
         policy.get("maximum_part_references") == MAX_PART_REFERENCES,
         "CURRENT_PUBLICATION_CAPS_AND_NO_SUBJECT_ENTRY")
    for key in ("Root_copy_reservation_commit", "Root_publication_reservation_commit"):
        need(type(auth.get(key)) is str and HEX40.fullmatch(auth[key]),
             "SEPARATELY_RESERVED_CURRENT_COPY_AND_PUBLICATION")
    save(EVIDENCE / "current_control_binding.json", {
        "environment":env,"candidate_parent":parent,"plan":plan_pin,"Root_reservation":auth_pin,
        "Root_reservation_commit":auth["Root_reservation_commit"],
        "Root_copy_reservation_commit":auth["Root_copy_reservation_commit"],
        "Root_publication_reservation_commit":auth["Root_publication_reservation_commit"],
        "frozen_controls":before,"result_JSON_parsed":False,"proof_acceptance":False})
    return plan, auth, plan_pin, auth_pin, before

def unchanged(before):
    for name, expected in before.items():
        compare(file_pin(PACKAGE / name), expected)

def small_record(files, name, getter):
    if name not in files:
        return None
    need(files[name]["bytes"] <= SMALL_CAP, "RECEIPT_SIZE")
    return parse(getter(name, files[name]))

def complete_disposition(files, getter, expected_actual, prior):
    ex = small_record(files, "output/execution_receipt.json", getter)
    dr = small_record(files, "output/node_receipt.json", getter)
    result = files.get("output/construction_result.json")
    continuation = files.get("output/continuation_receipt.json")
    summary = files.get("output/state_summary.json")
    complete = bool(ex and dr and result and continuation and summary)
    if complete:
        rp = {"bytes":result["bytes"],"sha256":result["sha256"],
              "git_blob":result.get("computed_git_blob", result.get("git_blob"))}
        cp = {"bytes":continuation["bytes"],"sha256":continuation["sha256"],
              "git_blob":continuation.get("computed_git_blob", continuation.get("git_blob"))}
        sp = {"bytes":summary["bytes"],"sha256":summary["sha256"],
              "git_blob":summary.get("computed_git_blob", summary.get("git_blob"))}
        complete = (rp["bytes"] <= RESULT_CAP and cp["bytes"] <= SMALL_CAP and
          sp["bytes"] <= SMALL_CAP and ex.get("complete_state_summary") == sp and
          dr.get("state_summary") == sp and
          ex.get("schema") == "p196.original196.partial_continuation.execution_receipt.v1" and
          ex.get("status") == "COMPLETE_UNVERIFIED_CONTINUATION_OUTPUT" and
          ex.get("actual") == expected_actual and ex.get("predecessor") == prior and
          ex.get("returncode") == 0 and ex.get("hard_timeout") is False and
          ex.get("node_subprocess_invocations") == 1 and
          ex.get("fresh_constructor_invocations") == 0 and
          ex.get("protected_inputs_unchanged") is True and
          ex.get("stdout_stderr_soft_bounds_pass") is True and
          ex.get("whole_pins_match_driver") is True and
          ex.get("complete_result_file") == rp and
          ex.get("complete_continuation_receipt") == cp and
          ex.get("proof_acceptance") is False and ex.get("original196_resolved") is False and
          dr.get("schema") == "p196.original196.partial_continuation.driver_receipt.v1" and
          dr.get("status") == "COMPLETE_UNVERIFIED_CONTINUATION_RESULT_WRITTEN" and
          dr.get("current_actual") == expected_actual and dr.get("predecessor") == prior and
          dr.get("result") == rp and dr.get("continuation_receipt") == cp and
          dr.get("continuation_invocations") == 1 and dr.get("node_invocations") == 1 and
          dr.get("fresh_constructor_invocations") == 0 and
          dr.get("result_status") in ("CLOSED_LABEL_MODEL_UNVERIFIED",
              "PARTIAL_RESOURCE_LIMIT_UNVERIFIED","FINITE_CONSTRAINT_CONTRADICTION_UNVERIFIED") and
          dr.get("result_status") == ex.get("result_status_reported") and
          dr.get("proof_acceptance") is False and dr.get("compiled") is False and
          dr.get("original196_resolved") is False)
    return {"status":"COMPLETE_UNVERIFIED_CONTINUATION_RESULT_BYTES" if complete else
             "DIAGNOSTICS_ONLY_NO_COMPLETE_CONTINUATION_RESULT_ADMISSION",
            "complete_result_claim":complete,
            "reported_status":dr.get("result_status") if complete else None,
            "result_JSON_parsed":False,"mathematical_acceptance":False,
            "whole_presence_alone_does_not_establish_producer_completion":True}

def emit_job_outputs(values):
    path = absolute_plain(os.environ.get("GITHUB_OUTPUT", ""))
    regular(path)
    fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    with os.fdopen(fd, "w", encoding="ascii", newline="\n") as out:
        for name, value in values.items():
            need(name in ("manifest_bytes","manifest_sha256","manifest_git_blob") and
                 type(value) in (str,int) and "\n" not in str(value), "SMALL_JOB_OUTPUT")
            out.write(name + "=" + str(value) + "\n")
        out.flush()
        os.fsync(out.fileno())

def prepare_once():
    global EVIDENCE
    EVIDENCE = new_directory(PREPARE)
    env, parent = plain_actual("continue-original196")
    phase("SUBJECT_COMPLETE_BYTE_PLAN_ADMISSION")
    plan, auth, plan_pin, auth_pin, before = controls(env, parent)
    save(EVIDENCE / "preparation_claim.json", {
        "status":"ATTEMPTED_CLOSED_NO_RETRY","scope":SCOPE,"actual_environment":env,
        "Root_reservation":auth_pin,"subject_calls":0,"publication_API_calls":0,
        "complete_manifest_required_before_any_POST":True})
    rows = []
    if OUTPUT.exists():
        need(OUTPUT.is_dir() and not OUTPUT.is_symlink(), "OWNED_OUTPUT_DIRECTORY")
        for x in inventory(OUTPUT):
            rows.append({**x,"path":"output/" + x["path"],"absolute":str(OUTPUT / x["path"])})
    custody_paths = plan.get("custody_control_paths")
    need(type(custody_paths) is list and custody_paths and len(custody_paths) <= 128 and
         len(custody_paths) == len(set(custody_paths)), "EXACT_CONTROL_SNAPSHOT_PATHS")
    for name in custody_paths:
        relative(name)
        need(not name.startswith("predecessor_parts/"), "NO_DUPLICATE_PREDECESSOR_PART_UPLOAD")
        path = regular(PACKAGE / name)
        rows.append({"path":"controls/" + name,"absolute":str(path),**file_pin(path)})
    workflow = regular(WORKSPACE / WORKFLOW)
    rows.append({"path":"controls/workflow.yml","absolute":str(workflow),**file_pin(workflow)})
    by_path = {x["path"]:x for x in rows}
    need(len(by_path) == len(rows), "UNIQUE_CURRENT_SNAPSHOT_PATHS")
    subject = full_actual(env, parent, "continue-original196", None)
    runtime_row = by_path.get("output/runtime_identity.json")
    if runtime_row is not None:
        runtime = parse(read(Path(runtime_row["absolute"]),runtime_row,SMALL_CAP))
        a = runtime.get("actual")
        need(type(a) is dict and integer(a.get("job_id"),1) and a["job_id"] <= MAX_SAFE and
             a == full_actual(env,parent,"continue-original196",a["job_id"]),
             "EXACT_RECORDED_SUBJECT_ACTUAL")
        subject = a
    getter = lambda name, d: read(Path(d["absolute"]),d,SMALL_CAP)
    disposition = complete_disposition(by_path,getter,subject,plan["predecessor"]["result"])
    source_inventory = {"files":[{k:x[k] for k in ("path","bytes","sha256","git_blob")} for x in rows],
        "subject_actual":subject,"predecessor":plan["predecessor"]["result"],
        "Root_reservation":auth_pin,"disposition":disposition,"all_originals_retained":True,
        "predecessor_raw_not_republished":True,"result_JSON_parsed":False}
    save(EVIDENCE / "source_inventory.json", source_inventory)
    for name in ("preparation_claim.json","source_inventory.json","current_control_binding.json"):
        path = EVIDENCE / name
        rows.append({"path":"subject_preparation/" + name,"absolute":str(path),**file_pin(path)})
    need(len(rows) <= SOURCE_FILE_CAP and sum(x["bytes"] for x in rows) <= RAW_BUNDLE_CAP,
         "COMPLETE_SNAPSHOT_AGGREGATE_BOUND")
    phase("CAPTURE_COMPLETE_LOCAL_PARTS")
    engine = PartsPublisher(EVIDENCE / "parts_engine", os.environ.get("GITHUB_TOKEN"),env["candidate_sha"])
    files, cache = engine.capture_parts(rows)
    need(engine.calls == {"GET":0,"blob":0,"tree":0,"commit":0}, "PREPARATION_NETWORK_ZERO")
    need(sum(len(x["parts"]) for x in files) <= MAX_PART_REFERENCES and
         len(cache) + 1 <= MAX_BLOB_POSTS, "COMPLETE_PART_COUNT_BOUND")
    unchanged(before)
    manifest = {"schema":"p196.original196.partial_continuation.subject_snapshot.v1",
        "status":"COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION",
        "scope":SCOPE,"repository":"taco-jpg/p196-algorithm","candidate_parent":parent,
        "subject_actual":subject,"actual_environment":env,"plan":plan_pin,
        "Root_reservation":auth_pin,"source_authority":plan["source_authority"],
        "predecessor":plan["predecessor"],"disposition":disposition,
        "files":files,"file_count":len(files),"file_bytes":sum(x["bytes"] for x in files),
        "unique_part_count":len(cache),"part_bytes":PART_BYTES,"parts_complete":True,
        "computed_whole_Git_is_not_an_uploaded_blob":True,"result_JSON_parsed":False,
        "proof_acceptance":False,"Node_calls_in_preparation":0,"publication_API_calls":0}
    raw_manifest = encode(manifest)
    need(len(raw_manifest) <= MANIFEST_CAP and
         sum(x["bytes"] for x in cache.values()) + len(raw_manifest) <= EXPANDED_CAP,
         "WHOLE_PREPARED_ARTIFACT_BOUND")
    new_directory(SNAPSHOT)
    for git, item in sorted(cache.items()):
        dst = SNAPSHOT / "parts" / (git + ".raw")
        dst.parent.mkdir(exist_ok=True)
        compare(file_pin(Path(item["local_path"])),item)
        os.link(item["local_path"],dst,follow_symlinks=False)
        compare(file_pin(dst),item)
    mp = write_new(SNAPSHOT / MANIFEST_NAME, raw_manifest)
    save(EVIDENCE / "snapshot_ready.json", {
        "status":"COMPLETE_SUBJECT_SNAPSHOT_READY","manifest":mp,
        "exact_members":[MANIFEST_NAME]+["parts/"+g+".raw" for g in sorted(cache)],
        "part_count":len(cache),"disposition":disposition,"subject_actual":subject,
        "subject_calls":0,"publication_API_calls":0,"result_JSON_parsed":False})
    phase("SUBJECT_SNAPSHOT_COMPLETE")
    emit_job_outputs({"manifest_bytes":mp["bytes"],"manifest_sha256":mp["sha256"],
                      "manifest_git_blob":mp["git_blob"]})
    return 0

def current_jobs_once(env, parent, auth):
    need(STATE["current_jobs_GET"] == 0, "CURRENT_JOBS_ALREADY_ENTERED")
    STATE["current_jobs_GET"] = 1
    endpoint = "/repos/taco-jpg/p196-algorithm/actions/runs/" + env["run_id"] + "/attempts/1/jobs?per_page=100"
    save(EVIDENCE / "current_jobs_claim.json", {
        "status":"ATTEMPTED_CLOSED_NO_RETRY","endpoint":endpoint,
        "maximum_GETs":1,"Root_reservation_commit":auth["Root_reservation_commit"]})
    token = os.environ.get("GITHUB_TOKEN")
    need(type(token) is str and token and "\n" not in token and "\r" not in token,"CURRENT_TOKEN")
    request = urllib.request.Request("https://api.github.com"+endpoint,headers={
        "Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
        "X-GitHub-Api-Version":"2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(request, timeout=30) as response:
            body=response.read(SMALL_CAP+1);code=response.status;link=response.headers.get("Link","")
    except urllib.error.HTTPError as error:
        try:
            body=error.read(SMALL_CAP+1);code=error.code;link=error.headers.get("Link","")
        finally:error.close()
    write_new(EVIDENCE / "current_jobs.raw.json",body)
    need(code == 200 and len(body) <= SMALL_CAP and 'rel="next"' not in link,
         "COMPLETE_CURRENT_JOB_RESPONSE")
    data=parse(body);jobs=data.get("jobs")
    need(type(jobs) is list and data.get("total_count") == len(jobs) and len(jobs) <= 100,
         "COMPLETE_CURRENT_JOB_SET")
    actuals={}
    for role,status in (("continue-original196","completed"),("publish-continuation","in_progress")):
        selected=[x for x in jobs if x.get("name") == role]
        need(len(selected) == 1,"EXACT_SINGLE_CURRENT_ROLE")
        j=selected[0]
        need(integer(j.get("id"),1) and j["id"] <= MAX_SAFE and
             j.get("run_id") == int(env["run_id"]) and j.get("run_attempt") == 1 and
             j.get("head_sha") == env["candidate_sha"] and j.get("status") == status,
             "CURRENT_NUMERIC_JOB_BINDING")
        actuals[role]=full_actual(env,parent,role,j["id"])
    save(EVIDENCE / "current_provider_binding.json",{
        "status":"CURRENT_SUBJECT_AND_EXPORT_JOBS_BOUND","actuals":actuals,
        "metadata":pin(body),"current_jobs_GET":1,"old_run_reentered":False,
        "Root_runtime_projection_authorized":True})
    return actuals

def expected_snapshot_pin():
    values={"bytes":os.environ.get("P196_SUBJECT_MANIFEST_BYTES"),
            "sha256":os.environ.get("P196_SUBJECT_MANIFEST_SHA256"),
            "git_blob":os.environ.get("P196_SUBJECT_MANIFEST_GIT")}
    need(type(values["bytes"]) is str and values["bytes"].isdigit() and
         str(int(values["bytes"])) == values["bytes"] and
         0 < int(values["bytes"]) <= MANIFEST_CAP and
         type(values["sha256"]) is str and HEX64.fullmatch(values["sha256"]) and
         type(values["git_blob"]) is str and HEX40.fullmatch(values["git_blob"]),
         "EXACT_SUBJECT_MANIFEST_JOB_OUTPUTS")
    values["bytes"]=int(values["bytes"])
    return values

def artifact_selector(env):
    identifier=os.environ.get("P196_SUBJECT_ARTIFACT_ID")
    digest=os.environ.get("P196_SUBJECT_ARTIFACT_SHA256")
    need(type(identifier) is str and identifier.isdigit() and
         str(int(identifier)) == identifier and 0 < int(identifier) <= MAX_SAFE,
         "EXACT_ARTIFACT_ID_OUTPUT")
    if type(digest) is str and digest.startswith("sha256:"):
        digest=digest[7:]
    need(type(digest) is str and HEX64.fullmatch(digest),"EXACT_ARTIFACT_DIGEST_OUTPUT")
    return {"id":int(identifier),"name":"p196-original196-partial-continuation-0001-"+
            env["run_id"]+"-1","bytes":None,"sha256":digest}

def verify_file_plan(files, root):
    need(type(files) is list and 0 < len(files) <= SOURCE_FILE_CAP,"COMPLETE_MANIFEST_FILE_COUNT")
    by_path,cache={},{}
    references=0
    total=0
    for d in files:
        need(type(d) is dict,"FILE_DESCRIPTOR")
        name=canonical_name(d.get("path"))
        need(name not in by_path and integer(d.get("bytes")) and d["bytes"] <= RAW_BUNDLE_CAP and
             type(d.get("sha256")) is str and HEX64.fullmatch(d["sha256"]) and
             type(d.get("computed_git_blob")) is str and HEX40.fullmatch(d["computed_git_blob"]) and
             d.get("semantic_acceptance") is False,"EXACT_WHOLE_FILE_DESCRIPTOR")
        parts=d.get("parts")
        need(type(parts) is list and parts and len(parts) <= MAX_PART_REFERENCES,
             "NONEMPTY_BOUNDED_ORDERED_PARTS")
        offset=0
        for ordinal,p in enumerate(parts,1):
            need(type(p) is dict and p.get("ordinal") == ordinal and p.get("offset") == offset and
                 integer(p.get("bytes")) and p["bytes"] <= PART_BYTES and
                 type(p.get("git_blob")) is str and HEX40.fullmatch(p["git_blob"]) and
                 type(p.get("sha256")) is str and HEX64.fullmatch(p["sha256"]) and
                 p.get("path") == "parts/"+p["git_blob"]+".raw","EXACT_PART_DESCRIPTOR")
            if d["bytes"] == 0:
                need(len(parts) == 1 and p["bytes"] == 0,"EXACT_EMPTY_FILE_PART")
            else:
                need(p["bytes"] > 0 and (ordinal == len(parts) or p["bytes"] == PART_BYTES),
                     "CANONICAL_PART_SIZES")
            offset += p["bytes"]
            item={"bytes":p["bytes"],"sha256":p["sha256"],"git_blob":p["git_blob"],
                  "local_path":str(root/p["path"])}
            if p["git_blob"] in cache:compare(cache[p["git_blob"]],item)
            else:cache[p["git_blob"]]=item
        need(offset == d["bytes"],"ORDERED_PARTS_EXACT_WHOLE_SIZE")
        need(d.get("representation") == ("WHOLE_GIT_BLOB" if len(parts)==1 else "ORDERED_GIT_PARTS") and
             d.get("git_blob") == (parts[0]["git_blob"] if len(parts)==1 else None),
             "UPLOADED_WHOLE_VERSUS_COMPUTED_GIT")
        by_path[name]=d;total+=d["bytes"];references+=len(parts)
    need(total <= RAW_BUNDLE_CAP and references <= MAX_PART_REFERENCES and
         len(cache)+1 <= MAX_BLOB_POSTS,"COMPLETE_BUNDLE_PART_BOUNDS")
    return by_path,cache

def verify_whole_file_from_parts(d, root):
    a=hashlib.sha256()
    g=hashlib.sha1(("blob "+str(d["bytes"])+"\0").encode("ascii"))
    size=0
    for p in d["parts"]:
        raw=read(root/p["path"],p,PART_BYTES)
        size+=len(raw);a.update(raw);g.update(raw)
    compare({"bytes":size,"sha256":a.hexdigest(),"git_blob":g.hexdigest()},
            {"bytes":d["bytes"],"sha256":d["sha256"],"git_blob":d["computed_git_blob"]})

def small_reassembled(d, root):
    need(d["bytes"] <= SMALL_CAP,"SMALL_RECEIPT_ONLY")
    raw=b"".join(read(root/p["path"],p,PART_BYTES) for p in d["parts"])
    compare(pin(raw),{"bytes":d["bytes"],"sha256":d["sha256"],"git_blob":d["computed_git_blob"]})
    return raw

def import_snapshot_once(env, parent, plan, auth, plan_pin, auth_pin):
    phase("BIND_CURRENT_PROVIDER_JOBS")
    actuals=current_jobs_once(env,parent,auth)
    subject=actuals["continue-original196"];export=actuals["publish-continuation"]
    mp=expected_snapshot_pin();selector=artifact_selector(env)
    save(EVIDENCE / "snapshot_import_claim.json",{
        "status":"ATTEMPTED_CLOSED_NO_RETRY","subject_actual":subject,"export_actual":export,
        "subject_manifest":mp,"artifact_output_selector":selector,
        "Root_copy_reservation_commit":auth["Root_copy_reservation_commit"],
        "maximum_metadata_GET":1,"maximum_archive_API_GET":1,
        "maximum_signed_redirect_GET":1,"retry_budget":0,"subject_calls":0})
    phase("COPY_EXACT_CURRENT_SUBJECT_SNAPSHOT")
    counters={"metadata_GET":0,"archive_API_GET":0,"signed_redirect_GET":0}
    binding={**subject,"attempt":1,"workflow_path":WORKFLOW}
    opener=urllib.request.build_opener(NoRedirect())
    try:
        selector=fetch_metadata_once(opener,binding,selector,EVIDENCE,os.environ.get("GITHUB_TOKEN"),counters)
        archive=download_once(opener,binding,selector,EVIDENCE,os.environ.get("GITHUB_TOKEN"),counters)
    finally:
        STATE["artifact_metadata_GET"]=counters["metadata_GET"]
        STATE["archive_API_GET"]=counters["archive_API_GET"]
        STATE["signed_redirect_GET"]=counters["signed_redirect_GET"]
    phase("VERIFY_COMPLETE_SNAPSHOT_MANIFEST_AND_ALL_PARTS")
    extracted=new_directory(EVIDENCE/"extracted")
    with zipfile.ZipFile(archive,"r") as zf:
        members,records=zip_inventory(zf)
        save(EVIDENCE/"zip_inventory.json",{"records":records,"whole_archive_verified_before_open":True})
        info=members.get(MANIFEST_NAME)
        need(info is not None and not info.is_dir() and info.file_size == mp["bytes"],
             "EXACT_SUBJECT_MANIFEST_MEMBER")
        copy_member(zf,info,extracted/MANIFEST_NAME,mp,extracted/"manifest.partial")
        raw_manifest=read(extracted/MANIFEST_NAME,mp,MANIFEST_CAP)
        manifest=parse(raw_manifest)
        need(manifest.get("schema") == "p196.original196.partial_continuation.subject_snapshot.v1" and
             manifest.get("status") == "COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION" and
             manifest.get("scope") == SCOPE and manifest.get("repository") == "taco-jpg/p196-algorithm" and
             manifest.get("candidate_parent") == parent and manifest.get("plan") == plan_pin and
             manifest.get("Root_reservation") == auth_pin and
             manifest.get("source_authority") == plan["source_authority"] and
             manifest.get("predecessor") == plan["predecessor"] and
             manifest.get("result_JSON_parsed") is False and
             manifest.get("proof_acceptance") is False and
             manifest.get("Node_calls_in_preparation") == 0 and
             manifest.get("publication_API_calls") == 0 and
             manifest.get("part_bytes") == PART_BYTES and manifest.get("parts_complete") is True,
             "EXACT_CURRENT_SUBJECT_SNAPSHOT_BINDINGS")
        recorded=manifest.get("subject_actual")
        need(type(recorded) is dict and
             recorded == dict(subject,job_id=recorded.get("job_id")) and
             recorded.get("job_id") in (None,subject["job_id"]),
             "SUBJECT_ACTUAL_AND_PROVIDER_JOIN")
        by_path,cache=verify_file_plan(manifest.get("files"),extracted)
        need(manifest.get("file_count") == len(by_path) and
             manifest.get("file_bytes") == sum(d["bytes"] for d in by_path.values()) and
             manifest.get("unique_part_count") == len(cache),"EXACT_SUBJECT_MANIFEST_COUNTS")
        wanted={MANIFEST_NAME}|{"parts/"+g+".raw" for g in cache}
        actual_names={name for name,inf in members.items() if not inf.is_dir()}
        need(actual_names == wanted and
             all(name == "parts" for name,inf in members.items() if inf.is_dir()),
             "EXACT_NO_EXTRA_ARCHIVE_LAYOUT")
        for git,item in sorted(cache.items()):
            name="parts/"+git+".raw";inf=members[name]
            need(inf.file_size == item["bytes"],"EXACT_PART_MEMBER_SIZE")
            dst=extracted/name
            copy_member(zf,inf,dst,item,dst.with_name(dst.name+".partial"))
    for d in manifest["files"]:
        verify_whole_file_from_parts(d,extracted)
    for name in plan["custody_control_paths"]:
        relative(name)
        d=by_path.get("controls/"+name)
        need(d is not None,"COMPLETE_CONTROL_CUSTODY")
        compare(file_pin(PACKAGE/name),{
            "bytes":d["bytes"],"sha256":d["sha256"],"git_blob":d["computed_git_blob"]})
    wf=by_path.get("controls/workflow.yml")
    need(wf is not None,"WHOLE_CURRENT_WORKFLOW_CUSTODY")
    compare(file_pin(WORKSPACE/WORKFLOW),{
        "bytes":wf["bytes"],"sha256":wf["sha256"],"git_blob":wf["computed_git_blob"]})
    disposition=complete_disposition(by_path,
        lambda name,d:small_reassembled(d,extracted),subject,plan["predecessor"]["result"])
    need(manifest.get("disposition") == disposition,"SUBJECT_AND_EXPORT_RECEIPT_DISPOSITION")
    if disposition["complete_result_claim"]:
        need(recorded == subject,"COMPLETE_RESULT_REQUIRES_NUMERIC_SUBJECT_ID")
    receipt={"schema":"p196.original196.partial_continuation.snapshot_import_receipt.v1",
        "status":"COMPLETE_SNAPSHOT_BYTES_VERIFIED","scope":SCOPE,
        "subject_actual":subject,"export_actual":export,"subject_snapshot":mp,
        "artifact":selector,"whole_archive":file_pin(archive),
        "all_parts_and_complete_files_verified":True,"file_count":len(by_path),
        "unique_part_count":len(cache),"disposition":disposition,
        "counters":dict(counters),"current_jobs_GET":1,
        "Root_copy_reservation_commit":auth["Root_copy_reservation_commit"],
        "result_JSON_parsed":False,"subject_calls":0,"proof_acceptance":False}
    rp=save(EVIDENCE/"snapshot_import_receipt.json",receipt)
    write_new(EVIDENCE/"subject_snapshot_manifest.json",raw_manifest)
    return {"manifest":manifest,"subject_manifest_pin":mp,"files":manifest["files"],
        "cache":cache,"subject_actual":subject,"export_actual":export,
        "disposition":disposition,"receipt":rp,"artifact":selector}

def additional_import_rows():
    rows=[]
    excluded={"extracted","publication","artifact.zip","artifact.zip.partial"}
    for directory,dirs,files in os.walk(EVIDENCE,followlinks=False):
        dirs.sort();files.sort()
        if Path(directory) == EVIDENCE:
            dirs[:]=[x for x in dirs if x not in excluded]
        for d in dirs:need(not (Path(directory)/d).is_symlink(),"IMPORT_LEDGER_SYMLINK")
        for name in files:
            path=Path(directory)/name
            rel=path.relative_to(EVIDENCE).as_posix()
            if rel in excluded:continue
            regular(path)
            rows.append({"path":"publication_input/"+relative(rel),
                         "absolute":str(path),**file_pin(path)})
    need(len(rows) <= 64 and sum(x["bytes"] for x in rows) <= 32*MIB,
         "COMPLETE_IMPORT_METADATA_BOUND")
    return rows

def prepare_network_plan(imported, env, parent, plan, auth, plan_pin, auth_pin, before):
    global PUBLICATION
    phase("PREPARE_COMPLETE_PUBLICATION_PLAN")
    save(EVIDENCE/"prepublication_claim.json",{
        "status":"LOCAL_PREPARATION_ONLY_NO_POST_YET",
        "subject_actual":imported["subject_actual"],"export_actual":imported["export_actual"],
        "subject_snapshot":imported["subject_manifest_pin"],"import_receipt":imported["receipt"],
        "Root_publication_reservation_commit":auth["Root_publication_reservation_commit"],
        "later_network_ledgers_retained_separately_in_always_upload_artifact":True})
    extra=additional_import_rows()
    PUBLICATION=PartsPublisher(EVIDENCE/"publication",os.environ.get("GITHUB_TOKEN"),env["candidate_sha"])
    extra_files,extra_cache=PUBLICATION.capture_parts(extra)
    cache=dict(imported["cache"])
    for git,item in extra_cache.items():
        if git in cache:compare(cache[git],item)
        else:cache[git]=item
    files=imported["files"]+extra_files
    need(len(files) <= TOTAL_FILE_CAP and len({x["path"] for x in files}) == len(files) and
         sum(x["bytes"] for x in files) <= RAW_BUNDLE_CAP and
         sum(len(x["parts"]) for x in files) <= MAX_PART_REFERENCES and
         len(cache)+1 <= MAX_BLOB_POSTS,"COMPLETE_FINAL_PART_PLAN_BOUND")
    unchanged(before)
    manifest={"schema":"p196.original196.partial_continuation.parts_manifest.v1",
        "status":"COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION",
        "scope":SCOPE,"repository":"taco-jpg/p196-algorithm","results_prefix":RESULT_PREFIX,
        "candidate_parent":parent,"subject_actual":imported["subject_actual"],
        "export_actual":imported["export_actual"],"plan":plan_pin,"Root_reservation":auth_pin,
        "Root_copy_reservation_commit":auth["Root_copy_reservation_commit"],
        "Root_publication_reservation_commit":auth["Root_publication_reservation_commit"],
        "source_authority":plan["source_authority"],"predecessor":plan["predecessor"],
        "subject_snapshot_manifest":imported["subject_manifest_pin"],
        "verified_artifact":imported["artifact"],"import_receipt":imported["receipt"],
        "disposition":imported["disposition"],"files":files,"file_count":len(files),
        "file_bytes":sum(x["bytes"] for x in files),"unique_part_count":len(cache),
        "part_bytes":PART_BYTES,"complete_plan_before_any_POST":True,
        "later_network_ledgers_excluded_and_always_upload_retained":True,
        "computed_whole_Git_is_not_an_uploaded_blob":True,
        "result_JSON_parsed":False,"subject_calls_in_export":0,
        "proof_acceptance":False,"original196_resolved":False}
    raw=encode(manifest)
    need(len(raw) <= MANIFEST_CAP,"FINAL_MANIFEST_CAP")
    mp=write_new(PUBLICATION.evidence/MANIFEST_NAME,raw)
    ready={"schema":"p196.original196.partial_continuation.prepublication_plan.v1",
        "status":"COMPLETE_MANIFEST_AND_ALL_LOCAL_PARTS_READY_NO_POST",
        "manifest":mp,"cache":[{k:x[k] for k in ("bytes","sha256","git_blob")}
                             for _,x in sorted(cache.items())],
        "planned_blob_POSTs":len(cache)+1,"subject_actual":imported["subject_actual"],
        "export_actual":imported["export_actual"],"Root_reservation":auth_pin,
        "local_part_aliases_only_no_semantic_result_parse":True}
    ready_pin=save(PUBLICATION.evidence/"plan_ready.json",ready)
    need(PUBLICATION.calls == {"GET":0,"blob":0,"tree":0,"commit":0},
         "LOCAL_MANIFEST_PRECEDES_ALL_PUBLICATION_CALLS")
    return {"manifest":manifest,"manifest_raw":raw,"manifest_pin":mp,
            "cache":cache,"ready":ready,"ready_pin":ready_pin}

def publish_prepared_once(prepared, env, parent, auth, auth_pin):
    need(PUBLICATION is not None and not STATE["publication_entered"],"SINGLE_PUBLICATION_ENTRY")
    need(parse(read(PUBLICATION.evidence/"plan_ready.json",prepared["ready_pin"],MANIFEST_CAP)) ==
         prepared["ready"] and
         read(PUBLICATION.evidence/MANIFEST_NAME,prepared["manifest_pin"],MANIFEST_CAP) ==
         prepared["manifest_raw"],"EXACT_COMPLETE_PRENETWORK_PLAN")
    save(PUBLICATION.evidence/"network_claim.json",{
        "status":"ATTEMPTED_CLOSED_NO_RETRY","Root_reservation":auth_pin,
        "Root_publication_reservation_commit":auth["Root_publication_reservation_commit"],
        "manifest":prepared["manifest_pin"],
        "planned_blob_POSTs":len(prepared["cache"])+1,"ref_mutations":0})
    STATE["publication_entered"]=True
    PUBLICATION.deadline=time.monotonic()+900
    signal.alarm(900)
    phase("PUBLICATION_CURRENT_PARENT")
    source=PUBLICATION.api("GET","/git/commits/"+env["candidate_sha"],
        context={"phase":"CURRENT_PARENT","manifest":prepared["manifest_pin"]})
    need(source.get("sha") == env["candidate_sha"] and
         [x["sha"] for x in source["parents"]] == [parent],"EXACT_CURRENT_CANDIDATE_PARENT")
    PUBLICATION.target_absent(source["tree"]["sha"])
    phase("PUBLICATION_COMPLETE_PARTS")
    for git,item in sorted(prepared["cache"].items()):
        raw=read(Path(item["local_path"]),item,PART_BYTES)
        response=PUBLICATION.api("POST","/git/blobs",{
            "content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"},
            {"phase":"PART","part":{k:item[k] for k in ("bytes","sha256","git_blob")},
             "manifest":prepared["manifest_pin"]})
        need(response.get("sha") == git,"EXACT_PUBLISHED_PART")
    phase("PUBLICATION_FROZEN_MANIFEST")
    mp=prepared["manifest_pin"]
    response=PUBLICATION.api("POST","/git/blobs",{
        "content":prepared["manifest_raw"].decode("utf-8"),"encoding":"utf-8"},
        {"phase":"MANIFEST","manifest":mp})
    need(response.get("sha") == mp["git_blob"],"EXACT_PUBLISHED_MANIFEST")
    entries=[{"path":RESULT_PREFIX+"/parts/"+git+".raw",
              "mode":"100644","type":"blob","sha":git} for git in sorted(prepared["cache"])]
    entries.append({"path":RESULT_PREFIX+"/"+MANIFEST_NAME,
                    "mode":"100644","type":"blob","sha":mp["git_blob"]})
    phase("PUBLICATION_TREE")
    tree=PUBLICATION.api("POST","/git/trees",{"base_tree":source["tree"]["sha"],"tree":entries},
        {"phase":"TREE","manifest":mp,"entries":len(entries)})
    need(type(tree.get("sha")) is str and HEX40.fullmatch(tree["sha"]),"EXACT_RESULT_TREE")
    phase("PUBLICATION_COMMIT")
    commit=PUBLICATION.api("POST","/git/commits",{
        "message":"Preserve complete original196 PARTIAL continuation bytes; no proof acceptance",
        "tree":tree["sha"],"parents":[env["candidate_sha"]]},
        {"phase":"COMMIT","manifest":mp,"tree":tree["sha"]})
    need(type(commit.get("sha")) is str and HEX40.fullmatch(commit["sha"]) and
         commit["tree"]["sha"] == tree["sha"] and
         [x["sha"] for x in commit["parents"]] == [env["candidate_sha"]],"EXACT_RESULT_COMMIT")
    pointer={"kind":"ORIGINAL196_PARTIAL_CONTINUATION_POINTER",
        "status":"IMMUTABLE_CONTINUATION_CUSTODY_CREATED_READBACK_PENDING",
        "commit":commit["sha"],"tree":tree["sha"],"parent":env["candidate_sha"],
        "prefix":RESULT_PREFIX,"manifest":mp,"subject_actual":prepared["manifest"]["subject_actual"],
        "export_actual":prepared["manifest"]["export_actual"],
        "disposition":prepared["manifest"]["disposition"],
        "publication_calls":dict(PUBLICATION.calls),"transport_counters":dict(STATE),
        "result_JSON_parsed":False,"proof_acceptance":False,"original196_resolved":False}
    save(PUBLICATION.evidence/"publication_receipt.json",pointer)
    phase("PUBLICATION_COMPLETE")
    print(json.dumps(pointer,separators=(",",":"),sort_keys=True),flush=True)
    return 0

def publish_once():
    global EVIDENCE
    EVIDENCE=new_directory(EXPORT)
    env,parent=plain_actual("publish-continuation")
    phase("EXPORT_CURRENT_CONTROL_ADMISSION")
    plan,auth,plan_pin,auth_pin,before=controls(env,parent)
    imported=import_snapshot_once(env,parent,plan,auth,plan_pin,auth_pin)
    prepared=prepare_network_plan(imported,env,parent,plan,auth,plan_pin,auth_pin,before)
    return publish_prepared_once(prepared,env,parent,auth,auth_pin)

def alarm_failure(_signal,_frame):
    raise CohortError("CURRENT_PHASE_WALL_BOUND_CLOSED_NO_RETRY")

def main():
    need(len(sys.argv) == 2 and sys.argv[1] in ("prepare","publish"),"EXACT_INERT_ENTRY_MODE")
    STATE["mode"]=sys.argv[1]
    signal.signal(signal.SIGALRM,alarm_failure)
    signal.alarm(600)
    try:
        return prepare_once() if sys.argv[1] == "prepare" else publish_once()
    finally:signal.alarm(0)

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        failure={"kind":"ORIGINAL196_PARTIAL_CONTINUATION_PUBLICATION_FAILURE",
            "status":"FAILED_OR_UNKNOWN_CLOSED_NO_RETRY",**safe_error(error),
            "state":dict(STATE),"subject_calls":0,"result_JSON_parsed":False,
            "publication_calls":None if PUBLICATION is None else dict(PUBLICATION.calls),
            "last_request":None if PUBLICATION is None else PUBLICATION.last_request,
            "last_complete_response":None if PUBLICATION is None else PUBLICATION.last_response,
            "complete_local_sources_parts_and_ledgers_retained":True,
            "proof_acceptance":False,"ref_mutations":0,"retry_authorized":False}
        if EVIDENCE is not None:
            try:save(EVIDENCE/"failure.json",failure)
            except Exception:pass
        print(json.dumps(failure,separators=(",",":"),sort_keys=True),flush=True)
        raise SystemExit(1)
