#!/usr/bin/env python3
"""Strict current hosted metadata admission; no subject or network entry."""
import hashlib
import os
from pathlib import Path
import sys

HERE=Path(__file__).absolute().parent
COMMON_SHA="6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c"
if hashlib.sha256((HERE/"transport"/"cohort_common.py").read_bytes()).hexdigest()!=COMMON_SHA:
    raise RuntimeError("COMMON_SOURCE_IDENTITY")
sys.path.insert(0,str(HERE/"transport"))
from cohort_common import need,parse,encode,pin,file_pin,read,compare,relative,HEX40,HEX64,pointer

WORKSPACE=Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE_REL="reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/hosted_execution_0002"
PACKAGE=WORKSPACE/PACKAGE_REL
SCOPE="original196-recurrent-product-hosted-0002"
INPUT_SCOPE="original196-recurrent-product-hosted-inputs-0002"
BRANCH="research/41ada-original196-recurrent-product-hosted-0002"
WORKFLOW=".github/workflows/research-41ada-original196-recurrent-product-hosted-0002.yml"
OUTPUT=Path("/home/runner/work/_temp/p196-original196-recurrent-product-hosted-0002-output")
MIB=1048576

EXPECTED_INPUTS=parse("[{\"ordinal\":1,\"path\":\"reachable_transition_table.json\",\"relative_path\":\"inputs/reachable_transition_table.json\",\"bytes\":275858,\"sha256\":\"3f72d4bad4b016d114c32a9f6ea8be7dec03cefb3068fd3677f726fffbf40232\",\"git_blob\":\"5fee9e97660c8cf1d92d93f831d547dac7619ab5\"},{\"ordinal\":2,\"path\":\"reachable_observed_cells.json\",\"relative_path\":\"inputs/reachable_observed_cells.json\",\"bytes\":329545,\"sha256\":\"4a2b9a0d309ec38520a287598abce5d8b6aae6c11c9418fe8898ae69237d8bf3\",\"git_blob\":\"d84b7c13a89b55e04abdc8f3f0578444e9a780e1\"},{\"ordinal\":3,\"path\":\"reachable_state_origins.json\",\"relative_path\":\"inputs/reachable_state_origins.json\",\"bytes\":700560,\"sha256\":\"ff338ca3b9081fa1a3f3fa9aa3c6657e73b4c49ae04e0f8468530886735efcea\",\"git_blob\":\"be3b3ff98affdbde0cc5cb0c8eff2de719074d83\"},{\"ordinal\":4,\"path\":\"physical.json\",\"relative_path\":\"inputs/physical.json\",\"bytes\":93758,\"sha256\":\"de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0\",\"git_blob\":\"95689103424b6400e1a01219aaee900cfab26aed\"}]".encode("utf-8"))

EXPECTED_POLICY={"maxResultBytes":2097152,"maxFiniteStates":17496,"maxBuildTransitions":332424,
 "maxActions":250000,"maxProductRows":100000,"maxSafetyRows":50000,"maxImplications":100000,
 "maxForcedSlots":20000,"maxForbiddenSlots":100000,"maxWallMilliseconds":15000,
 "maxOutputBytes":33554432,"maxConflictSupportRows":10000,"maxRefinementRequests":512}
EXECUTION_POLICY={"startup_Node_limit":1,"trial_Node_limit":1,"factory_limit":1,"trial_limit":1,
 "fresh_input_parse_limit":4,"current_subject_job_GET_limit":1,"startup_wall_seconds":5,
 "trial_wall_seconds":20,"startup_CPU_seconds":5,"trial_CPU_seconds":20,
 "address_space_bytes":8589934592,"stack_bytes":268435456,"file_size_bytes":33554432,
 "core_bytes":0,"Node_old_space_MiB":4096,"stdout_file_bytes":1048576,
 "stderr_file_bytes":1048576,"output_bundle_bytes":67108864,"output_files":128,
 "old_scope_entries":0,"numeric_supplier_calls":0,"compiler_calls":0,"retry_budget":0}
ROOT_FIELDS=["Root_reservation_commit","Root_startup_reservation_commit",
 "Root_input_reservation_commit","Root_trial_reservation_commit",
 "Root_copy_reservation_commit","Root_publication_reservation_commit"]

def exact(a,b):
    return encode(a)==encode(b)

def three(d):
    return {k:d[k] for k in ("bytes","sha256","git_blob")}

def bounded(path,maximum=MIB):
    d=file_pin(path)
    need(d["bytes"]<=maximum,"CONTROL_FILE_LIMIT")
    return read(path,d,maximum),d

def load_controls(parent):
    need(HERE==PACKAGE and type(parent) is str and HEX40.fullmatch(parent),"CURRENT_CONTROL_LOCATION")
    raw,pp=bounded(PACKAGE/"hosted_plan.json")
    need(pp["sha256"]==os.environ.get("P196_HOSTED_PLAN_SHA256"),"EXACT_WORKFLOW_PLAN_PIN")
    plan=parse(raw)
    need(plan.get("schema")=="p196.original196.recurrent_product_hosted0002.plan.v1" and
         plan.get("scope")==SCOPE and
         plan.get("status")=="READY_FOR_SEPARATELY_RESERVED_HOSTED_EXECUTION" and
         plan.get("source_only") is True and plan.get("execution_authorized") is False,
         "FROZEN_INACTIVE_PLAN_REQUIRED")
    need(exact(plan.get("inputs"),EXPECTED_INPUTS) and
         exact(plan.get("mathematical_policy"),EXPECTED_POLICY) and
         exact(plan.get("execution_policy"),EXECUTION_POLICY),"EXACT_CURRENT_POLICIES")
    need(plan.get("Node_version")=="v20.19.0" and
         exact(plan.get("Node_engine_argv"),["--max-old-space-size=4096","--stack_size=262144"]) and
         plan.get("branch")==BRANCH and plan.get("workflow")==WORKFLOW,
         "EXACT_HOST_ENGINE_AND_SCOPE")
    ar,ap=bounded(PACKAGE/"Root_execution_reservation.json")
    need(ap["sha256"]==os.environ.get("P196_HOSTED_RESERVATION_SHA256"),"ROOT_RESERVATION_WORKFLOW_PIN")
    auth=parse(ar)
    need(auth.get("schema")=="p196.root.original196.recurrent_product_hosted0002.reservation.v1" and
         auth.get("status")=="ROOT_RESERVED_ONE_HOSTED_RECURRENT_PRODUCT0002" and
         auth.get("authorized") is True and auth.get("source_only") is False and
         auth.get("scope")==SCOPE and auth.get("operations_commit")==parent and
         auth.get("plan_sha256")==pp["sha256"] and auth.get("branch")==BRANCH and
         auth.get("workflow")==WORKFLOW and auth.get("event")=="push" and
         type(auth.get("attempt")) is int and auth["attempt"]==1 and
         auth.get("one_shot") is True and auth.get("automatic_retry") is False and
         auth.get("prior_scope_reentry") is False and
         auth.get("runtime_projection_authorized") is True and
         auth.get("proof_acceptance") is False and
         auth.get("old_trial_disposition")=="CLOSED_UNKNOWN_OUTPUT_NOT_RECOVERED" and
         auth.get("distinct_scope_after_closed_unknown") is True,
         "GENUINE_DISTINCT_CURRENT_ROOT_RESERVATION")
    for k in ROOT_FIELDS:
        need(type(auth.get(k)) is str and HEX40.fullmatch(auth[k]),"EXACT_SEPARATE_RESERVATION_FIELDS")
    need(exact(auth.get("execution_policy"),EXECUTION_POLICY) and
         exact(auth.get("publication"),plan.get("publication_runtime_policy")),
         "EXACT_RESERVED_EXECUTION_AND_PUBLICATION_LIMITS")
    required=plan.get("required_runtime_review_fields")
    need(type(required) is dict and required,"CURRENT_TYPED_REVIEW_FIELDS")
    kinds={
      "independent":("p196.independent.original196.recurrent_product_hosted0002.operations_review.v1",
                     "PASS_ORIGINAL196_RECURRENT_PRODUCT_HOSTED0002_OPERATIONS_SOURCE_ONLY"),
      "Root":("p196.root.original196.recurrent_product_hosted0002.operations_adoption.v1",
              "ROOT_ACCEPTED_RECURRENT_PRODUCT_HOSTED0002_OPERATIONS_PENDING_EXECUTION")}
    for name,(schema,status) in kinds.items():
        d=auth["review_pins"][name];relative(d["path"])
        need(d["path"]==("independent_operations_review.json" if name=="independent" else
             "Root_operations_adoption.json"),"EXACT_REVIEW_ALIAS")
        review=parse(read(PACKAGE/d["path"],d,MIB))
        need(review.get("schema")==schema and review.get("status")==status and
             review.get("reviewed_commit")==parent and review.get("hosted_plan_sha256")==pp["sha256"] and
             type(review.get("reviewed_fields")) is dict and
             all(k in review["reviewed_fields"] and exact(review["reviewed_fields"][k],v) and
                 k in review and exact(review[k],v) for k,v in required.items()),
             "EXACT_TOP_LEVEL_AND_NESTED_CURRENT_REVIEW")
    before={}
    rows=plan.get("frozen_files")
    need(type(rows) is list and 1<=len(rows)<=128,"FROZEN_FILE_SET")
    for d in rows:
        name=relative(d["path"]);need(name not in before,"UNIQUE_FROZEN_FILE")
        before[name]=compare(file_pin(PACKAGE/name),d)
    expected_sources=["source/hosted_recurrent_product.mjs","source/run_trial_once.mjs"]
    need([x["path"] for x in plan["computational_sources"]]==expected_sources and
         all(exact(before[x["path"]],three(x)) for x in plan["computational_sources"]),
         "EXACT_CURRENT_COMPUTATIONAL_SOURCE_SET")
    for name in ("run_hosted.py","hosted_controls.py","source/startup_preflight.mjs",
                 "transport/run_custody.py","transport/product_archive_parts.py",
                 "transport/cohort_common.py","workflow.yml.template"):
        need(name in before,"REQUIRED_RUNTIME_CONTROL_PRESENT")
    for d in EXPECTED_INPUTS:
        need(exact(before[d["relative_path"]],three(d)),"ALL_CURRENT_INPUT_BYTES_PROTECTED")
    authority=plan.get("authority_documents")
    need(type(authority) is list and len(authority)==3 and
         [x["path"] for x in authority]==["reference/Root_donor_source_API.json",
          "reference/independent_donor_source_API.json","reference/closed_trial0001_runtime_loss.json"],
         "EXACT_DONOR_AND_CLOSED_SCOPE_AUTHORITIES")
    for d in authority:
        need(d["path"] in before and exact(before[d["path"]],three(d)),"AUTHORITY_WHOLE_PIN")
        obj=parse(read(PACKAGE/d["path"],d,MIB))
        need(type(d.get("assertions")) is list and d["assertions"],"CONCRETE_AUTHORITY_SELECTORS")
        for claim in d["assertions"]:
            need(exact(pointer(obj,claim["pointer"]),claim["value"]),"AUTHENTIC_FROZEN_AUTHORITY_SELECTOR")
    wf=read(PACKAGE/"workflow.yml.template",before["workflow.yml.template"],MIB).decode("utf-8")
    for token,value in (("__HOSTED_PLAN_SHA256_PENDING__",pp["sha256"]),
                        ("__ROOT_EXECUTION_RESERVATION_SHA256_PENDING__",ap["sha256"])):
        need(wf.count(token)==1,"EXACT_SINGLE_WORKFLOW_SUBSTITUTION")
        wf=wf.replace(token,value)
    need((WORKSPACE/WORKFLOW).read_bytes()==wf.encode("utf-8"),"EXACT_CONCRETE_WORKFLOW")
    return plan,auth,pp,ap,before
