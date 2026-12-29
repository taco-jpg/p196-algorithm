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
PACKAGE_REL="reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/marker_1_3_11_15_parity_refinement_0001/hosted_fresh_trial_0001"
PACKAGE=WORKSPACE/PACKAGE_REL
SCOPE="original196-marker-1-3-11-15-parity-product-hosted-0001"
INPUT_SCOPE="original196-marker-1-3-11-15-parity-product-inputs-0001"
BRANCH="research/41ada-original196-recurrent-product-continuation-hosted-0001"
WORKFLOW=".github/workflows/research-41ada-original196-recurrent-product-continuation-hosted-0001.yml"
OUTPUT=Path("/home/runner/work/_temp/p196-original196-marker-1-3-11-15-parity-product-hosted-0001-output")
MIB=1048576

EXPECTED_INPUTS=parse("[{\"ordinal\":1,\"path\":\"current_candidate.json\",\"relative_path\":\"inputs/current_candidate.json\",\"bytes\":16778407,\"sha256\":\"3e84fe02afebd278b4c3c19cd801f56bbf3ade76ca699ba3763bdaf0982f66b4\",\"git_blob\":null,\"computed_git_blob\":\"12bcc17437b7480109f2429508543cb73b32befb\",\"representation\":\"ORDERED_GIT_PARTS_LOCAL_ASSEMBLY\",\"whole_git_blob_uploaded\":false},{\"ordinal\":2,\"path\":\"physical.json\",\"relative_path\":\"inputs/physical.json\",\"bytes\":93758,\"sha256\":\"de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0\",\"git_blob\":\"95689103424b6400e1a01219aaee900cfab26aed\",\"computed_git_blob\":\"95689103424b6400e1a01219aaee900cfab26aed\",\"representation\":\"WHOLE_GIT_BLOB\",\"whole_git_blob_uploaded\":true}]".encode("utf-8"))
EXPECTED_PREDECESSOR_IDENTITY=parse("{\"bytes\":16778407,\"sha256\":\"3e84fe02afebd278b4c3c19cd801f56bbf3ade76ca699ba3763bdaf0982f66b4\",\"computed_git_blob\":\"12bcc17437b7480109f2429508543cb73b32befb\"}".encode("utf-8"))
EXPECTED_PREDECESSOR_PUBLICATION=parse("{\"commit\":\"03ddf2f9a6c58628dd40e2ec3ba07a47ad334574\",\"tree\":\"90af1c3ebbb5b0f8bf3a39f6f988e514bd73cb02\",\"manifest\":{\"bytes\":176699,\"git_blob\":\"465cfaaaf16088a291a5edd57d39c1c35a98d594\",\"sha256\":\"5db859d745ab234d8cdc63e2757ae7d1fbe4f4fa960c6b8c5e4b64cb5e6af810\"}}".encode("utf-8"))
EXPECTED_PREDECESSOR_LOCATOR=parse("{\"path\":\"predecessor_locator.json\",\"bytes\":22566,\"sha256\":\"5535fb2ad430f99727ee40e76188b454f86fafa61168a019d4be549728522f69\",\"git_blob\":\"eda36fae2099484d77c69edc7372e2fe44fb6020\"}".encode("utf-8"))
EXPECTED_ROOT_DATA=parse("{\"commit\":\"713540575565f8cfead6665fbe10daadb4597666\",\"tree\":\"6ee0ef5c5775e522b62a7f4460e76c06087e6860\",\"source\":{\"bytes\":36194,\"sha256\":\"980281985ffdd00a7326c53a9244d8917643ce924b6acef262a07eebb99fa867\",\"git_blob\":\"6206b2508174e6ca00b84d591cdfb7e9c1c2d793\"},\"schema\":\"p196.root.original196.recurrent_continuation0001.actual_DATA_adoption.v1\",\"status\":\"ROOT_ACCEPTED_EXACT_CURRENT_DATA_AND_COMPLETE_CONFLICT_WITNESS\"}".encode("utf-8"))

EXPECTED_POLICY={"maxResultBytes":33554432,"maxFiniteStates":34992,"maxBuildTransitions":664848,"maxActions":1000000,"maxProductRows":100000,"maxSafetyRows":50000,"maxImplications":100000,"maxForcedSlots":20000,"maxForbiddenSlots":100000,"maxWallMilliseconds":15000,"maxOutputBytes":67108864,"maxConflictSupportRows":10000,"maxRefinementRequests":512}
EXECUTION_POLICY={"startup_Node_limit":1,"trial_Node_limit":1,"factory_limit":1,"trial_limit":1,"fresh_input_parse_limit":2,"current_subject_job_GET_limit":1,"startup_wall_seconds":5,"trial_wall_seconds":20,"startup_CPU_seconds":5,"trial_CPU_seconds":20,"address_space_bytes":8589934592,"stack_bytes":268435456,"file_size_bytes":67108864,"core_bytes":0,"Node_old_space_MiB":4096,"stdout_file_bytes":1048576,"stderr_file_bytes":1048576,"output_bundle_bytes":134217728,"output_files":128,"old_scope_entries":0,"numeric_supplier_calls":0,"compiler_calls":0,"retry_budget":0}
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
    need(plan.get("schema")=="p196.original196.marker_1_3_11_15_parity_hosted0001.plan.v1" and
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
    need(auth.get("schema")=="p196.root.original196.marker_1_3_11_15_parity_hosted0001.reservation.v1" and
         auth.get("status")=="ROOT_RESERVED_ONE_HOSTED_MARKER_1_3_11_15_PARITY0001" and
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
         auth.get("distinct_scope_after_closed_unknown") is True and
         auth.get("source_machine_scope_closed_conflict") is True and
         auth.get("predecessor_Root_DATA_commit")==EXPECTED_ROOT_DATA["commit"] and
         exact(auth.get("predecessor_identity"),EXPECTED_PREDECESSOR_IDENTITY) and
         auth.get("fresh_product_construction_authorized") is True and
         auth.get("old_relations_restored") is False and auth.get("old_counters_restored") is False and
         auth.get("completed_action_replay_authorized") is False,
         "GENUINE_DISTINCT_CURRENT_ROOT_RESERVATION")
    for k in ROOT_FIELDS:
        need(type(auth.get(k)) is str and HEX40.fullmatch(auth[k]),"EXACT_SEPARATE_RESERVATION_FIELDS")
    need(exact(auth.get("execution_policy"),EXECUTION_POLICY) and
         exact(auth.get("publication"),plan.get("publication_runtime_policy")),
         "EXACT_RESERVED_EXECUTION_AND_PUBLICATION_LIMITS")
    required=plan.get("required_runtime_review_fields")
    need(type(required) is dict and required,"CURRENT_TYPED_REVIEW_FIELDS")
    kinds={
      "independent":("p196.independent.original196.marker_1_3_11_15_parity_hosted0001.operations_review.v1",
                     "PASS_ORIGINAL196_MARKER_1_3_11_15_PARITY_HOSTED0001_OPERATIONS_SOURCE_ONLY"),
      "Root":("p196.root.original196.marker_1_3_11_15_parity_hosted0001.operations_adoption.v1",
              "ROOT_ACCEPTED_MARKER_1_3_11_15_PARITY_HOSTED0001_OPERATIONS_PENDING_EXECUTION")}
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
    expected_sources=["source/marker_1_3_11_15_parity_product.mjs","source/run_fresh_trial_once.mjs"]
    need([x["path"] for x in plan["computational_sources"]]==expected_sources and
         all(exact(before[x["path"]],three(x)) for x in plan["computational_sources"]),
         "EXACT_CURRENT_COMPUTATIONAL_SOURCE_SET")
    for name in ("run_hosted.py","hosted_controls.py","source/startup_preflight.mjs",
                 "transport/run_custody.py","transport/product_archive_parts.py",
                 "transport/cohort_common.py","workflow.yml.template"):
        need(name in before,"REQUIRED_RUNTIME_CONTROL_PRESENT")
    physical=EXPECTED_INPUTS[1]
    need(exact(before[physical["relative_path"]],three(physical)),"PHYSICAL_INPUT_BYTES_PROTECTED")
    predecessor=plan.get("predecessor")
    need(type(predecessor) is dict and
         exact(predecessor.get("identity"),EXPECTED_PREDECESSOR_IDENTITY) and
         exact(predecessor.get("publication"),EXPECTED_PREDECESSOR_PUBLICATION) and
         exact(predecessor.get("locator"),EXPECTED_PREDECESSOR_LOCATOR) and
         exact(predecessor.get("Root_DATA_authority"),EXPECTED_ROOT_DATA) and
         predecessor.get("fresh_saturation_required") is True and
         predecessor.get("old_relations_restored") is False and predecessor.get("completed_actions_replayed")==0,
         "EXACT_CURRENT_PREDECESSOR_ADMISSION")
    descriptor=predecessor["locator"]
    need(exact(before[descriptor["path"]],three(descriptor)),"EXACT_LOCATOR_FROZEN_PIN")
    locator=parse(read(PACKAGE/relative(descriptor["path"]),descriptor,MIB))
    need(exact(locator["descriptor"],predecessor["descriptor"]) and
         exact(locator["publication"],predecessor["source_publication"]) and
         locator["descriptor"]["representation"]=="ORDERED_GIT_PARTS" and
         locator["descriptor"]["git_blob"] is None and
         len(locator["descriptor"]["parts"])==65,"COMPLETE_AUTHENTIC_LOCAL_PART_LAYOUT")
    for item in locator["descriptor"]["parts"]:
        name="inputs/predecessor_parts/"+item["git_blob"]+".raw"
        need(exact(before[name],three(item)),"EVERY_PREDECESSOR_PART_PROTECTED")
    authority=plan.get("authority_documents")
    need(type(authority) is list and len(authority)==6 and
         [x["path"] for x in authority]==["reference/Root_constructor_source_API.json",
          "reference/independent_constructor_source_API.json","reference/Root_current_machine_DATA.json",
          "reference/accepted_hosted_donor_Root_operations.json",
          "reference/accepted_hosted_donor_Root_intake.json","reference/closed_trial0001_runtime_loss.json"],
         "EXACT_CURRENT_SOURCE_DATA_DONOR_AND_CLOSED_SCOPE_AUTHORITIES")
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
