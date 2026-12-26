#!/usr/bin/env python3
"""Bind the distinct A26 source review. This component cannot authorize or run Lean."""
import argparse, copy, hashlib, json, os, re, stat, sys
from pathlib import Path, PurePosixPath

EXPECTED_INPUTS = {
    "current_source_tuple.json": (442059, "4d62e2bf247c1a7892ca7ba01dc7f6eef60b37fff65b899b1c941a433d2be111"),
    "current_independent_source_review.json": (52633, "d19e08941dd90190fa874afac9ad7c4d21d642eadcfde244cbda5a0ebb25fb07"),
    "original_b3_control_custody.json": (682749, "8d4583767e81da884ad37315fac273aedd2610c0af095799f4126d4fd2eb59aa"),
}
LIMITS = {"cpu_count":1, "threads":1, "address_space_bytes":2147483648,
          "stage_wall_seconds":30, "cumulative_native_seconds":120,
          "cleanup_total_seconds":10, "stack_bytes":67108864}
SCOPE = {"historical_accepted_input_metadata_rows":181, "historical_base_rows":178,
         "historical_accepted_marker_rows":3, "new_modules":2, "public_endpoints":2,
         "explicit_audit_arguments":[11,14], "new_native_stages":6,
         "old_dependency_builds":0, "old_dependency_replays":0}
SELECTED = {
    "sources/ZeroGapEmptyCollarOneJointRelation.lean": (22817, "a26a92a4ea8e6b018fe0da30b8001dd4c6e6b84290de89ad79980818565397f4"),
    "sources/ActualFirstHitMarkerOneJointRelation.lean": (9391, "1250ef290bde17509a8c8c2f91d30892220be82d57cf55443e10203b3e4b0a90"),
    "audits/physical_ImportedAudit.lean": (1510, "992f79b6e3e9d391c99bca38de6c21f3bf5df7368a2944c92ae684f321897f02"),
    "audits/actual_ImportedAudit.lean": (4838, "219e61a183cfc06f50fa5f0bb868ad76624346bcf9d54ef08c41f499e3b0f654"),
}
FUTURE_KEYS = {"current_source_allocation", "current_source_publication",
               "current_controller", "current_manifest", "current_control_review",
               "current_claim", "current_host_admission", "fresh_census",
               "serialized_predecessor", "final_grant"}
LAYER_KEYS = {"schema", "status", "source_owner", "executor_owner", "executor_fence",
              "inputs", "scope", "limits", "selected", "public_interfaces",
              "private_delta", "historical_review", "future_current"}
OLD_MISSING_REVIEW = "0ae410e1cc57d0796956adbf59c09dd4451c95370c426e9dffa73e4df9220a59"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2)+"\n").encode()

def deny_process_and_network():
    def guard(event, args):
        if event.startswith(("subprocess.", "socket.", "ctypes.")) or event in {
            "os.system", "os.posix_spawn", "os.posix_spawnp", "os.fork",
            "os.forkpty", "os.exec", "os.spawn"}:
            raise RuntimeError("SOURCE_LAYER_FORBIDDEN_OPERATION:"+event)
    sys.addaudithook(guard)

def regular_bytes(path, expected_bytes, expected_sha):
    need(path.is_absolute() and path.resolve()==path, "ABSOLUTE_NO_LINK_INPUT")
    fd=os.open(path, os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,"rb") as stream:
        before=os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size==expected_bytes,
             "EXACT_REGULAR_INPUT_SIZE")
        raw=stream.read(expected_bytes+1)
        after=os.fstat(stream.fileno())
    need((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==
         (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns),
         "INPUT_CHANGED_DURING_READ")
    need(len(raw)==expected_bytes and digest(raw)==expected_sha, "EXACT_INPUT_DIGEST")
    return raw

def full_members(capsule, expected_count):
    rows=capsule["files"]
    need(isinstance(rows,list) and len(rows)==expected_count, "EXACT_COMPLETE_MEMBER_COUNT")
    result={}
    for row in rows:
        name=row["path"]
        need(isinstance(name,str) and bool(PurePosixPath(name).parts)
             and str(PurePosixPath(name))==name and not PurePosixPath(name).is_absolute()
             and "\\" not in name and all(p not in {".",".."} for p in PurePosixPath(name).parts)
             and name not in result, "UNIQUE_CANONICAL_RELATIVE_MEMBER")
        need(row.get("encoding")=="utf-8" and isinstance(row.get("content"),str),
             "COMPLETE_UTF8_MEMBER_REQUIRED")
        raw=row["content"].encode()
        need(len(raw)==row["bytes"] and digest(raw)==row["sha256"], "MEMBER_BYTE_IDENTITY")
        result[name]=row
    return result

def validate_source_layer(layer, input_root):
    need(set(layer)==LAYER_KEYS, "EXACT_SOURCE_LAYER_FIELDS")
    need(layer["schema"]=="manager231-r88-a26-inactive-source-context-v1"
         and layer["status"]=="INACTIVE_SOURCE_CONTEXT_NO_NATIVE_AUTHORITY",
         "INACTIVE_SOURCE_CONTEXT_ONLY")
    need(layer["source_owner"]==88 and layer["executor_owner"]==231
         and layer["executor_fence"]==6, "DECLARED_SOURCE_AND_EXECUTOR_SCOPE")
    need(layer["scope"]==SCOPE and layer["limits"]==LIMITS, "EXACT_SCOPE_AND_LIMITS")
    need(set(layer["future_current"])==FUTURE_KEYS
         and all(v is None for v in layer["future_current"].values()),
         "FUTURE_AUTHORITY_NOT_FABRICATED")
    need(layer["historical_review"]=={
        "sha256":OLD_MISSING_REVIEW, "recovered":False,
        "current_review_is_distinct":True}, "HISTORICAL_REVIEW_NOT_RELABELLED")
    expected_pins={name:{"bytes":v[0],"sha256":v[1]} for name,v in EXPECTED_INPUTS.items()}
    need(layer["inputs"]==expected_pins, "EXACT_CURRENT_AND_HISTORICAL_INPUT_PINS")
    raw={name:regular_bytes(input_root/name,*pin) for name,pin in EXPECTED_INPUTS.items()}
    objects={name:json.loads(body) for name,body in raw.items()}
    tuple_obj=objects["current_source_tuple.json"]
    review=objects["current_independent_source_review.json"]
    original=objects["original_b3_control_custody.json"]
    members=full_members(tuple_obj,24)
    old_members=full_members(original,40)
    need(review["schema"]=="manager231-r88-A26-new-independent-source-review-v1"
         and review["status"]=="PASS_NEW_A26_SOURCE_SCOPE_DELTA_NOT_COMPILED_NOT_AUTHORIZED"
         and review["review_kind"]=="DISTINCT_NEW_REVIEW_NOT_RECOVERY_OR_REPLACEMENT_OF_0ae"
         and review["check_count"]==len(review["checks"])==153
         and all(x["passed"] is True for x in review["checks"])
         and review["failed_checks"]==0 and review["blockers"]==[]
         and review["rejection_count"]==len(review["rejections"])==31
         and all(x["rejected"] is True for x in review["rejections"]),
         "COMPLETE_DISTINCT_CURRENT_SOURCE_REVIEW")
    need(review["native_calls"]==0 and review["new_acceptance"]==0
         and review["executable_guard_checks_completed"] is False,
         "SOURCE_REVIEW_NOT_NATIVE_OR_CONTROLLER_REVIEW")
    need(review["input_tuple"]["bytes"]==EXPECTED_INPUTS["current_source_tuple.json"][0]
         and review["input_tuple"]["sha256"]==EXPECTED_INPUTS["current_source_tuple.json"][1],
         "REVIEW_BINDS_COMPLETE_CURRENT_TUPLE")
    selected={name:{"bytes":v[0],"sha256":v[1]} for name,v in SELECTED.items()}
    need(layer["selected"]==selected, "EXACT_TWO_SOURCES_AND_FULL_AUDITS")
    for name,(count,sha) in SELECTED.items():
        need(members[name]["bytes"]==count and members[name]["sha256"]==sha,
             "SELECTED_TUPLE_SOURCE:"+name)
    expected_interfaces=[{
        "module":x["module"], "theorem":x["theorem"],
        "explicit_argument_count":x["explicit_argument_count"],
        "explicit_arguments":x["explicit_arguments"],
        "complete_source_type":x["complete_source_type"],
        "complete_original_audit_type":x["complete_original_audit_type"],
        "type_tokens_sha256":x["type_tokens_sha256"],
        "imports":x["imports"],
    } for x in review["endpoints"]]
    need(layer["public_interfaces"]==expected_interfaces
         and [x["explicit_argument_count"] for x in expected_interfaces]==[11,14],
         "UNCHANGED_FULL_PUBLIC_TYPES_NOT_COUNTS_ALONE")
    for x in review["endpoints"]:
        need(members[x["source"]["path"]]["sha256"]==x["source"]["sha256"]
             and members[x["audit"]["path"]]["sha256"]==x["audit"]["sha256"]
             and x["complete_source_type"]==x["complete_original_audit_type"],
             "SOURCE_AUDIT_FULL_TYPE_JOIN")
    delta_record=members["EXACT_PRIVATE_BODY_DELTA.json"]
    need(layer["private_delta"]=={"bytes":delta_record["bytes"],"sha256":delta_record["sha256"]},
         "EXACT_PRIVATE_DELTA_PIN")
    delta=json.loads(delta_record["content"])
    need(delta==review["private_delta"] and delta["private_theorem"]=="one_tail_finite"
         and delta["forward_substitutions"]==delta["inverse_substitutions"]==1,
         "SOLE_REVIEWED_PRIVATE_BODY_CHANGE")
    before=members["evidence/a26/b3_source.lean"]["content"].encode()
    after=members["sources/ZeroGapEmptyCollarOneJointRelation.lean"]["content"].encode()
    old=delta["before_block"].encode();new=delta["after_block"].encode()
    need(before.count(old)==after.count(new)==1 and before.replace(old,new,1)==after
         and after.replace(new,old,1)==before, "WHOLE_SOURCE_EXACT_FORWARD_AND_INVERSE")
    start=delta["before_start_byte"]
    need(start==delta["after_start_byte"] and before[:start]==after[:start]
         and before[start+len(old):]==after[start+len(new):],
         "UNCHANGED_COMPLETE_PREFIX_AND_SUFFIX")
    manifest_record=old_members["original_controls/b3_followon_preparation/packet/manifest.json"]
    need(manifest_record["sha256"]=="3df4b3218bbccf2b8d8847968b10fda954afb5ba3fd5f7e2cd6e774177c8fafa",
         "ORIGINAL_B3_MANIFEST_PRESERVED")
    baseline=json.loads(manifest_record["content"])
    need(baseline["limits"]==LIMITS
         and old_members["original_controls/b3_followon_preparation/packet/bounded_stage.py"]["sha256"]==
         "6a4dafcb729b0f4648007b39e5f7100e5c8209a77647b7ebe624bb5677fa8154",
         "ORIGINAL_NATIVE_ENGINE_AND_LIMITS_UNCHANGED")
    need(baseline["targets"][3]["source"]["sha256"]==digest(before)
         and baseline["targets"][3]["audit"]["sha256"]==SELECTED["audits/physical_ImportedAudit.lean"][1]
         and baseline["targets"][4]["source"]["sha256"]==SELECTED["sources/ActualFirstHitMarkerOneJointRelation.lean"][1]
         and baseline["targets"][4]["audit"]["sha256"]==SELECTED["audits/actual_ImportedAudit.lean"][1],
         "B3_TO_A26_EXACT_SOURCE_AUDIT_LINEAGE")
    donors=json.loads(members["RECORDED_IMPORT_DONOR_BOUNDARIES.json"]["content"])
    need(donors["historical_input_count"]==181 and donors["historical_base_count"]==178
         and donors["historical_marker_additions"]==3, "ORIGINAL_INPUT_METADATA_BOUNDARY")
    return {
        "schema":"manager231-r88-a26-source-context-validation-result-v1",
        "status":"PASS_INACTIVE_SOURCE_CONTEXT_NOT_CONTROLLER_OR_NATIVE_READINESS",
        "source_mathematical_credit":88, "declared_future_executor":231,
        "declared_future_fence":6, "actual_current_lease_verified":False,
        "scope":SCOPE, "limits":LIMITS, "selected":selected,
        "complete_public_interfaces":expected_interfaces,
        "whole_source_inverse_verified":True,
        "historical_b3_manifest_sha256":manifest_record["sha256"],
        "historical_0ae_recovered":False, "current_review_is_distinct":True,
        "native_engine_sha256":"6a4dafcb729b0f4648007b39e5f7100e5c8209a77647b7ebe624bb5677fa8154",
        "accepted_objects_opened":0, "native_calls":0, "service_calls":0,
        "provider_acquisitions":0, "new_mathematical_acceptance":0,
        "current_host_admission":None, "current_source_allocation":None,
        "current_native_controller":None, "final_grant":None,
    }

def write_new(path, value):
    raw=canonical(value)
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    return {"path":str(path),"bytes":len(raw),"sha256":digest(raw)}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--input-root",type=Path,required=True)
    ap.add_argument("--layer",type=Path,required=True)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--negative-cases",action="store_true")
    args=ap.parse_args()
    deny_process_and_network()
    layer=json.loads(args.layer.read_bytes())
    result=validate_source_layer(layer,args.input_root)
    rejected=[]
    if args.negative_cases:
        cases=[]
        def case(name,change):
            altered=copy.deepcopy(layer);change(altered);cases.append((name,altered))
        case("historical_review_relabel",lambda x:x["historical_review"].update(recovered=True))
        case("current_review_replaced_by_old0ae",lambda x:x["inputs"]["current_independent_source_review.json"].update(sha256=OLD_MISSING_REVIEW))
        case("source_count_widened",lambda x:x["scope"].update(new_modules=3))
        case("accepted_input_count_widened",lambda x:x["scope"].update(historical_accepted_input_metadata_rows=182))
        case("old_dependency_replay",lambda x:x["scope"].update(old_dependency_replays=1))
        case("resource_limit_raised",lambda x:x["limits"].update(stage_wall_seconds=31))
        case("fabricated_source_allocation",lambda x:x["future_current"].update(current_source_allocation=1))
        case("fabricated_final_grant",lambda x:x["future_current"].update(final_grant={"status":"AUTHORIZED"}))
        case("wrong_current_executor",lambda x:x.update(executor_owner=85))
        case("partial_public_type",lambda x:x["public_interfaces"][0].update(complete_source_type="False"))
        case("missing_companion_premise",lambda x:x["public_interfaces"][1]["explicit_arguments"].pop())
        case("old_b3_source_selected",lambda x:x["selected"]["sources/ZeroGapEmptyCollarOneJointRelation.lean"].update(sha256="b3efec561eb13ab474ed6176cb6c5caac48fa287ecd06fb6c4a953d67241e612",bytes=22534))
        for name,altered in cases:
            try:
                validate_source_layer(altered,args.input_root)
            except ValueError as exc:
                rejected.append({"name":name,"rejected":True,"message":str(exc)})
            else:
                raise AssertionError("Counterexample accepted:"+name)
    result["negative_cases"]=rejected
    result["negative_case_count"]=len(rejected)
    pin=write_new(args.output,result)
    print(json.dumps({"status":result["status"],"negative_case_count":len(rejected),
                      "native_calls":0,"result":pin}))
if __name__=="__main__":
    main()
