#!/usr/bin/env python3
"""Reuse the accepted514 bytes already present in the original38 work directory.
This adapter copies exact accepted source/object files and verifies metadata.
It never opens an archive, compiles a source, replays an object, or adds acceptance.
"""
import argparse,hashlib,importlib.util,json
from pathlib import Path,PurePosixPath

HERE=Path(__file__).resolve().parent
BASE=HERE
CONFIG_SHA="2f977556d502a47b236d6d0d7bcbabeae979a292120279143269579684eb1db4"
CORE509_SHA="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730"
CORE514_SHA="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a"
GATE_SHA="0e652d0193f8ae226079beb76fec09a6bddc3ee129bd662f923e922736d85b4d"
ORIGINAL_BINDINGS_SHA="e29b23e5528a7ecfbb020d289f3d6af52e7a5a3e80c566d74af5abba782d901d"
ARTIFACT_ID=17868812239
ARTIFACT_SHA="8e2657ed0dc78e2faa7cdc772889ed962d2eacfbdf8ea6abc88e14022a366c96"
ARTIFACT_BYTES=200608910
CHECKPOINT_KIND="ORIGINAL38_EXTRACTED_WORK_DIRECTORY"
PARSER_RELATIVE="helpers/lean_source.py"
BUILDER_RELATIVE="helpers/build.py"
FIELDS=["module","source_sha256","object_sha256","imports"]

def bootstrap_pin(path,wanted,size=None):
    p=Path(path)
    if not p.is_file() or p.is_symlink():
        raise ValueError("Frozen control is not a regular file: "+str(p))
    raw=p.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=wanted or (size is not None and len(raw)!=size):
        raise ValueError("Frozen control differs: "+str(p))
    return raw

CONFIG=json.loads(bootstrap_pin(HERE/"cohort_binding.json",CONFIG_SHA))
for _relative,_pin in CONFIG["evidence_files"].items():
    bootstrap_pin(HERE/_relative,_pin["sha256"],_pin["bytes"])
_spec=importlib.util.spec_from_file_location("p196_accepted514_history_helpers",HERE/"helpers/cohort_history.py")
history_helpers=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(history_helpers)
helpers=history_helpers.helpers
prior=helpers
original=helpers.original
sha,digest,require,pinned=helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp=helpers.put,helpers.atomic_json,helpers.timestamp
validate_imports=helpers.validate_imports
BUILD_SHA,PARSER_SHA,LIMITS=helpers.BUILD_SHA,helpers.PARSER_SHA,helpers.LIMITS
LEAN_SHA,CHECKER_SHA=helpers.LEAN_SHA,helpers.CHECKER_SHA
COHORT=CONFIG["original38"]
require(CONFIG["schema"]=="p196-exact514-original38-directory-bindings/v1"
        and CONFIG["accepted_count"]==514 and CONFIG["previous_count"]==509
        and CONFIG["core509_sha256"]==CORE509_SHA and CONFIG["core514_sha256"]==CORE514_SHA
        and CONFIG["authority_sha256"]==ORIGINAL_BINDINGS_SHA
        and COHORT["gate_sha256"]==GATE_SHA and COHORT["gate_body_available"] is True
        and COHORT["artifact"]=={"id":ARTIFACT_ID,"sha256":ARTIFACT_SHA,"bytes":ARTIFACT_BYTES}
        and (COHORT["selected_modules"],COHORT["selected_endpoints"],len(COHORT["passed"]),
             COHORT["passed_endpoints"],COHORT["failed_count"],COHORT["blocked_count"])==(41,97,5,13,3,33)
        and COHORT["whole_gate_passed"] is False
        and CONFIG["resource_limits_changed"] is False
        and CONFIG["accepted_proofs_to_compile_in_prepare"]==CONFIG["accepted_objects_to_replay"]==
            CONFIG["archive_reads_in_prepare"]==CONFIG["restoration_calls_in_prepare"]==0,
        "Original38 direct-reuse scope differs")

def json_pin(path,wanted):
    return json.loads(pinned(path,wanted))

def evidence_pins():
    result={n:p["sha256"] for n,p in CONFIG["evidence_files"].items()}
    result["cohort_binding.json"]=CONFIG_SHA
    result["intake_reuse514.py"]=sha(__file__)
    return result

def safe_name(value):
    require(isinstance(value,str) and value and "\\" not in value and "\0" not in value,
            "Unsafe relative path")
    rel=PurePosixPath(value)
    require(not rel.is_absolute() and rel.as_posix()==value
            and all(p not in ("",".","..") for p in rel.parts),"Unsafe relative path")
    return rel

def no_symlink_ancestors(value):
    path=Path(value).absolute()
    require(path.anchor=="/" and ".." not in path.parts,"Noncanonical local path")
    for p in [path,*path.parents]:
        require(not p.is_symlink(),"Symlink in input/output ancestry")
    return path

def local_bytes(root,relative,pin):
    path=root
    for component in safe_name(relative).parts:
        path=path/component
        require(not path.is_symlink(),"Input contains a symlink")
    require(path.is_file() and root in path.resolve().parents,
            "Input member is not an internal regular file")
    require(type(pin["bytes"]) is int and pin["bytes"]>=0
            and path.stat().st_size==pin["bytes"],"Input member size differs")
    return pinned(path,pin["sha256"])

def accepted_rows(work=None):
    rows=json_pin(HERE/"accepted514_manifest.json",CONFIG["accepted_manifest_sha256"])
    core=json_pin(HERE/"accepted514_core.json",CORE514_SHA)
    prior_core=json_pin(HERE/"accepted509_core.json",CORE509_SHA)
    authority=json_pin(HERE/"original_completion38_bindings.json",ORIGINAL_BINDINGS_SHA)
    report=json_pin(HERE/"independent_acceptance.json",CONFIG["acceptance_report_sha256"])
    gate=json_pin(HERE/"original38_gate.json",GATE_SHA)
    manifest=json_pin(HERE/"original38_source_manifest.json",COHORT["source_manifest_sha256"])
    outcomes=json_pin(HERE/"original38_outcomes.json",CONFIG["outcomes_sha256"])
    project=lambda rs:[{k:r[k] for k in FIELDS} for r in rs]
    require(len(rows)==514 and len({r["module"] for r in rows})==514
            and project(rows)==core["pairs"] and project(rows[:509])==prior_core["pairs"]
            and [r["module"] for r in rows[509:]]==COHORT["passed"]
            and core["original_gate_receipt_sha256"]==GATE_SHA
            and core["whole_original_gate_passed"] is False
            and core["original_run_id"]==COHORT["run_id"]
            and core["original_job_id"]==COHORT["job_id"]
            and core["original_controller_commit"]==COHORT["head_sha"]
            and core["original_artifact_sha256"]==ARTIFACT_SHA,
            "Exact514 ordered acceptance identity differs")
    require(authority["accepted_core_sha256"]==CORE514_SHA
            and authority["accepted_manifest_sha256"]==CONFIG["accepted_manifest_sha256"]
            and authority["passed_modules"]==COHORT["passed"]
            and authority["failed_modules"]==COHORT["failed"]
            and authority["blocked_modules"]==COHORT["blocked"]
            and authority["gate_sha256"]==GATE_SHA
            and authority["assessment"]["report_sha256"]==CONFIG["acceptance_report_sha256"]
            and authority["assessment"]["validator_sha256"]==CONFIG["executed_validator_sha256"]
            and authority["assessment"]["validator_bindings_sha256"]==report["bindings_sha256"]
            and report["bindings_sha256"]==CONFIG["evidence_files"]["acceptance_validator_bindings.json"]["sha256"]
            and authority["assessment"]["context_sha256"]==CONFIG["original_context_sha256"]
            and authority["assessment"]["receipt_index_sha256"]==CONFIG["receipt_index_sha256"]
            and authority["whole_original_gate_passed"] is False,
            "Preserved original38 authority differs")
    require(report["status"]=="PASS" and report["check_count"]==1907
            and report["accepted_count"]==514 and report["previous_pairs_unchanged"]==509
            and report["new_passes"]==5 and report["new_endpoint_audits"]==13
            and report["failed"]==3 and report["blocked"]==33
            and report["accepted_core_sha256"]==CORE514_SHA
            and report["accepted_manifest_sha256"]==CONFIG["accepted_manifest_sha256"]
            and report["validator_sha256"]==CONFIG["executed_validator_sha256"]
            and report["context_sha256"]==CONFIG["original_context_sha256"]
            and report["receipt_index_sha256"]==CONFIG["receipt_index_sha256"]
            and report["run_id"]==COHORT["run_id"] and report["job_id"]==COHORT["job_id"]
            and report["head_sha"]==COHORT["head_sha"]
            and report["original_artifact_sha256"]==ARTIFACT_SHA
            and report["whole_original_gate_passed"] is False
            and report["source_compilations"]==report["object_replays"]==
                report["endpoint_audits_executed"]==report["network_calls"]==0,
            "Original evidence-only acceptance report differs")
    require(gate["status"]=="FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["accepted_object_pairs_unchanged"]==509
            and gate["accepted_dependency_compilations_in_this_gate"]==
                gate["accepted_dependency_replays"]==0
            and gate["new_objects_checked"]==5 and gate["endpoint_audits_checked"]==13
            and gate["failed_modules"]==COHORT["failed"]
            and gate["blocked_modules"]==COHORT["blocked"]
            and gate["plan_sha256"]==COHORT["plan_sha256"]
            and gate["intake_receipt_sha256"]==COHORT["intake_sha256"]
            and len(gate["targets"])==41 and gate["requested_endpoint_audits"]==97
            and outcomes["selected"]==41 and outcomes["passed"]==5
            and outcomes["failed"]==3 and outcomes["blocked"]==33
            and outcomes["incomplete"]==outcomes["not_reached"]==0,
            "Original failed/blocked partition differs")
    targets={r["module"]:r for r in gate["targets"]}
    manifest_targets={r["module"]:r for r in manifest["targets"]}
    require([r["module"] for r in gate["targets"] if r["status"]=="PASSED"]==COHORT["passed"]
            and [r["module"] for r in outcomes["targets"] if r["accepted"]]==COHORT["passed"],
            "Original individual-pass order differs")
    for i,row in enumerate(rows):
        require(isinstance(row["module"],str) and original.MODULE_RE.fullmatch(row["module"]),
                "Invalid accepted module name")
        rel=row["module"].replace(".","/")
        require(row["source_relative"]==rel+".lean" and row["object_relative"]==rel+".olean",
                "Canonical accepted path differs")
        if i>=509:
            rec=targets[row["module"]];src=manifest_targets[row["module"]]
            acc=row["original_acceptance"]
            require(rec["status"]=="PASSED"
                    and rec["source_sha256"]==src["source_sha256"]==row["source_sha256"]
                    and rec["object_sha256"]==row["object_sha256"]
                    and src["imports"]==row["imports"]
                    and acc["kind"]=="hosted38_individual_pass"
                    and acc["gate_receipt_sha256"]==GATE_SHA
                    and acc["run_id"]==COHORT["run_id"] and acc["job_id"]==COHORT["job_id"]
                    and acc["builder_receipt_sha256"]==rec["builder_receipt_sha256"]
                    and acc["endpoints"]==rec["endpoints"]
                    and acc["imported_audit_log_sha256"]==rec["imported_endpoint_audit"]["log_sha256"]
                    and acc["axioms"]==rec["imported_endpoint_axioms"],
                    "Original38 accepted row/source/receipt projection differs")
    require(not (set(COHORT["failed"]+COHORT["blocked"]) & {r["module"] for r in rows}),
            "Unaccepted original38 target entered exact514")
    return rows

def payload_pins(rows):
    index=json_pin(HERE/"accepted514_source_object_index.json",CONFIG["payload_index_sha256"])
    require(index["accepted_count"]==514 and len(index["pairs"])==514
            and index["artifact"]["id"]==ARTIFACT_ID
            and index["artifact"]["sha256"]==ARTIFACT_SHA
            and index["artifact"]["size_in_bytes"]==ARTIFACT_BYTES,
            "Original38 accepted payload index differs")
    files={}
    for row,entry in zip(rows,index["pairs"]):
        require(entry["module"]==row["module"],"Payload order differs")
        for kind in ["source","object"]:
            name="lean/"+row[kind+"_relative"];pin=entry[kind]
            require(pin["member"]=="new_proof_gate/"+name
                    and pin["sha256"]==row[kind+"_sha256"]
                    and type(pin["bytes"]) is int and pin["bytes"]>0,
                    "Payload member/hash/size differs")
            files[name]={"sha256":pin["sha256"],"bytes":pin["bytes"]}
    require(len(files)==1028 and sum(p["bytes"] for p in files.values())==301469792,
            "Exact514 payload count/size differs")
    return files

def source_directory_records(directory):
    directory=no_symlink_ancestors(directory)
    require(directory.is_dir(),"Original38 source work directory is absent")
    raw={name:local_bytes(directory,name,pin) for name,pin in CONFIG["original_work_records"].items()}
    gate=json.loads(raw["new_target_gate/receipt.json"])
    plan=json.loads(raw["plan.json"]);intake=json.loads(raw["intake.json"])
    prior_rows=json.loads(raw["accepted509.json"])
    project=lambda rs:[{k:r[k] for k in FIELDS} for r in rs]
    prior_core=json_pin(HERE/"accepted509_core.json",CORE509_SHA)
    require(gate==json_pin(HERE/"original38_gate.json",GATE_SHA)
            and plan["work"]==COHORT["original_work_path"]
            and plan["root"]==COHORT["original_work_path"]+"/lean"
            and plan["controller_sha256"]==COHORT["runner_sha256"]
            and plan["source_commit"]==COHORT["source_commit"]
            and plan["source_tree"]==COHORT["source_tree"]
            and plan["target_manifest_sha256"]==COHORT["source_manifest_sha256"]
            and plan["registry_sha256"]==COHORT["registry_sha256"]
            and plan["core509_sha256"]==CORE509_SHA
            and plan["intake_receipt_sha256"]==COHORT["intake_sha256"]
            and plan["accepted_source_compilations"]==plan["accepted_object_replays"]==0
            and plan["accepted_to_restore"]==[]
            and plan["accepted"]==prior_rows
            and project(prior_rows)==prior_core["pairs"]
            and intake["observed_core_sha256"]==CORE509_SHA
            and intake["reused_pair_count"]==509
            and intake["accepted_source_compilations"]==intake["accepted_object_replays"]==0
            and plan["trusted_build_sha256"]==BUILD_SHA
            and plan["limits"]==LIMITS
            and plan["tools"]["lean_sha256"]==LEAN_SHA
            and plan["tools"]["checker_sha256"]==CHECKER_SHA,
            "Pinned original38 directory metadata differs")
    return raw

def check_context(root,rows,parser):
    require(root.is_dir() and not root.is_symlink(),"Accepted context root differs")
    for path in root.rglob("*"):
        require(not path.is_symlink(),"Symlink in accepted context")
    names={r["module"] for r in rows}
    for row in rows:
        source_path,object_path=root/row["source_relative"],root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                "Exact514 context must contain copied original bytes")
        raw=pinned(source_path,row["source_sha256"])
        validate_imports(parser,raw,row["imports"])
        pinned(object_path,row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".","/")+".olean")).exists(),
                "Unaccepted original38 target entered exact514")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            =={r["object_relative"] for r in rows},"Unexpected object in accepted514 context")

def intake_fields():
    return {"schema":"p196-exact514-original38-directory-reuse-intake/v1",
        "status":"EXACT514_REUSED_ZERO_PROOF_EXECUTION_IN_PREPARE",
        "checkpoint_kind":CHECKPOINT_KIND,
        "prior_artifact_id":ARTIFACT_ID,"prior_artifact_sha256":ARTIFACT_SHA,
        "prior_artifact_bytes":ARTIFACT_BYTES,
        "artifact_fields_meaning":"ORIGINAL38_ZIP_ORIGIN_ONLY_NO_ARCHIVE_READ",
        "previously_accepted_pair_count":509,"reused_pair_count":514,
        "individual_original_passes_reused":5,"individual_original_endpoint_audits":13,
        "prior_whole_gate_passed":False,"prior_gate_receipt_sha256":GATE_SHA,
        "original_gate_body_available":True,"original_acceptance_reexecuted":False,
        "original_failure_counts_preserved":{"failed":3,"blocked":33},
        "original_run_id":COHORT["run_id"],"original_job_id":COHORT["job_id"],
        "original_head_sha":COHORT["head_sha"],
        "original_intake_sha256":COHORT["intake_sha256"],"original_plan_sha256":COHORT["plan_sha256"],
        "previous_core_sha256":CORE509_SHA,"observed_core_sha256":CORE514_SHA,
        "authority_sha256":ORIGINAL_BINDINGS_SHA,"acceptance_report_sha256":CONFIG["acceptance_report_sha256"],
        "executed_acceptance_validator_sha256":CONFIG["executed_validator_sha256"],
        "original_context_sha256":CONFIG["original_context_sha256"],
        "original_receipt_index_sha256":CONFIG["receipt_index_sha256"],
        "payload_index_sha256":CONFIG["payload_index_sha256"],
        "source_object_files":1028,"source_object_bytes":301469792,
        "original_work_records":CONFIG["original_work_records"],
        "cohort_binding_sha256":CONFIG_SHA,"controller_sha256":sha(__file__),
        "lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,
        "trusted_build_sha256":BUILD_SHA,"parser_sha256":PARSER_SHA,
        "parser_relative_path":"evidence/"+PARSER_RELATIVE,"limits":LIMITS,
        "accepted_source_compilations":0,"accepted_object_replays":0,
        "new_source_compilations":0,"new_object_replays":0,"endpoint_audits_executed":0,
        "archive_reads":0,"restoration_calls":0,"historical_receipt_reaudits":False,
        "new_mathematical_credit":False,"target_cohort":None}

def prepare(args):
    work=no_symlink_ancestors(args.work)
    checkpoint=no_symlink_ancestors(args.artifact)
    require(checkpoint.is_dir(),"Expected the existing original38 work directory")
    for frozen in [HERE.resolve(),checkpoint]:
        require(work!=frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    require(not work.exists(),"Intake work must be fresh")
    metadata=source_directory_records(checkpoint)
    rows=accepted_rows();files=payload_pins(rows)
    original_root=checkpoint/"lean"
    require(original_root.is_dir() and not original_root.is_symlink(),"Original38 lean root differs")
    for path in original_root.rglob("*"):
        require(not path.is_symlink(),"Original38 lean directory contains a symlink")
    require({p.relative_to(original_root).as_posix() for p in original_root.rglob("*.olean")}
            =={r["object_relative"] for r in rows},"Original38 active object inventory differs")
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution_in_prepare":False})
    try:
        parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted514_parser")
        root=work/"lean";root.mkdir()
        for row in rows:
            source_name="lean/"+row["source_relative"]
            object_name="lean/"+row["object_relative"]
            raw=local_bytes(checkpoint,source_name,files[source_name])
            validate_imports(parser,raw,row["imports"])
            obj=local_bytes(checkpoint,object_name,files[object_name])
            put(root/row["source_relative"],raw)
            put(root/row["object_relative"],obj)
        put(work/"trusted_build.py",pinned(HERE/BUILDER_RELATIVE,BUILD_SHA))
        check_context(root,rows,parser)
        for relative,wanted in evidence_pins().items():
            put(work/"evidence"/relative,pinned(HERE/relative,wanted))
        for relative,raw in metadata.items():
            require(local_bytes(checkpoint,relative,CONFIG["original_work_records"][relative])==raw,
                    "Original38 metadata changed during reuse")
            put(work/"evidence/original38"/relative,raw)
        put(work/"accepted514.json",pinned(HERE/"accepted514_manifest.json",CONFIG["accepted_manifest_sha256"]))
        intake=intake_fields()
        intake.update(created_utc=timestamp(),accepted_manifest_sha256=sha(work/"accepted514.json"),
                      original_source_directory=str(checkpoint))
        atomic_json(work/"intake.json",intake)
        atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
            "intake_receipt_sha256":sha(work/"intake.json"),
            "accepted_manifest_sha256":sha(work/"accepted514.json"),"exact_reused_pairs":514,
            "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,
            "archive_reads":0,"restoration_calls":0,"new_mathematical_acceptance":False,
            "new_target_cohort":None})
    except BaseException as exc:
        atomic_json(work/"prepare_status.json",{"status":"FAILED_INTAKE_EVIDENCE_PRESERVED",
            "error_class":type(exc).__name__,"error":str(exc)[:1000],
            "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,
            "archive_reads":0,"restoration_calls":0})
        raise
    print((work/"prepare_status.json").read_text(),end="")

def read_intake(work,intake_sha256):
    work=no_symlink_ancestors(work)
    intake=json_pin(work/"intake.json",intake_sha256)
    expected=intake_fields()
    require(set(intake)==set(expected)|{"created_utc","accepted_manifest_sha256","original_source_directory"}
            and all(intake[k]==v for k,v in expected.items()),"Accepted514 intake/control differs")
    declared=Path(intake["original_source_directory"])
    require(declared.is_absolute() and declared.anchor=="/" and ".." not in declared.parts,
            "Recorded original38 source directory is noncanonical")
    rows=accepted_rows(work)
    require(intake["accepted_manifest_sha256"]==CONFIG["accepted_manifest_sha256"]
            and json_pin(work/"accepted514.json",intake["accepted_manifest_sha256"])==rows,
            "Accepted514 output manifest changed")
    source_directory_records(work/"evidence/original38")
    pinned(work/"trusted_build.py",BUILD_SHA)
    for relative,wanted in evidence_pins().items():
        pinned(work/"evidence"/relative,wanted)
    parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted514_recheck_parser")
    check_context(work/"lean",rows,parser)
    return rows

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact",required=True,help="Existing original38 new_proof_gate directory")
    parser.add_argument("--work",required=True,help="Fresh output directory")
    prepare(parser.parse_args())

if __name__=="__main__":
    main()

