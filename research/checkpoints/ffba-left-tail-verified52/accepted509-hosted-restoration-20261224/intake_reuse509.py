#!/usr/bin/env python3
"""Metadata-only reuse of separately restored exact509 source/object bytes.
The prerequisite restoration records three accepted-source Lean compilations.
This adapter never compiles, replays, opens archives, or adds acceptance.
"""
import argparse,hashlib,importlib.util,json
from pathlib import Path,PurePosixPath
HERE=Path(__file__).resolve().parent
CONFIG_SHA="606234528d78c5e2fb2336541cf6e9826864a8228c4e87b6b0c3c532cae93f05"
CORE506_SHA="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57"
CORE509_SHA="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730"
GATE_SHA="ce2fbc7afab9bddd2b47d02e82283effa3e59af947797243ce7822c9b3241360"
RECOVERY_CONTRACT_SHA="9102600eb5297b39db9423ebd8a0847aef979323b73091e111d27a90202548b0"
ORIGINAL_BINDINGS_SHA="160408ea8a3bf32d58d8456a1a6d2e7a9165fbfd2e2b230fb472ea33a258fad8"
CHECKPOINT_KIND="RESTORED_DIRECTORY_BOUND_BY_ORIGINAL_OBJECT_HASHES"
# These compatibility fields describe the contract, not a ZIP or old snapshot.
ARTIFACT_ID=None
ARTIFACT_SHA=RECOVERY_CONTRACT_SHA
ARTIFACT_BYTES=None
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
_spec=importlib.util.spec_from_file_location("p196_accepted509_history_helpers",HERE/"helpers/cohort_history.py")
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
COHORT=CONFIG["original37"]
require(CONFIG["schema"]=="p196-exact509-restored-directory-bindings/v1"
        and CONFIG["accepted_count"]==509 and CONFIG["previous_count"]==506
        and CONFIG["core506_sha256"]==CORE506_SHA and CONFIG["core509_sha256"]==CORE509_SHA
        and CONFIG["authority_sha256"]==ORIGINAL_BINDINGS_SHA
        and CONFIG["recovery_contract_sha256"]==RECOVERY_CONTRACT_SHA
        and COHORT["gate_sha256"]==GATE_SHA and COHORT["gate_body_available"] is False
        and (COHORT["selected_modules"],COHORT["selected_endpoints"],len(COHORT["passed"]),
             COHORT["passed_endpoints"],COHORT["failed_count"],COHORT["blocked_count"])==(36,83,3,6,3,30)
        and COHORT["whole_gate_passed"] is False
        and CONFIG["resource_limits_changed"] is False
        and CONFIG["accepted_proofs_to_compile_in_prepare"]==CONFIG["accepted_objects_to_replay"]==
            CONFIG["archive_reads_in_prepare"]==0
        and CONFIG["prior_restoration_accepted_source_compilations"]==3,
        "Restored509 scope differs")
def json_pin(path,wanted):
    return json.loads(pinned(path,wanted))
def evidence_pins():
    result={n:p["sha256"] for n,p in CONFIG["evidence_files"].items()}
    result["cohort_binding.json"]=CONFIG_SHA
    result["intake_reuse509.py"]=sha(__file__)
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
    require(".." not in path.parts,"Parent traversal is not allowed")
    for p in [path,*path.parents]:
        require(not p.is_symlink(),"Symlink in input/output ancestry")
    return path
def local_bytes(root,relative,pin):
    path=root
    for component in safe_name(relative).parts:
        path=path/component
        require(not path.is_symlink(),"Restored checkpoint contains a symlink")
    require(path.is_file() and root in path.resolve().parents,
            "Restored member is not an internal regular file")
    require(path.stat().st_size==pin["bytes"],"Restored member size differs")
    return pinned(path,pin["sha256"])
def accepted_rows(work=None):
    rows=json_pin(HERE/"restored509_rows.json",CONFIG["restored_rows_sha256"])
    core=json_pin(HERE/"accepted509_core.json",CORE509_SHA)
    prior_core=json_pin(HERE/"accepted506_core.json",CORE506_SHA)
    authority=json_pin(HERE/"original_authority.json",ORIGINAL_BINDINGS_SHA)
    report=json_pin(HERE/"original_acceptance.json",CONFIG["acceptance_report_sha256"])
    projection=lambda rs:[{k:r[k] for k in FIELDS} for r in rs]
    require(len(rows)==509 and len({r["module"] for r in rows})==509
            and projection(rows)==core["pairs"] and projection(rows[:506])==prior_core["pairs"]
            and [r["module"] for r in rows[506:]]==COHORT["passed"]
            and core["original_gate_receipt_sha256"]==GATE_SHA
            and core["whole_original_gate_passed"] is False
            and authority["passed_modules"]==COHORT["passed"]
            and authority["unaccepted_original37_modules"]==COHORT["unaccepted_modules"]
            and authority["original_gate"]["body_available"] is False
            and report["status"]=="PASS" and report["check_count"]==4321
            and report["accepted_count"]==509 and report["previous_pairs_unchanged"]==506
            and report["new_passes"]==3 and report["new_endpoint_audits"]==6
            and report["accepted509_core_sha256"]==CORE509_SHA,
            "Preserved original acceptance authority differs")
    for i,row in enumerate(rows):
        rel=row["module"].replace(".","/")
        require(row["source_relative"]==rel+".lean" and row["object_relative"]==rel+".olean",
                "Canonical accepted path differs")
        expected={"kind":"ORIGINAL36_ACCEPTED506","core_sha256":CORE506_SHA} if i<506 else {
            "kind":"ORIGINAL_NATIVE37_ACCEPTED",
            "report_sha256":CONFIG["acceptance_report_sha256"],
            "executed_validator_sha256":CONFIG["executed_validator_sha256"],
            "original_gate_body_available":False}
        require(row["acceptance_authority"]==expected,"Accepted-row provenance differs")
    return rows

def metadata_raw(root,name):
    path=root/safe_name(name)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size<=4*1024*1024,
            "Restoration metadata is not a bounded regular file")
    return path.read_bytes()
def restoration_records(directory,receipt_sha=None,manifest_sha=None):
    directory=no_symlink_ancestors(directory)
    raw=metadata_raw(directory,"recovery_receipt.json")
    require(receipt_sha is None or digest(raw)==receipt_sha,"Restoration receipt changed")
    receipt=json.loads(raw)
    require(receipt["schema"]=="p196-native37-original-object-restoration/v1"
            and receipt["status"]=="RESTORED_EXACT_ORIGINAL_NATIVE37_OBJECTS"
            and receipt["contract_sha256"]==RECOVERY_CONTRACT_SHA
            and receipt["helper_sha256"]==CONFIG["restoration_helper_sha256"]
            and receipt["core509_sha256"]==CORE509_SHA
            and receipt["acceptance_report_sha256"]==CONFIG["acceptance_report_sha256"]
            and receipt["original_gate_sha256"]==GATE_SHA
            and receipt["original_gate_body_available"] is False
            and receipt["original_acceptance_revalidated_by_this_run"] is False
            and receipt["accepted_source_compilations"]==receipt["accepted_source_compilation_attempts"]==3
            and receipt["official_replays"]==receipt["new_acceptances"]==
                receipt["new_endpoint_audit_processes"]==receipt["prior506_compilations"]==0
            and receipt["prior506_unchanged"] is True
            and receipt["historical_metadata_not_reprocessed"] is True
            and receipt["failure_policy"]=="STOP_ON_FIRST_ERROR_OR_HASH_MISMATCH_NO_RETRY"
            and receipt["prior506"]=={"files":1012,"pairs":506,"bytes":285454177,"archive_reads":1},
            "Original-object restoration receipt differs")
    require(receipt["runtime"]=={
        "manifest_sha256":"5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0",
        "entries":5116,"implicit_directories":["checker","checker/.lake"],
        "regular_bytes":1829387837},"Restoration runtime binding differs")
    rows=accepted_rows();targets=receipt["targets"]
    require(len(targets)==3 and [x["module"] for x in targets]==COHORT["passed"],
            "Restoration target order differs")
    root=Path(CONFIG["checkpoint"]["original_work_path"])/"lean"
    lean=Path(CONFIG["checkpoint"]["original_runtime_path"])/"lean4/bin/lean"
    log_pins={}
    for row,rec in zip(rows[506:],targets):
        source=root/row["source_relative"];obj=root/row["object_relative"]
        name="recovery_logs/"+row["module"]+".compile.log"
        require(rec["status"]=="MATCHED_ORIGINAL_OBJECT" and rec["exit_code"]==0
                and rec["source_sha256"]==row["source_sha256"]
                and rec["expected_object_sha256"]==rec["observed_object_sha256"]==row["object_sha256"]
                and rec["source_unchanged"] is True and rec["error_class"] is None
                and rec["command"]==[str(lean),"-j1","-o",str(obj),str(source)]
                and rec["cwd"]==str(root) and rec["log"]==name
                and rec["official_replays"]==rec["new_endpoint_audit_processes"]==rec["new_acceptance"]==0
                and type(rec["object_bytes"]) is int and rec["object_bytes"]>0,
                "Individual restoration command/object binding differs")
        path=no_symlink_ancestors(directory/safe_name(name))
        require(path.is_file() and not path.is_symlink(),"Restoration log is unavailable")
        require(sha(path)==rec["log_sha256"],"Restoration log hash differs")
        log_pins[name]={"sha256":rec["log_sha256"],"bytes":path.stat().st_size}
    raw_manifest=metadata_raw(directory,"restored_payload_manifest.json")
    wanted=receipt["restored_payload_manifest_sha256"]
    require(digest(raw_manifest)==wanted and (manifest_sha is None or wanted==manifest_sha),
            "Restored payload manifest changed")
    manifest=json.loads(raw_manifest)
    require(manifest["schema"]=="p196-recovered509-original-byte-payload/v1"
            and manifest["core509_sha256"]==CORE509_SHA
            and manifest["contract_sha256"]==RECOVERY_CONTRACT_SHA
            and manifest["accepted_count"]==509 and manifest["file_count"]==1018
            and manifest["kind"]=="RECOVERED_EXISTING_OBJECT_BYTES_NOT_NEW_ACCEPTANCE",
            "Restored payload declaration differs")
    expected={"lean/"+r[k+"_relative"]:r[k+"_sha256"] for r in rows for k in ["source","object"]}
    files=manifest["files"]
    require(set(files)==set(expected) and len(files)==1018
            and all(files[n]["sha256"]==v for n,v in expected.items())
            and all(type(p["bytes"]) is int and p["bytes"]>0 for p in files.values())
            and manifest["total_bytes"]==sum(p["bytes"] for p in files.values())
            and receipt["payload_files"]==1018 and receipt["payload_bytes"]==manifest["total_bytes"],
            "Restored exact509 source/object map differs")
    contract=json_pin(HERE/"recovery_contract.json",RECOVERY_CONTRACT_SHA)
    members=json_pin(HERE/"original506_members.json",contract["member_map_sha256"])
    for member in members:
        require(files[member["path"]]["bytes"]==member["bytes"],"Prior506 size differs")
    for row,rec in zip(rows[506:],targets):
        source_name="source_text/"+row["source_relative"]
        require(files["lean/"+row["source_relative"]]["bytes"]==
                CONFIG["evidence_files"][source_name]["bytes"]
                and files["lean/"+row["object_relative"]]["bytes"]==rec["object_bytes"],
                "Recovered original37 byte sizes differ")
    metadata={"recovery_receipt.json":{"sha256":digest(raw),"bytes":len(raw)},
              "restored_payload_manifest.json":{"sha256":wanted,"bytes":len(raw_manifest)},**log_pins}
    return receipt,manifest,metadata
def check_context(root,rows,parser):
    require(root.is_dir() and not root.is_symlink(),"Accepted context root differs")
    for path in root.rglob("*"):
        require(not path.is_symlink(),"Symlink in accepted context")
    names={r["module"] for r in rows}
    for row in rows:
        source_path,object_path=root/row["source_relative"],root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                "Exact509 context must contain copied original bytes")
        raw=pinned(source_path,row["source_sha256"])
        validate_imports(parser,raw,row["imports"])
        pinned(object_path,row["object_sha256"])
    for name in COHORT["unaccepted_modules"]:
        require(name not in names and not (root/(name.replace(".","/")+".olean")).exists(),
                "Unaccepted native37 target entered exact509")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            =={r["object_relative"] for r in rows},"Unexpected object in accepted509 context")
def intake_fields():
    return {"schema":"p196-exact509-restored-directory-reuse-intake/v1",
        "status":"EXACT509_REUSED_ZERO_PROOF_EXECUTION_IN_PREPARE",
        "checkpoint_kind":CHECKPOINT_KIND,"recovery_contract_sha256":RECOVERY_CONTRACT_SHA,
        "compatibility_artifact_id":None,"compatibility_artifact_sha256":ARTIFACT_SHA,
        "compatibility_artifact_sha_meaning":"FROZEN_RECOVERY_CONTRACT_NOT_ARCHIVE_OR_ORIGINAL_CHECKPOINT",
        "previously_accepted_pair_count":506,"reused_pair_count":509,
        "individual_original_passes_reused":3,"individual_original_endpoint_audits":6,
        "prior_whole_gate_passed":False,"prior_gate_receipt_sha256":GATE_SHA,
        "original_gate_body_available":False,"original_gate_body_revalidated":False,
        "original_failure_counts_preserved":{"failed":3,"blocked":30},
        "original_intake_sha256":COHORT["intake_sha256"],"original_plan_sha256":COHORT["plan_sha256"],
        "previous_core_sha256":CORE506_SHA,"observed_core_sha256":CORE509_SHA,
        "authority_sha256":ORIGINAL_BINDINGS_SHA,"acceptance_report_sha256":CONFIG["acceptance_report_sha256"],
        "cohort_binding_sha256":CONFIG_SHA,"controller_sha256":sha(__file__),
        "lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,
        "trusted_build_sha256":BUILD_SHA,"parser_sha256":PARSER_SHA,
        "parser_relative_path":"evidence/"+PARSER_RELATIVE,"limits":LIMITS,
        "accepted_source_compilations":0,"accepted_object_replays":0,
        "new_source_compilations":0,"new_object_replays":0,"endpoint_audits_executed":0,
        "archive_reads":0,"historical_receipt_reaudits":False,
        "prior_restoration_accepted_source_compilations":3,
        "prior_restoration_official_replays":0,"prior_restoration_new_acceptances":0,
        "prior_restoration_archive_reads":1,"new_mathematical_credit":False,
        "new_manifest_reconstructs_missing_original_rich_manifest":False,"target_cohort":None}

def actual_restoration_fields(receipt,manifest,metadata):
    return {"restoration_receipt_sha256":metadata["recovery_receipt.json"]["sha256"],
        "restored_payload_manifest_sha256":metadata["restored_payload_manifest.json"]["sha256"],
        "restored_payload_files":1018,"restored_payload_bytes":manifest["total_bytes"],
        "recovery_compile_log_sha256":{n:p["sha256"] for n,p in metadata.items()
                                      if n.startswith("recovery_logs/")}}
def prepare(args):
    work=no_symlink_ancestors(args.work)
    checkpoint=no_symlink_ancestors(args.artifact)
    require(checkpoint.is_dir(),"Expected the separately restored directory")
    for frozen in [HERE.resolve(),checkpoint]:
        require(work!=frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    require(not work.exists(),"Intake work must be fresh")
    receipt,manifest,metadata=restoration_records(checkpoint)
    actual=set()
    for path in checkpoint.rglob("*"):
        require(not path.is_symlink(),"Restoration directory contains a symlink")
        if path.is_file():
            actual.add(path.relative_to(checkpoint).as_posix())
    require(actual==set(manifest["files"])|set(metadata),
            "Restoration directory regular-file inventory differs")
    rows=accepted_rows()
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE",
        "proof_execution_in_prepare":False,"prior_restoration_compilations":3})
    try:
        parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_parser")
        root=work/"lean";root.mkdir()
        for row in rows:
            source_name="lean/"+row["source_relative"]
            object_name="lean/"+row["object_relative"]
            raw=local_bytes(checkpoint,source_name,manifest["files"][source_name])
            validate_imports(parser,raw,row["imports"])
            obj=local_bytes(checkpoint,object_name,manifest["files"][object_name])
            put(root/row["source_relative"],raw)
            put(root/row["object_relative"],obj)
        put(work/"trusted_build.py",pinned(HERE/BUILDER_RELATIVE,BUILD_SHA))
        check_context(root,rows,parser)
        for relative,wanted in evidence_pins().items():
            put(work/"evidence"/relative,pinned(HERE/relative,wanted))
        for relative,pin in metadata.items():
            put(work/"evidence/restoration"/relative,local_bytes(checkpoint,relative,pin))
        put(work/"accepted509.json",pinned(HERE/"restored509_rows.json",CONFIG["restored_rows_sha256"]))
        intake=intake_fields()
        intake.update(actual_restoration_fields(receipt,manifest,metadata))
        intake.update(created_utc=timestamp(),accepted_manifest_sha256=sha(work/"accepted509.json"))
        atomic_json(work/"intake.json",intake)
        atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
            "intake_receipt_sha256":sha(work/"intake.json"),
            "accepted_manifest_sha256":sha(work/"accepted509.json"),"exact_reused_pairs":509,
            "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,
            "archive_reads":0,"prior_restoration_compilations":3,
            "prior_restoration_receipt_sha256":metadata["recovery_receipt.json"]["sha256"],
            "new_mathematical_acceptance":False,"new_target_cohort":None})
    except BaseException as exc:
        atomic_json(work/"prepare_status.json",{"status":"FAILED_INTAKE_EVIDENCE_PRESERVED",
            "error_class":type(exc).__name__,"error":str(exc)[:1000],
            "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,
            "archive_reads":0,"prior_restoration_compilations":3})
        raise
    print((work/"prepare_status.json").read_text(),end="")

def read_intake(work,intake_sha256):
    work=no_symlink_ancestors(work)
    intake=json_pin(work/"intake.json",intake_sha256)
    receipt,manifest,metadata=restoration_records(work/"evidence/restoration",
        intake["restoration_receipt_sha256"],intake["restored_payload_manifest_sha256"])
    expected=intake_fields()
    expected.update(actual_restoration_fields(receipt,manifest,metadata))
    require(set(intake)==set(expected)|{"created_utc","accepted_manifest_sha256"}
            and all(intake[k]==v for k,v in expected.items()),
            "Accepted509 intake/control differs")
    rows=accepted_rows(work)
    require(intake["accepted_manifest_sha256"]==CONFIG["restored_rows_sha256"]
            and json_pin(work/"accepted509.json",intake["accepted_manifest_sha256"])==rows,
            "Accepted509 output manifest changed")
    pinned(work/"trusted_build.py",BUILD_SHA)
    for relative,wanted in evidence_pins().items():
        pinned(work/"evidence"/relative,wanted)
    parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_recheck_parser")
    check_context(work/"lean",rows,parser)
    return rows
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact",required=True,help="Separately verified restored509 directory")
    parser.add_argument("--work",required=True,help="Fresh output directory")
    prepare(parser.parse_args())
if __name__=="__main__":
    main()
