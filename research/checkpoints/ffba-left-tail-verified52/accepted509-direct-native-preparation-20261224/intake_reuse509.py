#!/usr/bin/env python3
"""Reuse exact509 from a pinned native directory, without archive or proof execution."""
import argparse,hashlib,importlib.util,json
from pathlib import Path,PurePosixPath
HERE=Path(__file__).resolve().parent
CONFIG_SHA="dd73913e1567547b8247d600f6b0fdc4ff7313f760980edc008b1ea3a13a488c"
CORE506_SHA="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57"
CORE509_SHA="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730"
GATE_SHA="ce2fbc7afab9bddd2b47d02e82283effa3e59af947797243ce7822c9b3241360"
ORIGINAL_BINDINGS_SHA="3a658ecdaace2c2e82521465e89ceb09dacaad721599a0256fc8e29f948caeeb"
CHECKPOINT_KIND="PINNED_LOCAL_DIRECTORY"
CHECKPOINT_MANIFEST_SHA="1e490346429ac8716a6d70c45add9f0a0b20f6a962a071b8b382c81d7ed210d9"
# Established controller compatibility fields describe the native manifest
# and listed regular bytes. No GitHub artifact or ZIP is asserted.
ARTIFACT_ID=None
ARTIFACT_SHA=CHECKPOINT_MANIFEST_SHA
ARTIFACT_BYTES=293851631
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
require(CONFIG["schema"]=="p196-exact509-direct-native-bindings/v1"
        and CONFIG["accepted_count"]==509 and CONFIG["previous_count"]==506
        and CONFIG["core506_sha256"]==CORE506_SHA and CONFIG["core509_sha256"]==CORE509_SHA
        and CONFIG["original_bindings_sha256"]==ORIGINAL_BINDINGS_SHA
        and CONFIG["checkpoint"]["kind"]==CHECKPOINT_KIND
        and CONFIG["checkpoint"]["manifest_sha256"]==CHECKPOINT_MANIFEST_SHA
        and CONFIG["checkpoint"]["file_count"]==1056
        and CONFIG["checkpoint"]["payload_files"]==1018
        and CONFIG["checkpoint"]["total_regular_bytes"]==ARTIFACT_BYTES
        and CONFIG["checkpoint"]["compatibility_artifact_id"] is None
        and COHORT["gate_sha256"]==GATE_SHA
        and (COHORT["selected_modules"],COHORT["selected_endpoints"],len(COHORT["passed"]),
             COHORT["passed_endpoints"],len(COHORT["failed"]),len(COHORT["blocked"]))==(36,83,3,6,3,30)
        and COHORT["whole_gate_passed"] is False and CONFIG["resource_limits_changed"] is False
        and CONFIG["accepted_proofs_to_compile"]==CONFIG["accepted_objects_to_replay"]==CONFIG["archive_reads_required"]==0,
        "Frozen native509 scope differs")
def json_pin(path,wanted):
    return json.loads(pinned(path,wanted))
def evidence_pins():
    result={n:p["sha256"] for n,p in CONFIG["evidence_files"].items()}
    result["cohort_binding.json"]=CONFIG_SHA
    result["intake_reuse509.py"]=sha(__file__)
    return result
def accepted_rows(work=None):
    rows=json_pin(HERE/"accepted509.json",CONFIG["accepted509_manifest_sha256"])
    core=json_pin(HERE/"accepted509_core.json",CORE509_SHA)
    previous=json_pin(HERE/"original37/accepted506.json",
                      CONFIG["evidence_files"]["original37/accepted506.json"]["sha256"])
    prior_core=json_pin(HERE/"original37/accepted506_core.json",CORE506_SHA)
    projection=lambda rs:[{k:r[k] for k in FIELDS} for r in rs]
    require(len(rows)==509 and len({r["module"] for r in rows})==509
            and len(previous)==506 and rows[:506]==previous
            and projection(previous)==prior_core["pairs"] and projection(rows)==core["pairs"]
            and [r["module"] for r in rows[506:]]==COHORT["passed"]
            and core["original_gate_receipt_sha256"]==GATE_SHA
            and core["whole_original_gate_passed"] is False,
            "Exact native509 ordered checkpoint differs")
    gate=json_pin(HERE/"original37/gate.json",GATE_SHA)
    passed={r["module"]:r for r in gate["targets"] if r["status"]=="PASSED"}
    require(gate["status"]=="FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["accepted_object_pairs_unchanged"]==506
            and gate["accepted_dependency_compilations_in_this_gate"]==gate["accepted_dependency_replays"]==0
            and gate["failed_modules"]==COHORT["failed"] and gate["blocked_modules"]==COHORT["blocked"]
            and len(passed)==3 and gate["endpoint_audits_checked"]==6,
            "Original native37 outcomes differ")
    for row in rows[506:]:
        target=passed[row["module"]]
        require(all(row[k]==target[k] for k in ["module","source_sha256","object_sha256"])
                and row["original_acceptance"]["builder_receipt_sha256"]==target["builder_receipt_sha256"]
                and row["original_acceptance"]["imported_audit_log_sha256"]==target["imported_endpoint_audit"]["log_sha256"]
                and row["original_acceptance"]["endpoints"]==target["endpoints"]
                and row["original_acceptance"]["axioms"]==target["imported_endpoint_axioms"],
                "Native37 individual accepted tuple differs")
    return rows

def snapshot_manifest():
    manifest=json_pin(HERE/"checkpoint_manifest.json",CHECKPOINT_MANIFEST_SHA)
    files=manifest["files"]
    require(manifest["schema"]=="p196-native509-direct-local-checkpoint/v1"
            and manifest["status"]=="VERIFIED_ACCEPTED_SOURCE_OBJECT_SNAPSHOT_NO_PROOF_EXECUTION"
            and manifest["accepted_count"]==509 and manifest["previous_accepted_count"]==506
            and manifest["gate_sha256"]==GATE_SHA
            and manifest["accepted_core_sha256"]==CORE509_SHA
            and manifest["accepted_manifest_sha256"]==CONFIG["accepted509_manifest_sha256"]
            and manifest["file_count"]==len(files)==1056
            and manifest["total_bytes"]==sum(p["bytes"] for p in files.values())==ARTIFACT_BYTES
            and manifest["individual_passes"]==3 and manifest["individual_endpoint_audits"]==6
            and manifest["original_failed_count"]==3 and manifest["original_blocked_count"]==30
            and manifest["whole_original_gate_passed"] is False
            and manifest["original_archive_reopened"] is False
            and manifest["source_compilations"]==manifest["object_replays"]==manifest["endpoint_audits_executed"]==0,
            "Native checkpoint manifest differs")
    for relative,pin in files.items():
        rel=PurePosixPath(relative)
        require(relative==rel.as_posix() and not rel.is_absolute() and "\\" not in relative
                and all(p not in ("",".","..") for p in rel.parts)
                and type(pin["bytes"]) is int and pin["bytes"]>=0
                and len(pin["sha256"])==64 and all(c in "0123456789abcdef" for c in pin["sha256"]),
                "Unsafe native checkpoint entry")
    rows=accepted_rows()
    expected={"lean/"+r[k+"_relative"]:r[k+"_sha256"] for r in rows for k in ["source","object"]}
    require(len(expected)==1018 and {n for n in files if n.startswith("lean/")}==set(expected)
            and all(files[n]["sha256"]==v for n,v in expected.items()),
            "Native checkpoint accepted payload differs")
    return manifest
def local_bytes(root,relative,pin):
    path=root
    for component in PurePosixPath(relative).parts:
        path=path/component
        require(not path.is_symlink(),"Native checkpoint contains a symlink")
    require(path.is_file() and root in path.resolve().parents,
            "Native checkpoint member is not an internal regular file")
    raw=pinned(path,pin["sha256"])
    require(len(raw)==pin["bytes"],"Native checkpoint member size differs")
    return raw
def check_context(root,rows,parser):
    names={r["module"] for r in rows}
    for row in rows:
        source_path,object_path=root/row["source_relative"],root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                "Exact509 context must contain copied original bytes")
        raw=pinned(source_path,row["source_sha256"])
        validate_imports(parser,raw,row["imports"])
        pinned(object_path,row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".","/")+".olean")).exists(),
                "Unaccepted native37 target entered exact509")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            =={r["object_relative"] for r in rows},"Unexpected object in accepted509 context")
def intake_fields():
    return {"schema":"p196-exact509-direct-native-reuse-intake/v1",
            "status":"EXACT509_REUSED_ZERO_PROOF_EXECUTION",
            "checkpoint_kind":CHECKPOINT_KIND,"checkpoint_manifest_sha256":CHECKPOINT_MANIFEST_SHA,
            "checkpoint_regular_file_bytes":ARTIFACT_BYTES,"checkpoint_file_count":1056,
            "checkpoint_manifest_included_in_file_count":False,
            "compatibility_artifact_id":None,"compatibility_artifact_sha256":ARTIFACT_SHA,
            "compatibility_artifact_sha_meaning":"SHA256_OF_NATIVE_CHECKPOINT_MANIFEST_NOT_ZIP",
            "previously_accepted_pair_count":506,"reused_pair_count":509,
            "individual_passes_reused":3,"individual_endpoint_audits_preserved":6,
            "prior_whole_gate_passed":False,"prior_gate_receipt_sha256":GATE_SHA,
            "prior_intake_sha256":COHORT["intake_sha256"],"prior_plan_sha256":COHORT["plan_sha256"],
            "original_failed_targets_preserved":3,"original_blocked_targets_preserved":30,
            "previous_core_sha256":CORE506_SHA,"observed_core_sha256":CORE509_SHA,
            "cohort_binding_sha256":CONFIG_SHA,"original_bindings_sha256":ORIGINAL_BINDINGS_SHA,
            "controller_sha256":sha(__file__),"lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,
            "trusted_build_sha256":BUILD_SHA,"parser_sha256":PARSER_SHA,
            "parser_relative_path":"evidence/"+PARSER_RELATIVE,"limits":LIMITS,
            "accepted_source_compilations":0,"accepted_object_replays":0,
            "new_source_compilations":0,"new_object_replays":0,"endpoint_audits_executed":0,
            "archive_reads":0,"historical_receipt_reaudits":False,
            "historical_evidence_retained_in_original_work_and_published_lineage":True,
            "new_mathematical_credit":False,"target_cohort":None}

def prepare(args):
    work=Path(args.work).resolve()
    supplied=Path(args.artifact)
    require(supplied.is_dir() and not supplied.is_symlink(),
            "Expected a regular native checkpoint directory")
    checkpoint=supplied.resolve()
    for frozen in [HERE,checkpoint]:
        require(work!=frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    manifest=snapshot_manifest()
    raw_manifest=bootstrap_pin(checkpoint/"checkpoint_manifest.json",CHECKPOINT_MANIFEST_SHA,
                               CONFIG["checkpoint"]["manifest_bytes"])
    require(raw_manifest==pinned(HERE/"checkpoint_manifest.json",CHECKPOINT_MANIFEST_SHA),
            "Native checkpoint declaration changed")
    actual=set()
    for path in checkpoint.rglob("*"):
        require(not path.is_symlink(),"Native checkpoint contains a symlink")
        if path.is_file():
            actual.add(path.relative_to(checkpoint).as_posix())
    require(actual==set(manifest["files"])|{"checkpoint_manifest.json"},
            "Native checkpoint inventory differs")
    rows=accepted_rows()
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution":False,
                                          "checkpoint_kind":CHECKPOINT_KIND})
    parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_parser")
    root=work/"lean"
    root.mkdir()
    for row in rows:
        source_name="lean/"+row["source_relative"]
        object_name="lean/"+row["object_relative"]
        raw=local_bytes(checkpoint,source_name,manifest["files"][source_name])
        validate_imports(parser,raw,row["imports"])
        obj=local_bytes(checkpoint,object_name,manifest["files"][object_name])
        put(root/row["source_relative"],raw)
        put(root/row["object_relative"],obj)
    # These are the compact current evidence records, not a recursive replay
    # or audit of the earlier cohort histories.
    for relative,pin in manifest["files"].items():
        if not relative.startswith("lean/"):
            local_bytes(checkpoint,relative,pin)
    builder=local_bytes(checkpoint,"trusted_build.py",manifest["files"]["trusted_build.py"])
    require(builder==pinned(HERE/BUILDER_RELATIVE,BUILD_SHA),
            "Original trusted builder differs from exact reused controls")
    put(work/"trusted_build.py",builder)
    check_context(root,rows,parser)
    for relative,wanted in evidence_pins().items():
        put(work/"evidence"/relative,pinned(HERE/relative,wanted))
    atomic_json(work/"accepted509.json",rows)
    intake=intake_fields()
    intake.update({"created_utc":timestamp(),"accepted_manifest_sha256":sha(work/"accepted509.json")})
    atomic_json(work/"intake.json",intake)
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted509.json"),"exact_reused_pairs":509,
        "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,
        "archive_reads":0,"new_target_cohort":None})
    print((work/"prepare_status.json").read_text(),end="")
def read_intake(work,intake_sha256):
    work=Path(work).resolve()
    intake=json_pin(work/"intake.json",intake_sha256)
    expected=intake_fields()
    require(set(intake)==set(expected)|{"created_utc","accepted_manifest_sha256"}
            and all(intake[k]==v for k,v in expected.items()),
            "Accepted509 intake/control differs")
    rows=accepted_rows(work)
    require(json_pin(work/"accepted509.json",intake["accepted_manifest_sha256"])==rows,
            "Accepted509 output manifest changed")
    pinned(work/"trusted_build.py",BUILD_SHA)
    for relative,wanted in evidence_pins().items():
        pinned(work/"evidence"/relative,wanted)
    parser=prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_recheck_parser")
    check_context(work/"lean",rows,parser)
    return rows
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact",required=True,help="Exact pinned native checkpoint directory")
    parser.add_argument("--work",required=True,help="Fresh output directory")
    prepare(parser.parse_args())
if __name__=="__main__":
    main()
