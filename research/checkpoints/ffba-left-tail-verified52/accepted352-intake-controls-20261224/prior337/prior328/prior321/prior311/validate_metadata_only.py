#!/usr/bin/env python3
"""Validate exact311 metadata against original artifact; never prepare an intake or run a proof."""
import argparse, ast, hashlib, importlib.util, json, os, socket, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode=True
calls=[]
def forbidden(*a,**k):
    calls.append("FORBIDDEN_OPERATION")
    raise RuntimeError("Process/network/intake execution forbidden in metadata validation")
for name in ("Popen","run","call","check_call","check_output"):
    setattr(subprocess,name,forbidden)
os.system=forbidden
socket.create_connection=forbidden
socket.socket=forbidden
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packet",required=True)
parser.add_argument("--artifact",required=True)
parser.add_argument("--metadata",required=True)
parser.add_argument("--output",required=True)
args=parser.parse_args()
packet=Path(args.packet).resolve();artifact=Path(args.artifact).resolve();metadata=Path(args.metadata).resolve()
digest=lambda raw:hashlib.sha256(raw).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
pyfiles=sorted(packet.rglob("*.py"))
for f in pyfiles:ast.parse(f.read_bytes(),filename=str(f))
intake=load(packet/"intake_reuse311.py","accepted311_metadata_validation")
intake.prepare=forbidden;intake.read_intake=forbidden
pins=intake.evidence_pins()
require("intake_reuse311.py" in pins and "intake_reuse298.py" not in pins,"Root adapter evidence key differs")
for rel,wanted in pins.items():
    require((packet/rel).is_file() and digest((packet/rel).read_bytes())==wanted,"Evidence path/hash differs: "+rel)
require(artifact.stat().st_size==intake.ARTIFACT_BYTES,"Original artifact size")
with artifact.open("rb") as f:require(hashlib.file_digest(f,"sha256").hexdigest()==intake.ARTIFACT_SHA,"Original artifact SHA")
metadata.mkdir(parents=True,exist_ok=False)
with zipfile.ZipFile(artifact) as z:
    intake.history_helpers.validate_zip(z)
    require(z.testzip() is None,"Original ZIP CRC")
    for rel,pin in intake.CONFIG["prior298_files"].items():
        raw=z.read("published_intake/"+rel)
        require(raw==(packet/"prior298"/rel).read_bytes() and len(raw)==pin["bytes"] and digest(raw)==pin["sha256"],"Published prior298 control differs")
    intake.copy_prior_history(z,metadata)
    intake.history_helpers.copy_cohort_history(z,metadata,intake.COHORT)
    rows=intake.accepted_rows(metadata)
    require(len(rows)==311,"Receipt-derived union count")
    source_parser=intake.helpers.load_python(packet/intake.PARSER_RELATIVE,intake.PARSER_SHA,"accepted311_source_parser")
    for row in rows:
        source=z.read("lean/"+row["source_relative"]);obj=z.read("lean/"+row["object_relative"])
        require(digest(source)==row["source_sha256"] and digest(obj)==row["object_sha256"],"Original source/object differs")
        intake.validate_imports(source_parser,source,row["imports"])
    require({n for n in z.namelist() if n.startswith("lean/") and n.endswith(".olean")}=={"lean/"+r["object_relative"] for r in rows},"Unexpected active object")
    allsources=0
    for row in json.loads(z.read("evidence/target_manifest.json"))["targets"]:
        source=z.read("lean/"+row["target_source_path"]);require(digest(source)==row["source_sha256"] and len(source)==row["source_utf8_bytes"],"Original attempted/blocked source differs")
        intake.validate_imports(source_parser,source,row["imports"]);allsources+=1
fields=intake.intake_fields()
require(fields["reused_pair_count"]==311 and fields["previously_accepted_pair_count"]==298
        and fields["individual_passes_reused"]==13 and fields["original_failed_targets_preserved"]==3
        and fields["original_blocked_targets_preserved"]==3
        and fields["parser_relative_path"]=="evidence/"+intake.PARSER_RELATIVE
        and fields["accepted_source_compilations"]==fields["accepted_object_replays"]
            ==fields["new_source_compilations"]==fields["new_object_replays"]==fields["endpoint_audits_executed"]==0,
        "Public intake contract differs")
require(not calls,"Forbidden operation attempted")
result={"schema":"p196-exact311-metadata-validation/v1","status":"PASS_METADATA_SOURCE_OBJECT_BYTES_ONLY",
    "adapter_sha256":digest((packet/"intake_reuse311.py").read_bytes()),"cohort_binding_sha256":intake.CONFIG_SHA,
    "accepted311_core_sha256":intake.CORE311_SHA,"artifact_sha256":intake.ARTIFACT_SHA,
    "original_gate_sha256":intake.GATE_SHA,"original_accepted_count":298,"individual_new_passes":13,
    "individual_endpoint_audits":25,"actual_pair_count":311,"failed_count":3,"blocked_count":3,
    "prior_control_files_exact":93,"prior_history_files_exact":974,"current_cohort_files_exact":286,
    "current_source_publication_files":259,"current_peer_review_files":4,"current_control_files":16,"preserved_preflight_history_files":0,"current_actual_hosted_static_preserved":True,
    "all19_original_sources_verified":allsources==19,"recursive_original_receipts_validated":True,
    "all311_source_object_import_tuples_verified":True,"python_files_ast_parsed":len(pyfiles),
    "accepted_context_not_installed":True,"evidence_pin_paths_and_hashes_checked":len(pins),"prepare_calls":0,"read_intake_calls":0,
    "compiler_calls":0,"checker_calls":0,"query_calls":0,"network_calls":0,"subprocess_calls":0,
    "full_intake_roundtrip":"NOT_EXECUTED_HOSTED_REVIEW_REQUIRED"}
out=Path(args.output);out.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps(result,indent=2,sort_keys=True))
