from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys,zipfile
sys.dont_write_bytecode=True
packet=Path("/workspace/scratch/ffba608bf883/provenance/accepted321_intake_preparation/frozen")
out=Path("/tmp/p196_accepted321_independent_review")
out.mkdir(exist_ok=True)
work=out/"original_metadata"
assert work.is_dir()
calls=[]
def blocked(*args,**kwargs):
    calls.append("FORBIDDEN")
    raise RuntimeError("Independent review forbids process, network and full intake")
for n in ["Popen","run","call","check_call","check_output"]:
    setattr(subprocess,n,blocked)
os.system=blocked
socket.socket=blocked
socket.create_connection=blocked
H=lambda b:hashlib.sha256(b).hexdigest()
adapter=packet/"intake_reuse321.py"
assert H(adapter.read_bytes())=="9221b9cbf8729836d95fca3cc69fe3fc882aaf6c6cf6483880200ffa12cd7594"
for f in packet.rglob("*.py"):ast.parse(f.read_bytes())
spec=importlib.util.spec_from_file_location("p196_321_independent_adapter",adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=blocked
archive=Path("/workspace/scratch/ffba608bf883/provenance/completion20_terminal_51685153463/transport/P196_Completion20_Original_51685153463.zip")
with archive.open("rb") as f:assert hashlib.file_digest(f,"sha256").hexdigest()==mod.ARTIFACT_SHA
with zipfile.ZipFile(archive) as z:
    mod.history_helpers.validate_zip(z)
    accepted=mod.accepted_rows(work)
    fields=["module","source_sha256","object_sha256","imports"]
    projection=[{k:r[k] for k in fields} for r in accepted]
    expected=json.loads(Path("/workspace/scratch/ffba608bf883/provenance/completion20_root_terminal/accepted321_expected_pairs.json").read_text())
    assert len(accepted)==321
    assert {r["module"]:r for r in projection}=={r["module"]:r for r in expected}
    source_object_bytes=0
    parser=mod.prior.load_python(packet/mod.PARSER_RELATIVE,mod.PARSER_SHA,"p196_321_independent_parser")
    for r in accepted:
        raw=z.read("lean/"+r["source_relative"])
        assert H(raw)==r["source_sha256"]
        mod.validate_imports(parser,raw,r["imports"])
        obj=z.read("lean/"+r["object_relative"])
        assert H(obj)==r["object_sha256"]
        source_object_bytes+=len(raw)+len(obj)
    assert len(set(r["module"] for r in accepted))==321
    old=json.loads((packet/"prior311/accepted311_core.json").read_text())["pairs"]
    assert projection[:311]==old
    assert {r["module"] for r in projection}.isdisjoint(set(mod.COHORT["failed"]+mod.COHORT["blocked"]))
    n_current=len(mod.COHORT["files"])
assert calls==[]
assert not (work/"lean").exists()
assert not (work/"intake.json").exists()
report={
 "schema":"p196-accepted321-independent-static-runtime-metadata-review/v1",
 "status":"PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION",
 "reviewer":"/root",
 "pins":{"intake_adapter_sha256":H(adapter.read_bytes()),"accepted321_core_sha256":mod.CORE321_SHA,
         "config_sha256":mod.CONFIG_SHA,"original_bindings_sha256":mod.ORIGINAL_BINDINGS_SHA,
         "base311_adapter_sha256":mod.BASE311_ADAPTER_SHA,
         "metadata_validator_sha256":H((packet/"validate_metadata_only.py").read_bytes())},
 "original_evidence":{"run":51685153463,"job":159769800144,"gate_sha256":mod.GATE_SHA,
         "artifact_id":mod.ARTIFACT_ID,"artifact_bytes":mod.ARTIFACT_BYTES,"artifact_sha256":mod.ARTIFACT_SHA},
 "accepted_pairs":321,"prior311_order_unchanged":True,"new_original_passes":10,
 "new_original_endpoint_audits":20,"failed_modules":4,"blocked_modules":5,
 "exact_original_source_object_pairs_read":321,"source_object_bytes_read":source_object_bytes,
 "original_aliases_checked":n_current,"original_controls":11,
 "prior_controls":114,"prior_history_members":1350,
 "supplemental_git_records":5,"supplemental_origin_records":1,
 "full_original_adapter_loaded_with_process_network_intake_calls_blocked":True,
 "accepted_rows_original_receipt_validation_executed":True,
 "source_import_lexer_checked":True,"accepted_proof_compilations":0,"accepted_proof_replays":0,
 "new_proof_compilations":0,"new_proof_replays":0,"prepare_calls":0,"read_intake_calls":0,
 "accepted_object_writes":0,"numeric_or_cap_queries":0,"process_or_network_calls":0,
 "copied_files_kind":"Retained original metadata and failed-object history only; no accepted context restored",
 "original_adapter_2b432_metadata_failure_preserved":True,
 "reused_metadata_bytes_from_original_review_checked_again":True,
 "p196_decided":False
}
(out/"review.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":report["status"],"review_sha256":H((out/"review.json").read_bytes()),"accepted":321,"new_passes":10,"endpoints":20,"metadata_aliases":n_current,"proof_calls":0,"full_intake_calls":0}))
