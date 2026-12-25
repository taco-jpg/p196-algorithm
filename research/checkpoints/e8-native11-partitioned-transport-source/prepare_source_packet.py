#!/usr/bin/env python3
"""Prepare the fixed future ded888 transport source; never import any helper."""
from pathlib import Path
import ast, difflib, hashlib, json
N=Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native")
OUT=N/"tooling/native11_partitioned_intake_transport_v1"
BASE=N/"tooling/native11_depth4_literal_control_v2/references/intake_delta_content_transport.dd5e.py"
DED=N/"tooling/native11_depth4_literal_control_v2/source/intake_native_depth4_partition_v2.py"
BASE_SHA="dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
DED_SHA="ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
DED_PATH="research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
STATUS="EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
def sha(data): return hashlib.sha256(data).hexdigest()
def encoded(obj): return (json.dumps(obj,indent=2,ensure_ascii=False)+"\n").encode()
def write(name,data):
    path=OUT/name
    assert not path.exists() and not path.is_symlink(),name
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream: stream.write(data)
    assert path.read_bytes()==data
    return {"path":name,"sha256":sha(data),"bytes":len(data)}
def dump(name,value): return write(name,encoded(value))
def functions(text):
    return {node.name:ast.get_source_segment(text,node)
            for node in ast.parse(text).body if isinstance(node,ast.FunctionDef)}
assert OUT.resolve()==OUT
original=BASE.read_bytes(); ded=DED.read_bytes()
assert len(original)==15193 and sha(original)==BASE_SHA
assert len(ded)==55258 and sha(ded)==DED_SHA
assert not (OUT/"source").exists() and not (OUT/"history").exists()
ded_ast=ast.parse(ded.decode())
ded_status=[ast.literal_eval(x.value) for x in ded_ast.body if isinstance(x,ast.Assign)
            and any(isinstance(t,ast.Name) and t.id=="INTAKE_STATUS" for t in x.targets)]
assert ded_status==[STATUS]
replacements=[
 {"label":"fixed completed partitioned intake receipt status",
  "old":'INTAKE_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"',
  "new":'INTAKE_STATUS = "'+STATUS+'"'},
 {"label":"fixed original partitioned intake path and source identity",
  "old":'PIN_KEYS = {',
  "new":'INTAKE_PATH = "'+DED_PATH+'"\nINTAKE_SHA = "'+DED_SHA+'"\nPIN_KEYS = {'},
 {"label":"source-plan admission binds the same one fixed intake",
  "old":'    assert isinstance(source_plan, dict) and isinstance(modules, dict)\n    assert len(modules) == c["pairs"] == receipt["pairs"]',
  "new":'    assert isinstance(source_plan, dict) and isinstance(modules, dict)\n    assert source_plan["intake_path"] == INTAKE_PATH\n    assert source_plan["intake_sha256"] == INTAKE_SHA\n    assert len(modules) == c["pairs"] == receipt["pairs"]'}
]
text=original.decode()
for item in replacements:
    assert text.count(item["old"])==1,item["label"]
    text=text.replace(item["old"],item["new"],1)
candidate=text.encode()
inverse=text
for item in reversed(replacements):
    assert inverse.count(item["new"])==1,item["label"]
    inverse=inverse.replace(item["new"],item["old"],1)
assert inverse.encode()==original
before,after=functions(original.decode()),functions(text)
assert set(before)==set(after)
unchanged=[name for name in before if before[name]==after[name]]
assert len(before)==17 and len(unchanged)==16
assert set(before)-set(unchanged)=={"original_input"}
for name in ["main","pack","restore","base_context","validate","inspect_delta","contract","fresh","regular"]:
    assert before[name]==after[name]
members=[]
members.append(write("history/intake_delta_content_transport.dd5e.py",original))
members.append(write("references/intake_native_depth4_partition_v2.py",ded))
source=write("source/intake_delta_content_transport_partitioned_v1.py",candidate);members.append(source)
members.append(dump("EXACT_REPLACEMENTS.json",replacements))
diff="".join(difflib.unified_diff(original.decode().splitlines(True),text.splitlines(True),
    fromfile="history/intake_delta_content_transport.dd5e.py",
    tofile="source/intake_delta_content_transport_partitioned_v1.py"))
members.append(write("source.diff",diff.encode()))
reconcile={
 "schema":"e8-fixed-ded888-delta-transport-source-reconciliation-v1",
 "status":"PASS_SOURCE_TEXT_AND_AST_ONLY_HELPER_NOT_IMPORTED_OR_INVOKED",
 "baseline_sha256":BASE_SHA,"source":source,"replacement_groups":3,
 "exact_forward":True,"exact_inverse":True,"source_ast_parsed":True,
 "function_count":len(before),"unchanged_function_names":unchanged,
 "changed_function_names":["original_input"],
 "unchanged_function_bindings":{name:{"sha256":sha(before[name].encode()),
     "bytes":len(before[name].encode())} for name in unchanged},
 "same_cli":True,"same_transport_schema":True,"same_inventory_schema":True,
 "same_pack_restore_resource_behavior":True,
 "original_source_bytes_unchanged":True,"original_ded_bytes_unchanged":True,
 "helper_imports":0,"helper_invocations":0,"proof_or_intake_invocations":0}
members.append(dump("SOURCE_RECONCILIATION.json",reconcile))
contract={
 "schema":"e8-fixed-ded888-delta-content-transport-contract-v1",
 "status":"SOURCE_ONLY_INDEPENDENT_REVIEW_REQUIRED_NOT_INVOKED",
 "source":source,"baseline":{"path":"history/intake_delta_content_transport.dd5e.py",
     "sha256":BASE_SHA,"bytes":15193},
 "scope":"Future actual completed ded888 partitioned-target intake only. Original dd5 remains current615 transport unchanged.",
 "fixed_admission":{"receipt_status":STATUS,"intake_path":DED_PATH,"intake_sha256":DED_SHA,
     "helper_source_bytes":55258,"one_fixed_profile_only":True,"caller_can_override_profile":False},
 "changes":[x["label"] for x in replacements],
 "unchanged":{
  "schema":"e8-exact-intake-delta-content-transport-v1",
  "inventory_schema":"e8-exact-successor-intake-content-inventory-v1",
  "base243_archive":{"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3",
      "manifest_sha256":"6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"},
  "base_helper_sha256":"fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8",
  "public_cli":"Exact original pack/restore subcommands and all original required arguments; no new flag.",
  "functions":unchanged,
  "original_receipts":"Every original file is inventoried and transported byte-for-byte, including all failed-master and ancestor evidence. No normalization or synthesized receipt.",
  "paths_modes":"All original regular-file, path/symlink, fresh-output, complete membership, byte count, SHA256, directory and file mode checks remain.",
  "archives":"Original base identity, absent-content set, whole-delta identity and member hashes remain. No alternate archive provider or weakened inventory.",
  "resources":"No resource code or CLI change. Baseline helper behavior and the caller's separately reviewed external CPU/memory/wall bounds remain required.",
  "source_preservation":"All original source-tree and archive/helper checks before/after packing or restoration remain.",
  "failure_preservation":"Original fresh STARTED and PACK_FAILURE/RESTORATION_FAILURE behavior remains; no automatic retry.",
  "python_optimization":"Original explicit rejection of optimized Python remains."},
 "acceptance_boundary":[
  "Transport validates exact source-plan/receipt/map hashes and completed status; it is not a new proof or provenance verifier.",
  "After restoring, the separately pinned exact ded888 utility/recovered path remains mandatory with the original source plan and original complete evidence.",
  "The helper never imports or invokes ded888; its exact source is retained only as a reviewed reference.",
  "Original b00 completed receipts, fan-in receipts, after-fan-in receipts and arbitrary other helpers are outside this new fixed admission. Use their separately reviewed transport, never this derivative by a flag.",
  "The complete partitioned receipt and actual source-plan/map identities must exist before a future invocation. No future accepted count is assumed."],
 "integration_obligations":[
  "Leave the current615 original dd5 helper, input receipt and active metadata/proof first-input controls unchanged.",
  "Future caller must pin this exact new transport source path/hash and retain original fb918 base helper/base243 archive.",
  "Future fixed-intake source plan must name exactly the ded888 path above; preserve all original receipt bytes.",
  "Future wrapper/stager/builder must retain exact ded888 recovered validation; this source packet does not activate their successor.",
  "Any future pack or restore is a separate root-owned actual action with fresh output, original invocation/error preservation and existing external bounds."],
 "not_performed":["No helper import or invocation","No actual input/specification/plan","No pack or restore",
    "No intake, compiler, checker, predicate or query","No source checkout, publication, workflow or ref mutation"]}
members.append(dump("CONTRACT.json",contract))
members.append(dump("REQUIRED_ACTUAL_INPUTS.json",{
 "schema":"e8-fixed-ded888-transport-required-actual-inputs-v1",
 "status":"INTERFACE_ONLY_NOT_AN_EXECUTABLE_INPUT",
 "future_original_tuple":["actual accepted pair count","original source_pins.json SHA256",
     "original intake_receipt.json SHA256","original modules.json SHA256"],
 "fixed_source_plan":{"intake_path":DED_PATH,"intake_sha256":DED_SHA},
 "fixed_receipt_status":STATUS,
 "pack":"Requires a complete original completed ded888 intake tree; no partial or hypothetical tree.",
 "restore":"Requires actual whole-delta bytes/hash/manifest plus original base243; reconstruct every original byte/path/mode.",
 "post_restore":"Use exact ded888.recovered with the original plan and utility; no receipt rewriting or main-intake repetition.",
 "no_future_values_materialized":True}))
members.append(dump("PREPARATION_OBSERVATIONS.json",{
 "schema":"e8-fixed-ded888-transport-preparation-observation-v1",
 "root_authoring_attempt":"Parent reported aborted before dispatch; the new owned directory was observed absent before this preparation.",
 "new_source_status":"UNINVOKED_SOURCE_ONLY",
 "no_synthetic_fixtures_or_receipts":True,
 "current615_transport":"Original dd5 remains unchanged.",
 "independent_review":"Required before any future invocation; not claimed by this preparation."}))
members.append(dump("BASELINE_INTERFACE_BINDINGS.json",{
 "schema":"e8-fixed-ded888-baseline-interfaces-v1",
 "original_transport":{"path":str(BASE),"sha256":BASE_SHA,"bytes":len(original)},
 "fixed_intake":{"path":str(DED),"sha256":DED_SHA,"bytes":len(ded),"INTAKE_STATUS":STATUS},
 "original_original_input_sha256":sha(before["original_input"].encode()),
 "new_original_input_sha256":sha(after["original_input"].encode()),
 "admission_only":"No original data/proof validator is copied or relaxed.",
 "baseline_and_reference_read_only":True}))
own=Path(__file__)
members.append({"path":"prepare_source_packet.py","sha256":sha(own.read_bytes()),"bytes":own.stat().st_size})
assert BASE.read_bytes()==original and DED.read_bytes()==ded
packet={"schema":"e8-fixed-ded888-transport-source-packet-v1",
 "status":"SOURCE_ONLY_INDEPENDENT_REVIEW_REQUIRED_NOT_INVOKED",
 "source":source,"baseline_sha256":BASE_SHA,"fixed_intake_sha256":DED_SHA,
 "files":members,"member_count":len(members),"source_text_inverse_pass":True,
 "helper_imports":0,"helper_invocations":0,"actual_input_created":False,
 "future_transport_or_intake_outcome_claimed":False}
packet_row=dump("SOURCE_PACKET.json",packet)
for row in members:
    b=(OUT/row["path"]).read_bytes();assert len(b)==row["bytes"] and sha(b)==row["sha256"]
assert (OUT/"source/intake_delta_content_transport_partitioned_v1.py").read_bytes()==candidate
print(json.dumps({"status":packet["status"],"source":source,"packet":packet_row,
 "contract":next(r for r in members if r["path"]=="CONTRACT.json"),
 "member_count":len(members),"unchanged_functions":len(unchanged)},sort_keys=True))

