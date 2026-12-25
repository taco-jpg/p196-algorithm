#!/usr/bin/env python3
"""Construct accepted488 controls from preserved metadata only; never import an adapter."""
from pathlib import Path
import ast, copy, hashlib, json, re, shutil
P = Path(__file__).resolve().parents[1]
M = P/"actual_metadata"
R = M/"recovered"
B = R/"published_intake"
F = P/"draft"
SUP = P/"support"
def sha(raw): return hashlib.sha256(raw).hexdigest()
def pin(path):
    raw = path.read_bytes()
    return {"bytes":len(raw),"sha256":sha(raw)}
def read(path): return json.loads(path.read_text())
def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(data,indent=2,sort_keys=True,ensure_ascii=True)+"\n")
def rawcopy(src,dst):
    dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst)
def rename(text):
    saved=[]
    text=re.sub(r"\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b",lambda m:"__PIN_"+str(len(saved))+"__" if not saved.append(m[0]) else "",text)
    # The append above returns None; the resulting index is the new length.
    replacements={"486":"488","470":"486","461":"470",
      "completion33":"completion34","Completion33":"Completion34",
      "original33":"original34","Original33":"Original34","ORIGINAL33":"ORIGINAL34",
      "activation33":"activation34",
      "completion32":"completion33","Completion32":"Completion33",
      "original32":"original33","Original32":"Original33","ORIGINAL32":"ORIGINAL33"}
    text=re.sub("|".join(re.escape(k) for k in replacements),lambda m:replacements[m[0]],text)
    return re.sub(r"__PIN_(\d+)__",lambda m:saved[int(m[1])-1],text)
def body(source,name):
    m=re.search(r"^def "+re.escape(name)+r"\(.*?(?=^def |\Z)",source,re.S|re.M)
    assert m,name
    return m[0]
def replace_body(source,name,new):
    old=body(source,name); return source.replace(old,new.rstrip()+"\n\n",1)
def replacements(text,pairs):
    for before,after in pairs:
        assert before in text,("missing literal",before)
        text=text.replace(before,after)
    return text
old_source=(B/"intake_reuse486.py").read_text()
old_config=read(B/"cohort_binding.json")
old_binding=read(SUP/"baseline486_publication_binding.json")
current=read(M/"current_metadata_pins.json")
prior=read(M/"prior_history_pins.json")
bindings=read(P/"original_completion34_bindings.json")
core=read(P/"accepted488_core.json")
report=read(M/"report.json")
manifest=read(R/"published_sources/manifest.json")
registry=read(R/"published_sources/registry.json")
gate=read(R/"new_target_gate/receipt.json")
plan=read(R/"plan.json")
tree=read(R/"published_controls/source_tree_binding.json")
assert len(old_binding["files"])==894 and len(prior)==5439 and len(current)==1447
assert core["pairs"][:486]==read(B/"accepted486_core.json")["pairs"]
assert report["status"]=="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY"
assert report["metadata_bytes_read"]==170207355
for row in old_binding["files"]:
    assert pin(B/row["relative_path"])=={"sha256":row["sha256"],"bytes":row["bytes"]}
assert not F.exists(),"Draft path already exists; preserve previous candidate before rebuilding"
shutil.copytree(B,F/"prior486")
rawcopy(P/"accepted488_core.json",F/"accepted488_core.json")
rawcopy(P/"original_completion34_bindings.json",F/"original_completion34_bindings.json")
rawcopy(P.parent/"root-pins34/original34_root_acceptance.json",
        SUP/"supplemental_git_evidence/original34/root_original_review.json")
shutil.copytree(SUP/"supplemental_git_evidence",F/"supplemental_git_evidence")
origin_files={}
origin_locators={}
activation_rows={r["path"]:r for r in bindings["supplemental_git_activation_records"]}
for path in sorted((F/"supplemental_git_evidence").rglob("*")):
    if path.is_file():
        rel=path.relative_to(F).as_posix();origin_files[rel]=pin(path)
        if rel.startswith("supplemental_git_evidence/activation34/"):
            name=rel.split("activation34/",1)[1];row=activation_rows[name]
            assert origin_files[rel]=={"bytes":row["bytes"],"sha256":row["sha256"]}
            origin_locators[rel]={"commit":bindings["source_commit"],
             "path":bindings["supplemental_git_activation_prefix"]+"/"+name,"git_blob_sha":row["blob"]}
        else:
            name=path.name
            loc={
             "root_original_review.json":("6bb44cfdafdd2ad03e2ed4bf69ad0f4508774e08","completion34-original-terminal-51794174954/root_acceptance.json","b6f11da9f38581b529099a6ac8a07b69e4d238c3"),
             "independent_acceptance_review.json":("82916fc816a20ff5bd33e23b520271200c19f7eb","completion34-original-custody-51794174954/independent_acceptance_review.json","040230adf85f6e1cd002380bd513c8f464ecb4da"),
             "original_custody_receipt.json":("82916fc816a20ff5bd33e23b520271200c19f7eb","completion34-original-custody-51794174954/custody.json","def4bc8b2a0bcd83dabdb93f8926ed1eeeebe648")}[name]
            origin_locators[rel]={"commit":loc[0],"path":"research/checkpoints/ffba-left-tail-verified52/"+loc[1],"git_blob_sha":loc[2]}
assert len(origin_files)==11
origin={"schema":"p196-accepted488-supplemental-original-evidence-origin/v1",
 "status":"EXACT_ORIGINAL_ACTIVATION_AND_LATER_ACCEPTANCE_CUSTODY_GIT_RECORDS",
 "archive_members":False,"activation_record_count":8,"acceptance_custody_record_count":3,
 "original_activation_commit":bindings["source_commit"],"original_terminal_commit":bindings["root_terminal_commit"],
 "original_terminal_tree":bindings["root_terminal_tree"],"original_run":bindings["run"],"original_job":bindings["job"],
 "files":origin_files,"source_locators":origin_locators,"accepted_proof_reruns":0,"original_archive_transfers":0,
 "library_creates":0,"metadata_confirmation_is_separate":True,
 "scope":"Eight exact activation records were outside the original archive. Three acceptance/custody records are separately preserved. The original Cap draft remains inside the28 archived controller files; the final Root review explicitly adopts that draft plus its exact final-binding transition. No supplemental record is represented as an original ZIP member."}
write(F/"supplemental_git_evidence/origin.json",origin)
cohort_files={}
for alias,oldpin in old_config["cohort"]["files"].items():
    if alias.startswith(("source_publication/","control_publication/")):continue
    alias=alias.replace("accepted470","accepted486")
    member=oldpin["member"].replace("accepted470","accepted486").replace("completion33_runner","completion34_runner")
    assert member in current,member
    cohort_files[alias]={**current[member],"member":member}
for member,p in current.items():
    if member.startswith("published_sources/"):
        cohort_files["source_publication/"+member[len("published_sources/"):]]={**p,"member":member}
    if member.startswith("published_controls/"):
        cohort_files["control_publication/"+member[len("published_controls/"):]]={**p,"member":member}
assert len(cohort_files)==511
passed=[r["module"] for r in gate["targets"] if r["status"]=="PASSED"]
failed=[r["module"] for r in gate["targets"] if r["status"]=="FAILED_NOT_ACCEPTED"]
blocked=[r["module"] for r in gate["targets"] if r["status"]=="BLOCKED_MISSING_ACCEPTED_IMPORTS"]
assert (len(passed),len(failed),len(blocked))==(2,4,21)
target_by_name={r["module"]:r for r in manifest["targets"]}
new_receipts=[]
for record in gate["targets"]:
    if record["status"]!="PASSED":continue
    row=target_by_name[record["module"]]
    new_receipts.append({**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
     "object_sha256":record["object_sha256"],"receipt_sha256":record["builder_receipt_sha256"],
     "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"]})
peer=read(F/"supplemental_git_evidence/activation34/review.json")
narrow=read(F/"supplemental_git_evidence/activation34/cap_draft_review.json")
publication=read(F/"supplemental_git_evidence/activation34/controller_publication_binding.json")
supplemental_files={**origin_files,"supplemental_git_evidence/origin.json":pin(F/"supplemental_git_evidence/origin.json")}
config={"schema":"p196-exact488-original-cohort-bindings/v1",
 "accepted_context":manifest["accepted_context"],
 "artifact":{"id":bindings["artifact_id"],"bytes":bindings["artifact_bytes"],"sha256":bindings["artifact_sha256"]},
 "run":bindings["run"],"job":bindings["job"],"source_commit":bindings["source_commit"],
 "core486_sha256":pin(B/"accepted486_core.json")["sha256"],
 "core488_sha256":pin(F/"accepted488_core.json")["sha256"],
 "prior486_adapter_sha256":pin(B/"intake_reuse486.py")["sha256"],
 "preserved_original_bindings_sha256":pin(F/"original_completion34_bindings.json")["sha256"],
 "prior486_files":{r["relative_path"]:{"bytes":r["bytes"],"sha256":r["sha256"]} for r in old_binding["files"]},
 "prior_history_members":prior,
 "cohort":{"label":"completion34","registry_key":"Completion34","new_modules":27,"new_endpoints":57,
  "passed":passed,"passed_endpoints":6,"failed":failed,"blocked":blocked,"files":cohort_files},
 "source_scope":manifest["scope"],"source_tree_contract":tree,
 "new_registry_roots":tree["new_registry_roots"],"new_original_tuple_receipts":new_receipts,
 "peer_review_contract":peer,"narrow_peer_review_contract":narrow,"controller_publication_contract":publication,
 "supplemental_git_files":supplemental_files,"supplemental_origin":"supplemental_git_evidence/origin.json",
 "supplemental_origin_contract":origin,
 "metadata_recovery":{
  "execution_context":"LOCAL_STDLIB_METADATA_ONLY","metadata_only":True,"run":None,"job":None,"head":None,
  "terminal_evidence_location":"metadata_recovery/","publication":"PRESERVED_INSIDE_THIS_EXACT_CONTROL_PACKET",
  "report_sha256":pin(M/"report.json")["sha256"],
  "original_member_inventory_sha256":pin(M/"member_inventory.json")["sha256"],
  "prior_history_pins_sha256":pin(M/"prior_history_pins.json")["sha256"],
  "current_metadata_pins_sha256":pin(M/"current_metadata_pins.json")["sha256"],
  "reader_sha256":pin(P/"recover_metadata.py")["sha256"],"inputs_sha256":pin(P/"inputs.json")["sha256"],
  "root_reader_review_commit":"c45530223cbc8a38292c7ba243efddf8d65408b1",
  "root_reader_review_sha256":"7b7746bd09b1463757a9d802f02b53335fa59df199f3ca51a84828da181c84ef",
  "local_execution_count":1,"exit_code":0,"session_id":31419,"completion_chunk_id":"f9065f",
  "full_archive_sha256_verified":True,"object_member_reads":0,"proof_calls":0,"intake_calls":0}}
write(F/"cohort_binding.json",config)
source=rename(old_source)
def constant(name,value):
    global source
    pattern=r"^"+re.escape(name)+r" = .*$"
    source,n=re.subn(pattern,name+" = "+json.dumps(value),source,count=1,flags=re.M);assert n==1,name
constant("CONFIG_SHA",pin(F/"cohort_binding.json")["sha256"])
constant("CORE488_SHA",config["core488_sha256"])
constant("BASE486_ADAPTER_SHA",config["prior486_adapter_sha256"])
constant("GATE_SHA",bindings["gate_sha256"])
constant("ARTIFACT_ID",bindings["artifact_id"])
constant("ARTIFACT_BYTES",bindings["artifact_bytes"])
constant("ARTIFACT_SHA",bindings["artifact_sha256"])
constant("ORIGINAL_BINDINGS_SHA",config["preserved_original_bindings_sha256"])
for key in ["PARSER_RELATIVE","BUILDER_RELATIVE"]:
    old=re.search(r"^"+key+r" = (.*)$",old_source,re.M)[1]
    constant(key,"prior486/"+json.loads(old))
head=source[:source.index("def json_pin")]
head=replacements(head,[
 ("51783003146","51794174954"),("160086570292","160122233004"),
 ("0325dc076d45ad3a13f0bc15eb7cfa9d6c181e24",bindings["source_commit"]),
 ('len(CONFIG["prior486_files"]) == 845','len(CONFIG["prior486_files"]) == 894'),
 ('len(CONFIG["prior_history_members"]) == 4954','len(CONFIG["prior_history_members"]) == 5439'),
 ('len(COHORT["files"]) == 366','len(COHORT["files"]) == 511'),
 ('== (33, 68, 16, 38, 3, 14)','== (27, 57, 2, 6, 4, 21)')])
source=head+source[source.index("def json_pin"):]
f=body(source,"validate_source_tree")
f=replacements(f,[
 ("ALL321_EXACT_ACTUAL_TREE_BINDINGS_PASS","ALL465_EXACT_ACTUAL_TREE_BINDINGS_PASS"),
 ("eb87fa7ec32a16457a1676d5a608174102415625",tree["source_commit"]),
 ("42ee139f6a3aabf8cf109ab5ea53339bdfb370ef",tree["source_tree"]),
 ("08e17de38fa63c5b72dcf37ec2325d4f394b9959",tree["source_subtree"]),
 ("4933002","6745885"),("== 321","== 465"),("complete321","complete465"),
 ('tree["new_module_count"] == 33','tree["new_module_count"] == 27'),
 ('tree["endpoint_audit_count"] == 68','tree["endpoint_audit_count"] == 57'),
 ('len(tree["new_registry_roots"]) == 4','len(tree["new_registry_roots"]) == 2'),
 ('len(tree["accepted_direct_dependencies"]) == 18','len(tree["accepted_direct_dependencies"]) == 17'),
 ('tree["complete_endpoint_statement_count"] == 68','tree["complete_endpoint_statement_count"] == 57'),
 ("926df97772b34c85438805d8a3f86e59b9ff4e87",tree["sole_parent"])])
source=replace_body(source,"validate_source_tree",f)
source=replace_body(source,"validate_peer_review",(P/"authoring/validate_peer_review_488.py.txt").read_text())
f=body(source,"load_cohort_controls")
f=replacements(f,[
 ('len(control_members) == 27','len(control_members) == 28'),
 ('len(targets) == 33','len(targets) == 27'),
 ('manifest["endpoint_audit_count"] == 68','manifest["endpoint_audit_count"] == 57'),
 ('manifest["total_module_count"] == 503','manifest["total_module_count"] == 513'),
 ('sum(len(r["endpoints"]) for r in targets) == 68','sum(len(r["endpoints"]) for r in targets) == 57'),
 ('len(tree["new_registry_roots"]) == 4','len(tree["new_registry_roots"]) == 2'),
 ('plan["new_modules"] == 33 and plan["new_endpoints"] == 68','plan["new_modules"] == 27 and plan["new_endpoints"] == 57'),
 ('"new_modules":33, "new_endpoints":68','"new_modules":27, "new_endpoints":57'),
 ('["new_original_passes"] == 9','["new_original_passes"] == 16'),
 ('["new_original_endpoint_audits"] == 21','["new_original_endpoint_audits"] == 38'),
 ('len(review["accepted_direct_dependencies"]) == 18','len(review["accepted_direct_dependencies"]) == 17'),
 ('== (486,33,68)','== (486,27,57)'),
 ('== (1175, 321, 845, 486, 33, 68, 18)','== (1368, 465, 894, 486, 27, 57, 17)'),
 ('gate["new_objects_checked"] == 16 and gate["endpoint_audits_checked"] == 38','gate["new_objects_checked"] == 2 and gate["endpoint_audits_checked"] == 6'),
 ('gate["requested_endpoint_audits"] == 68','gate["requested_endpoint_audits"] == 57'),
 ('len(gate["targets"]) == 33','len(gate["targets"]) == 27'),
 ('sum(len(r["endpoints"]) for r, _ in passed) == 38','sum(len(r["endpoints"]) for r, _ in passed) == 6')])
source=replace_body(source,"load_cohort_controls",f)
f=body(source,"accepted_rows")
f=replacements(f,[
 ('core["individual_passes"] == 16 and core["individual_endpoint_audits"] == 38','core["individual_passes"] == 2 and core["individual_endpoint_audits"] == 6'),
 ('bindings["published_source_file_count"] == 321','bindings["published_source_file_count"] == 465'),
 ('bindings["published_control_file_count"] == 27','bindings["published_control_file_count"] == 28'),
 ('bindings["supplemental_git_activation_file_count"] == 7','bindings["supplemental_git_activation_file_count"] == 8'),
 ('bindings["individual_passes"] == 16 and bindings["individual_endpoint_audits"] == 38','bindings["individual_passes"] == 2 and bindings["individual_endpoint_audits"] == 6'),
 ('len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 16','len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 2')])
source=replace_body(source,"accepted_rows",f)
f=body(source,"original_summary").replace('"individual_passes":16,"individual_endpoint_audits":38','"individual_passes":2,"individual_endpoint_audits":6')
source=replace_body(source,"original_summary",f)
f=body(source,"intake_fields")
f=replacements(f,[
 ('"individual_passes_reused":16,"individual_endpoint_audits_preserved":38','"individual_passes_reused":2,"individual_endpoint_audits_preserved":6'),
 ('"original_failed_targets_preserved":3,"original_blocked_targets_preserved":14','"original_failed_targets_preserved":4,"original_blocked_targets_preserved":21'),
 ('"preserved_current_source_files":321','"preserved_current_source_files":465'),
 ('"preserved_current_control_files":27','"preserved_current_control_files":28'),
 ('"supplemental_git_peer_review_files":7','"supplemental_git_peer_review_files":8')])
source=replace_body(source,"intake_fields",f)
(F/"intake_reuse488.py").write_text(source)
# Parsing only: do not import the adapter or invoke its functions.
new_ast=ast.parse(source);old_ast=ast.parse(old_source)
def function_sources(text,tree):
    return {n.name:ast.get_source_segment(text,n) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
old_funcs=function_sources(old_source,old_ast);new_funcs=function_sources(source,new_ast)
protected=read(B/"author_validation/mechanism_comparison.json")["functions"]
comparison=[]
for prior_row in protected:
    name=prior_row["name"];newname=rename(name)
    expected=rename(old_funcs[name]);actual=new_funcs[newname]
    assert expected==actual,("protected body changed",name)
    comparison.append({"baseline_name":name,"name":newname,
     "baseline_function_sha256":sha(old_funcs[name].encode()),"current_function_sha256":sha(actual.encode()),
     "exact_after_declared_identifier_normalization":True})
write(F/"author_validation/mechanism_comparison.json",{
 "schema":"p196-accepted488-protected-mechanism-comparison/v1","status":"PASS_EXACT_NORMALIZED_MECHANISMS",
 "baseline_sha256":pin(B/"intake_reuse486.py")["sha256"],"current_sha256":pin(F/"intake_reuse488.py")["sha256"],
 "normalization":ast.get_source_segment(Path(__file__).read_text(),next(n for n in ast.parse(Path(__file__).read_text()).body if isinstance(n,ast.FunctionDef) and n.name=="rename")),
 "functions":comparison,"python_ast_executed":True,"adapter_imported":False,"prepare_calls":0,"read_intake_calls":0})
for name in ["report.json","member_inventory.json","prior_history_pins.json","current_metadata_pins.json"]:
    rawcopy(M/name,F/"metadata_recovery"/name)
for name in ["recover_metadata.py","inputs.json","reader_delta.json","root_input_validation.json","root_validate_inputs.py"]:
    rawcopy(P/name,F/"metadata_recovery"/name)
write(F/"metadata_recovery/local_execution_receipt.json",{
 "schema":"p196-accepted488-local-metadata-execution/v1",
 "status":"PASS_SINGLE_LOCAL_METADATA_READER_EXIT_ZERO",
 "reader_sha256":pin(P/"recover_metadata.py")["sha256"],"inputs_sha256":pin(P/"inputs.json")["sha256"],
 "report":pin(M/"report.json"),"output_pins":report["output_pins"],
 "original_archive":config["artifact"],"source_review_commit":"c45530223cbc8a38292c7ba243efddf8d65408b1",
 "source_review_sha256":"7b7746bd09b1463757a9d802f02b53335fa59df199f3ca51a84828da181c84ef",
 "execution_context":"LOCAL_STDLIB_METADATA_ONLY","native_session_id":31419,
 "start_chunk_id":"26c306","completion_chunk_id":"f9065f","exit_code":0,"execution_count":1,
 "hosted_run":None,"hosted_job":None,"reader_library_flags_describe_this_invocation_only":True,
 "previous_original_custody_commit":"82916fc816a20ff5bd33e23b520271200c19f7eb",
 "previous_original_library_file_id":"libfile_2cdce716ad0c8191973eeda3f34e274c",
 "compiler_calls":0,"checker_calls":0,"intake_calls":0,"prepare_calls":0,"read_intake_calls":0,
 "accepted_rows_calls":0,"object_member_reads":0,"new_archive_downloads":0,"new_library_saves":0})
rawcopy(Path(__file__),F/"authoring/build488.py")
rawcopy(P/"authoring/validate_peer_review_488.py.txt",F/"authoring/validate_peer_review_488.py.txt")
rawcopy(SUP/"baseline486_publication_binding.json",F/"metadata_recovery/baseline486_publication_binding.json")
write(P/"draft_summary.json",{
 "schema":"p196-accepted488-draft-control-summary/v1","status":"SOURCE_AND_CONFIG_WRITTEN_DATA_VALIDATION_PENDING",
 "adapter":pin(F/"intake_reuse488.py"),"config":pin(F/"cohort_binding.json"),
 "core":pin(F/"accepted488_core.json"),"original_bindings":pin(F/"original_completion34_bindings.json"),
 "prior_files":894,"current_cohort_aliases":len(cohort_files),"prior_history_members":len(prior),
 "current_original_metadata_members":len(current),"protected_functions":12,
 "python_AST_parsed":True,"adapter_imported":False,"prepare_calls":0,"read_intake_calls":0,
 "compiler_calls":0,"object_member_reads":0})
print((P/"draft_summary.json").read_text(),end="")

