import json, hashlib, shutil
from pathlib import Path

BASE = Path("/tmp/p196_numeric_completeness_batch_41ada")
OLD = BASE / "inert_packet_publication_0001"
NEW = BASE / "inert_packet_bound_metadata_correction_0001"
SUBJECT = "ed62eac45c46c9b392d76720030cbd57d0a64a75"
HISTORY = "history/bound_metadata_correction_0001"
DERIVATION = "derivations/binding__render_bound_batch.js.json"
SELF = Path(__file__)
assert not NEW.exists(), "Fresh metadata successor only"

def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()

def identity(text):
    b=text.encode()
    return {"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}

def dump(value):
    return json.dumps(value,indent=2,ensure_ascii=False)+"\n"

files={str(p.relative_to(OLD)):p.read_text() for p in OLD.rglob("*") if p.is_file()}
old_files=dict(files)
original_manifest=json.loads(files["source_manifest.json"])
assert len(files)==71
for row in original_manifest["files"]:
    got=identity(files[row["path"]])
    assert all(got[k]==row[k] for k in ["sha256","bytes","git_blob"]), row["path"]
assert len(original_manifest["files"])==70

changed=["binding/render_bound_batch.js",DERIVATION,"binding/actual_inputs.unbound.json","source_preparation.json","plan.unbound.json","source_manifest.json"]
for path in changed:
    files[HISTORY+"/"+path]=files[path]
files["authoring/repair_bound_metadata_0001.py"]=SELF.read_text()

text=files["binding/render_bound_batch.js"]
operations=[]
for old,new in [
 ("    base_binding_sha256:hash(actual.base_binding),\n","    base_binding_sha256:hash(actual.base_binding),\n    predecessor_full_acceptance_pending:false,\n"),
 ("    base_inventory_sha256:hash(actual.base_import_inventory),\n","    base_inventory_sha256:hash(actual.base_import_inventory),\n    actual_primary_schema:primary.schema,\n")
]:
    assert text.count(old)==1
    pos=text.index(old)
    before=text
    text=text.replace(old,new,1)
    operations.append({"old":old,"new":new,"count":1,"positions":[pos],"result_positions":[pos],"before_sha256":sha(before),"after_sha256":sha(text)})
inverse=text
for op in reversed(operations):
    p=op["result_positions"][0]
    assert inverse[p:p+len(op["new"])]==op["new"]
    inverse=inverse[:p]+op["old"]+inverse[p+len(op["new"]):]
assert inverse==old_files["binding/render_bound_batch.js"]
files["binding/render_bound_batch.js"]=text

derivation=json.loads(files[DERIVATION])
assert derivation["operation_count"]==34 and derivation["replacement_count"]==46
derivation["operations"].extend(operations)
derivation["operation_count"]=36
derivation["replacement_count"]=48
derivation["output"]=identity(text)
parent=files[derivation["parent_path"]]
forward=parent
for op in derivation["operations"]:
    assert sha(forward)==op["before_sha256"]
    assert forward.count(op["old"])==op["count"]
    assert [m for m in range(len(forward)) if forward.startswith(op["old"],m)]==op["positions"]
    forward=forward.replace(op["old"],op["new"])
    assert sha(forward)==op["after_sha256"]
assert forward==text
inverse=text
for op in reversed(derivation["operations"]):
    for p in reversed(op["result_positions"]):
        assert inverse[p:p+len(op["new"])]==op["new"]
        inverse=inverse[:p]+op["old"]+inverse[p+len(op["new"]):]
    assert sha(inverse)==op["before_sha256"]
assert inverse==parent
files[DERIVATION]=dump(derivation)

old_slots=json.loads(files["binding/actual_inputs.unbound.json"])
assert "compile" not in old_slots and "strict_acceptance" not in old_slots
slots={}
for k,v in old_slots.items():
    slots[k]=v
    if k=="primary": slots["compile"]=None
    if k=="independent_review": slots["strict_acceptance"]=None
assert {k:v for k,v in slots.items() if k not in ["compile","strict_acceptance"]}==old_slots
contract=json.loads(files["binding_contract.unbound.json"])
assert all(k in slots for k in contract["required_renderer_inputs"])
assert all(slots[k] is None for k in contract["required_renderer_inputs"])
files["binding/actual_inputs.unbound.json"]=dump(slots)

prep=json.loads(files["source_preparation.json"])
for row in prep["derivations"]:
    if row["output_path"]=="binding/render_bound_batch.js":
        assert row["operation_count"]==34 and row["replacement_count"]==46
        row["operation_count"]=36
        row["replacement_count"]=48
assert sum(x["operation_count"] for x in prep["derivations"])==158
assert sum(x["replacement_count"] for x in prep["derivations"])==231
prep["bound_metadata_correction"]="derivations/bound_metadata_correction_0001.json"
files["source_preparation.json"]=dump(prep)

correction={
 "schema":"p196-numeric-certificate-chain-bound-metadata-correction-v1",
 "status":"SOURCE_ONLY_NO_RENDERER_EXECUTION",
 "parent_source_commit":SUBJECT,
 "history_prefix":HISTORY,
 "findings":[
  "The renderer spread retained predecessor_full_acceptance_pending true and actual_primary_schema null after binding; the active actual_numeric_acceptance guard was already correct.",
  "The inert actual-input descriptor omitted the two raw-string slots compile and strict_acceptance required by the unchanged renderer and contract."
 ],
 "renderer_operations":operations,
 "renderer_inverse_exact":True,
 "unchanged_renderer_guards":True,
 "inert_plan_retains_unbound_values":True,
 "typed_null_slots_added":["compile","strict_acceptance"],
 "actual_dependency_evidence_bound":False,
 "current_renderer":identity(text),
 "current_actual_input_slots":identity(files["binding/actual_inputs.unbound.json"]),
 "original_existing_path_count":71,
 "changed_original_paths":changed,
 "all_other_original_paths_unchanged":True,
 "cumulative_source_operations":158,
 "cumulative_source_substitutions":231,
 "subject_calls":0,"renderer_calls":0,"AST_calls":0,"runtime_calls":0,
 "compiler_calls":0,"checker_calls":0,"old_proof_calls":0,"activation_calls":0
}
files["derivations/bound_metadata_correction_0001.json"]=dump(correction)

plan=json.loads(files["plan.unbound.json"])
assert plan["predecessor_full_acceptance_pending"] is True and plan["actual_primary_schema"] is None
plan["renderer_sha256"]=sha(text)
plan["frozen_source_files"]=[{"path":path,**identity(files[path])} for path in sorted(files) if path not in ["plan.unbound.json","source_manifest.json"]]
files["plan.unbound.json"]=dump(plan)
manifest=dict(original_manifest)
manifest["files"]=[{"path":path,**identity(files[path])} for path in sorted(files) if path!="source_manifest.json"]
files["source_manifest.json"]=dump(manifest)

assert {p for p in old_files if files[p]!=old_files[p]}==set(changed)
assert len(files)==79 and len(manifest["files"])==78
assert len(plan["frozen_source_files"])==77
for path in changed:
    assert files[HISTORY+"/"+path]==old_files[path]
for row in plan["frozen_source_files"]:
    assert identity(files[row["path"]])=={k:row[k] for k in ["sha256","bytes","git_blob"]}
for path in ["batch_binding.py","templates/run_fixed_batch.py.template","templates/restore_inputs.py.template","workflow.yml.draft","replay_owned_module.py","print_retained_diagnostics.py"]:
    assert files[path]==old_files[path]
for path in sorted(files):
    target=NEW/path
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(files[path])
rows=[{"path":path,**identity(files[path])} for path in sorted(files)]
(BASE/"bound_metadata_correction_publication_rows.json").write_text(dump(rows))
result={
 "status":"PASS_METADATA_DERIVATION_ONLY",
 "parent_source_commit":SUBJECT,
 "source_directory":str(NEW),
 "files":79,"manifest_rows":78,"frozen_rows":77,
 "changed_original_paths":changed,
 "renderer":identity(files["binding/render_bound_batch.js"]),
 "plan":identity(files["plan.unbound.json"]),
 "manifest":identity(files["source_manifest.json"]),
 "actual_slots":identity(files["binding/actual_inputs.unbound.json"]),
 "correction":identity(files["derivations/bound_metadata_correction_0001.json"]),
 "cumulative_source_operations":158,"cumulative_source_substitutions":231,
 "renderer_calls":0,"subject_calls":0,"proof_calls":0,"activations":0
}
(BASE/"bound_metadata_correction_execution.json").write_text(dump(result))
print(dump(result))

