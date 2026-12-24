#!/usr/bin/env python3
"""Synthetic metadata rejection fixtures only; never accept a real artifact or run Lean."""
import copy,hashlib,importlib.util,json
from pathlib import Path

ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location("proposal_cache_import",ROOT/"runtime/cache_import.py")
module=importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

def digest(text): return hashlib.sha256(text.encode()).hexdigest()

def fixture():
    profile=json.loads((ROOT/"profiles/physical_after_pilot.json").read_bytes())
    selected=profile["required_prior_selected_modules"]
    inherited=profile["required_prior_inherited_accepted_modules"]
    own=dict(selected)
    accepted={m:digest("SYNTHETIC_PILOT_KEY:"+m) for m in own}
    ledger={m:digest("SYNTHETIC_INTERFACE_KEY:"+m) for m in inherited}
    old_ledger=dict(ledger);ledger.update(accepted)
    modules={};files={};old_files=[]
    old_scope="EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
    for m,pin in inherited.items():
        obj="lean/.lake/build/lib/lean/"+m.replace(".","/")+".olean"
        trace=obj[:-6]+".trace"
        for rel in (obj,trace):
            row={"path":rel,"sha256":digest("SYNTHETIC_OBJECT_BYTES:"+rel),
                 "bytes":123,"mode":420}
            files[rel]=row;old_files.append(copy.deepcopy(row))
        modules[m]={"source_sha256":pin,"official_replay_key":ledger[m],
                    "replay_scope":"EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT",
                    "olean":obj,"associated_files":[trace]}
    parent=digest("SYNTHETIC_PARENT_MANIFEST_NOT_A_REAL_ARTIFACT")
    manifest={"schema_version":2,"receipt_kind":"incremental_official_only",
              "parent_import_manifest_sha256":parent,
              "original_import_modules_preserved":list(inherited)}
    restored={"status":"EXACT_AUTHENTIC_OLD_IMPORTS_RESTORED",
              "new_build":False,"new_replay":False,"original_export_modified":False,
              "ledger_entries_created_or_modified":False,
              "original_manifest_sha256":parent,"preserved_modules":list(inherited),
              "keys":dict(old_ledger),"ledger":dict(old_ledger),
              "module_replay_scopes":{m:old_scope for m in inherited},"files":old_files}
    comparison={"status":"OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED",
                "after_official_verification":True,"old_import_modules":len(inherited),
                "old_ledger_entries":len(old_ledger),"new_ledger_modules":list(own)}
    report={"source_modules_sha256":dict(inherited,**own)}
    return dict(profile=profile,manifest=manifest,report=report,own=own,accepted=accepted,
                modules=modules,ledger=ledger,files=files,restored=restored,comparison=comparison)

rows=[]
def run(name,edit=None,accepted=False):
    args=fixture()
    if edit is not None: edit(args)
    before=copy.deepcopy(args)
    actual=None;error=None
    try:
        result=module.check_inherited_prerequisites(**args)
        actual=True
        assert len(result["inherited_accepted_modules"])==4
        assert len(result["immediately_selected_modules"])==4
    except (RuntimeError,KeyError,TypeError) as exc:
        actual=False;error={"type":type(exc).__name__,"message":str(exc)}
    assert actual==accepted,(name,actual,error)
    assert args==before,"Metadata guard mutated its evidence: "+name
    rows.append({"name":name,"expected":"PASS" if accepted else "REJECT",
                 "observed":"PASS" if actual else "REJECT","error":error,"input_unchanged":True})

def first(args): return next(iter(args["profile"]["required_prior_inherited_accepted_modules"]))
def pilot(args): return next(iter(args["own"]))
def edit_row(field,value): return lambda a:a["modules"][first(a)].__setitem__(field,value)
def edit_old_scope(value): return lambda a:a["restored"]["module_replay_scopes"].__setitem__(first(a),value)
def edit_object(field,value):
    return lambda a:a["files"][a["modules"][first(a)]["olean"]].__setitem__(field,value)
def promoted(a):
    m=first(a);a["own"][m]=a["profile"]["required_prior_inherited_accepted_modules"][m]
    a["accepted"][m]=a["ledger"][m]

run("synthetic_schema2_pilot_then_genuinely_inherited_interfaces",accepted=True)
run("deeper_genuinely_inherited_scope_also_supported",
    edit_old_scope("EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"),accepted=True)
run("legacy_schema1_cannot_supply_inherited_contract",lambda a:a["manifest"].__setitem__("schema_version",1))
run("unknown_contract",lambda a:a["profile"].__setitem__("inherited_prerequisite_contract","unknown"))
run("empty_inherited_inventory",lambda a:a["profile"].__setitem__("required_prior_inherited_accepted_modules",{}))
run("empty_immediate_selected_inventory",lambda a:a["profile"].__setitem__("required_prior_selected_modules",{}))
run("malformed_inherited_source_pin",lambda a:a["profile"]["required_prior_inherited_accepted_modules"].__setitem__(first(a),"not-a-sha256"))
run("inherited_module_relabelled_immediate_selected",promoted)
run("inherited_module_overlaps_new_profile",lambda a:a["profile"]["source_modules"].__setitem__(first(a),{}))
run("missing_immediate_pilot_module",lambda a:a["own"].pop(pilot(a)))
run("wrong_immediate_pilot_source",lambda a:a["own"].__setitem__(pilot(a),digest("wrong")))
run("missing_selected_replay",lambda a:a["accepted"].pop(pilot(a)))
run("extra_selected_replay",lambda a:a["accepted"].__setitem__("P196.Synthetic.Extra",digest("extra")))
run("wrong_inherited_source_row",edit_row("source_sha256",digest("wrong")))
run("wrong_inherited_source_report",lambda a:a["report"]["source_modules_sha256"].__setitem__(first(a),digest("wrong")))
run("missing_inherited_module",lambda a:a["modules"].pop(first(a)))
run("missing_inherited_current_ledger_key",lambda a:a["ledger"].pop(first(a)))
run("wrong_inherited_current_ledger_key",lambda a:a["ledger"].__setitem__(first(a),digest("wrong")))
run("wrong_original_ledger_key",lambda a:a["restored"]["ledger"].__setitem__(first(a),digest("wrong")))
run("wrong_restored_replay_key",lambda a:a["restored"]["keys"].__setitem__(first(a),digest("wrong")))
run("wrong_recomputed_row_key",edit_row("official_replay_key",digest("wrong")))
run("malformed_recomputed_row_key",edit_row("official_replay_key",""))
run("current_import_only_not_accepted",edit_row("replay_scope","IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"))
run("prior_import_only_not_accepted",edit_old_scope("IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"))
run("wrong_parent_manifest",lambda a:a["manifest"].__setitem__("parent_import_manifest_sha256",digest("wrong")))
run("null_parent_manifest",lambda a:a["manifest"].__setitem__("parent_import_manifest_sha256",None))
run("restoration_status_failed",lambda a:a["restored"].__setitem__("status","FAILED"))
run("restoration_replayed_old_proof",lambda a:a["restored"].__setitem__("new_replay",True))
run("restoration_edited_ledger",lambda a:a["restored"].__setitem__("ledger_entries_created_or_modified",True))
run("postcompare_failed",lambda a:a["comparison"].__setitem__("status","FAILED"))
run("postcompare_not_after_verification",lambda a:a["comparison"].__setitem__("after_official_verification",False))
run("postcompare_wrong_old_module_count",lambda a:a["comparison"].__setitem__("old_import_modules",0))
run("postcompare_wrong_ledger_count",lambda a:a["comparison"].__setitem__("old_ledger_entries",0))
run("extra_ledger_addition",lambda a:a["ledger"].__setitem__("P196.Synthetic.Unselected",digest("extra")))
run("missing_pilot_ledger_addition",lambda a:a["ledger"].pop(pilot(a)))
run("comparison_additions_mismatch",lambda a:a["comparison"].__setitem__("new_ledger_modules",[]))
run("duplicate_comparison_addition",lambda a:a["comparison"]["new_ledger_modules"].append(pilot(a)))
run("duplicate_preserved_module",lambda a:a["restored"]["preserved_modules"].append(first(a)))
run("parent_preserved_inventory_mismatch",lambda a:a["manifest"]["original_import_modules_preserved"].clear())
run("duplicate_original_object_record",lambda a:a["restored"]["files"].append(copy.deepcopy(a["restored"]["files"][0])))
run("changed_inherited_object_bytes",edit_object("bytes",124))
run("changed_inherited_object_digest",edit_object("sha256",digest("wrong")))
run("changed_inherited_object_mode",edit_object("mode",493))
run("missing_original_inherited_object",lambda a:a["restored"].__setitem__("files",a["restored"]["files"][1:]))
run("missing_current_inherited_object",lambda a:a["files"].pop(a["modules"][first(a)]["olean"]))
run("new_unrestored_associated_artifact",lambda a:a["modules"][first(a)]["associated_files"].append("lean/.lake/build/lib/lean/P196/new.trace"))
print(json.dumps({"schema":"p196-inherited-prerequisite-metadata-fixtures-v1",
 "status":"PASS_SYNTHETIC_METADATA_ONLY","fixture_kind":"SYNTHETIC_NOT_ACTUAL_ACCEPTANCE",
 "passed_cases":len(rows),"positive_cases":sum(r["observed"]=="PASS" for r in rows),
 "negative_cases":sum(r["observed"]=="REJECT" for r in rows),"cases":rows,
 "real_export_restored":False,"Lean_or_checker_executed":False,
 "data_or_graph_traversed":False,"activation":False},indent=2,sort_keys=True))
