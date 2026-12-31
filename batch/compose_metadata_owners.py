#!/usr/bin/env python3
"""Exact finite metadata-owner composition on a successful A-only append.

This module performs no fetch, checkout mutation, Git object creation, publication,
native execution, or authority issuance. A runtime must authenticate all selected
inputs and the genuine owner admission before calling compose_document.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

LANGUAGE = "docs/audit/documentation_language_exceptions.json"
README = "docs/history/migrations/first-hit163-terminal58-reconciliation/README.md"
SUBJECTS = (LANGUAGE, README)
STAGE_PATHS = (LANGUAGE, README, LANGUAGE, LANGUAGE)
LANGUAGE_STEPS = ((217, 6, 223), (223, 1, 224), (224, 1, 225))
BASELINE = "517b895d18591aaa1fb7730d1e016de89cc23153"
PRESERVED = "accepted_post14d_integration"
KEY = "accepted_exact_metadata_owner_composition"
FILE_CAP = 201326592

def need(value,label):
    if not value:
        raise ValueError(label)

def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

def table_operation(table):
    need(table.get("schema") == "p196.declared-exact-metadata-transition.v1"
         and table.get("new_files") == [] and table.get("removed_files") == []
         and all(table.get("counts",{}).get(k)==v for k,v in
                 (("added",0),("modified",1),("deleted",0)))
         and table["counts"]["base_files"]==table["counts"]["target_files"],
         "EXACT_ONE_M_TABLE")
    rows=table.get("modified_files")
    need(isinstance(rows,list) and len(rows)==1, "ONE_METADATA_ROW")
    row=rows[0]
    need(row.get("status")=="M" and row.get("path") in SUBJECTS
         and row["before"]["mode"]==row["after"]["mode"]=="100644"
         and row["before"]["type"]==row["after"]["type"]=="blob",
         "FIXED_METADATA_PATH_AND_MODE")
    for field in ("before","after"):
        p=row[field+"_identity"]
        need(row[field]["sha"]==p["git_blob"] and row[field]["size"]==p["bytes"],
             "PHYSICAL_WHOLE_IDENTITY:"+field)
        need(table["whole_"+field]==p, "TABLE_WHOLE_JOIN:"+field)
    return row

def exact_one_modified(A,I,before,after,operation):
    path=operation["path"]
    need(set(before)==set(after), "NO_PHYSICAL_ADDITIONS_OR_DELETIONS")
    changed=[p for p in before if before[p]!=after[p]]
    need(changed==[path], "EXACT_ONE_PHYSICAL_METADATA_CHANGE")
    for key,tree in (("before",before),("after",after)):
        expected=operation[key+"_identity"]
        need(tree[path]=={"mode":"100644","git_blob":expected["git_blob"],"bytes":expected["bytes"]},
             "EXACT_PHYSICAL_METADATA_TUPLE:"+key)
    for root in ("lean","tools",".github","calculation","reports","results","reproduction"):
        left={p:r for p,r in before.items() if p==root or p.startswith(root+"/")}
        right={p:r for p,r in after.items() if p==root or p.startswith(root+"/")}
        need(left==right, "PROTECTED_ROOT_LITERAL:"+root)
    return {"changed":[path],"added":0,"modified":1,"deleted":0,
            "before_files":len(before),"after_files":len(after)}

def metadata_body_inverse(A,E,L,table,before,after):
    row=table_operation(table)
    A.authenticate(before,row["before_identity"],"metadata before")
    A.authenticate(after,row["after_identity"],"metadata after")
    h=table["whole_byte_inverse"]
    if row["path"]==LANGUAGE:
        patch={"offset":h["utf8_offset"],"old":"","new":h["insert_utf8"]}
        A.authenticate(h["insert_utf8"].encode("utf-8"),h["insert_identity"],"language insertion")
        old,new=json.loads(before),json.loads(after)
        counts=table["exception_counts"]
        triple=(counts["before"],counts["added"],counts["after"])
        need(triple in LANGUAGE_STEPS and len(old["exceptions"])==triple[0]
             and len(new["exceptions"])==triple[2]
             and len(table["exact_exception_additions"])==triple[1]
             and triple[0]+triple[1]==triple[2], "EXACT_LANGUAGE_EXCEPTION_STEP")
        need(new["exceptions"]==old["exceptions"]+table["exact_exception_additions"],
             "EXACT_APPENDED_LANGUAGE_ROWS")
        need({k:v for k,v in new.items() if k!="exceptions"}==
             {k:v for k,v in old.items() if k!="exceptions"}, "OTHER_LANGUAGE_FIELDS_LITERAL")
    else:
        patch={"offset":h["utf8_offset"],"old":h["old_utf8"],"new":h["new_utf8"]}
        A.authenticate(h["old_utf8"].encode("utf-8"),h["old_identity"],"README old span")
        A.authenticate(h["new_utf8"].encode("utf-8"),h["new_identity"],"README new span")
    need(E.forward(before,[patch])==after and L.restore_edits(after,[patch])==before,
         "WHOLE_METADATA_DOCUMENT_FORWARD_AND_INVERSE")
    return patch

def selected_rows(document,locations,text,migration,path):
    result={"moves":[],"edits":[],"new_files":[]}
    for collection in result:
        for index,row in enumerate(document[collection]):
            target=row.get("new_path") if collection=="moves" else row.get("path")
            if collection=="edits":
                target=migration.resolve(target)
            if target==path:
                start,end=locations[collection][index]
                result[collection].append({"pointer":[collection,index],"row":row,
                    "raw":text[start:end].encode("utf-8")})
    need(all(len(v)<=1 for v in result.values()), "UNIQUE_METADATA_OWNER")
    return result

def admitted_language_owner(A,I,original_input,report_raw,admission_raw,selection):
    A.authenticate(report_raw,selection["owner_report"],"complete original owner report")
    A.authenticate(admission_raw,selection["owner_admission"],"genuine Root owner DATA")
    report,admission=I.parsed(report_raw),I.parsed(admission_raw)
    need(admission.get("schema")=="p196.Root-exact-metadata-owner-DATA.v1"
         and admission.get("status")=="ACCEPTED_EXACT_METADATA_OWNER_OBSERVATION"
         and admission.get("subject")==LANGUAGE
         and admission.get("owner_report")==selection["owner_report"]
         and admission.get("input_ledger")==A.identity(original_input),
         "GENUINE_EXACT_LANGUAGE_OWNER_ADMISSION")
    need(report.get("schema")=="p196.exact-metadata-owner-inspection.v1"
         and report.get("status")=="READ_ONLY_OWNER_OBSERVATION"
         and report.get("subject")==LANGUAGE and report.get("owner_established") is True
         and report.get("owner_category") in {"baseline","new_files"}
         and report.get("input_ledger")==A.identity(original_input)
         and report.get("Root_DATA_adoption")==selection["original_DATA"]
         and report.get("literal_append_helper")==selection["append_helper"]
         and report.get("current_helper")==selection["owner_inspector"],
         "EXACT_OBSERVED_LANGUAGE_OWNER")
    need(admission.get("owner_category")==report["owner_category"]
         and admission.get("owners")==report["owners"]
         and admission.get("original_path")==report["original_path"]
         and admission.get("current_subject")==report["current_subject"],
         "ROOT_ADMITTED_COMPLETE_OWNER_ROWS")
    for rows in report["owners"].values():
        for owned in rows:
            start,end=owned["utf8_start"],owned["utf8_end"]
            need(type(start) is int and type(end) is int and 0<=start<end<=len(original_input),
                 "ORIGINAL_OWNER_BYTE_COORDINATES")
            raw=original_input[start:end]
            need(raw.decode("utf-8")==owned["complete_raw_row_utf8"]
                 and A.identity(raw)==owned["raw_row_identity"]
                 and I.parsed(raw)==owned["row"], "EXACT_ORIGINAL_OWNER_ROW_BYTES")
    return report

def owner_replacements(A,I,E,L,repo,document,text,locations,baseline,path,before,after,owner):
    migration=L.PhysicalMigration(repo,document)
    selected=selected_rows(document,locations,text,migration,path)
    move=selected["moves"][0] if selected["moves"] else None
    edit=selected["edits"][0] if selected["edits"] else None
    new=selected["new_files"][0] if selected["new_files"] else None
    old=migration.original_path(path)
    bp,ap=A.identity(before),A.identity(after)
    replacements={k:{} for k in selected}
    additions={k:[] for k in selected}
    accounts=[]
    if owner["owner_category"]=="new_files":
        need(old not in baseline and move is None and edit is None and new is not None,
             "EXACT_DECLARED_NEW_METADATA_OWNER")
        prior=new["row"]
        need(prior["path"]==path and prior["blob"]==bp["git_blob"] and prior["mode"]=="100644",
             "NEW_METADATA_OWNER_BEFORE")
        for field,value in (("bytes",bp["bytes"]),("sha256",bp["sha256"])):
            need(field not in prior or prior[field]==value, "NEW_METADATA_OWNER_METADATA:"+field)
        updated=copy.deepcopy(prior)
        updated.update(blob=ap["git_blob"],bytes=ap["bytes"],sha256=ap["sha256"])
        replacements["new_files"][new["pointer"][1]]=updated
        accounts.append({"collection":"new_files","index":new["pointer"][1],
                         "before":prior,"after":updated,"operation":"replace"})
    else:
        need(owner["owner_category"]=="baseline" and old in baseline and new is None,
             "EXACT_BASELINE_METADATA_OWNER")
        original=baseline[old]
        need(original["mode"]=="100644", "BASELINE_METADATA_MODE")
        need(not (old.lower().endswith(L._ARCHIVE_ENDINGS) and old not in L._GENERATED_COMPRESSED),
             "IMMUTABLE_BASELINE_ARCHIVE_REFUSAL")
        base=E.git_read(repo,["cat-file","blob",original["git_blob"]],FILE_CAP)
        base_pin=A.identity(base)
        need(base_pin["git_blob"]==original["git_blob"] and base_pin["bytes"]==original["bytes"],
             "COMPLETE_ORIGINAL_METADATA_BASELINE")
        for item in (move,edit):
            if item:
                prior=item["row"]
                need(prior["old_blob"]==base_pin["git_blob"] and prior["new_blob"]==bp["git_blob"],
                     "BASELINE_METADATA_OWNER_IDENTITIES")
                need(not prior.get("immutable",False) and prior.get("reference_policy")!="historical",
                     "IMMUTABLE_METADATA_REFUSAL")
                for field,value in (("old_mode","100644"),("new_mode","100644"),
                        ("old_bytes",base_pin["bytes"]),("old_sha256",base_pin["sha256"]),
                        ("new_bytes",bp["bytes"]),("new_sha256",bp["sha256"])):
                    need(field not in prior or prior[field]==value,"BASELINE_OWNER_METADATA:"+field)
        if edit and "content_edits" in edit["row"]:
            need(L.restore_edits(before,edit["row"]["content_edits"])==base,
                 "TRUE_BASELINE_PREIMAGE_INVERSE")
        elif not edit:
            need(before==base, "UNCHANGED_BASELINE_WITHOUT_CURRENT_EDIT")
        # Every current edit is regenerated against the exact original baseline,
        # never against the previous current document.
        hunks=E.exact_hunk(base,after)
        need(hunks and E.forward(base,hunks)==after and L.restore_edits(after,hunks)==base,
             "WHOLE_NEW_BASELINE_CONTENT_INVERSE")
        if move:
            prior=move["row"];updated=copy.deepcopy(prior)
            updated.update(new_blob=ap["git_blob"],new_bytes=ap["bytes"],new_sha256=ap["sha256"])
            if "content_edits" in updated: updated["content_edits"]=hunks
            replacements["moves"][move["pointer"][1]]=updated
            accounts.append({"collection":"moves","index":move["pointer"][1],
                             "before":prior,"after":updated,"operation":"replace"})
        if edit:
            prior=edit["row"];updated=copy.deepcopy(prior)
            updated.update(new_blob=ap["git_blob"],new_bytes=ap["bytes"],new_sha256=ap["sha256"],
                           content_edits=hunks)
            replacements["edits"][edit["pointer"][1]]=updated
            accounts.append({"collection":"edits","index":edit["pointer"][1],
                             "before":prior,"after":updated,"operation":"replace"})
        else:
            updated={"path":path,"old_blob":base_pin["git_blob"],"new_blob":ap["git_blob"],
                "old_mode":"100644","new_mode":"100644","old_bytes":base_pin["bytes"],
                "new_bytes":ap["bytes"],"old_sha256":base_pin["sha256"],"new_sha256":ap["sha256"],
                "reason":"Exact separately adopted metadata transition; complete original baseline inverse retained.",
                "content_edits":hunks}
            additions["edits"].append(updated)
            accounts.append({"collection":"edits","index":len(document["edits"]),
                             "before":None,"after":updated,"operation":"append"})
    if path==LANGUAGE:
        need(old==owner["original_path"],"ADMITTED_ORIGINAL_PATH")
        for key,rows in selected.items():
            expected=owner["owners"][key]
            need(len(rows)==len(expected),"ADMITTED_OWNER_COLLECTION:"+key)
            for actual,known in zip(rows,expected):
                need(actual["row"]==known["row"] and A.identity(actual["raw"])==known["raw_row_identity"],
                     "ADMITTED_COMPLETE_OWNER_LITERAL:"+key)
    else:
        need(owner["owner_category"]=="new_files" and new is not None
             and new["row"]==owner["row"],"EXACT_PRIOR_A_README_ROW")
    return replacements,additions,accounts

def chained_language_owner(A,L,repo,document,text,locations,original_owner,previous_account,before):
    """Continue only the exact owner produced by the immediately previous language transition."""
    migration=L.PhysicalMigration(repo,document)
    selected=selected_rows(document,locations,text,migration,LANGUAGE)
    expected={key:{} for key in selected}
    for row in previous_account["owner_rows"]:
        need(row["collection"] in expected and row["after"] is not None,
             "PREVIOUS_LANGUAGE_OWNER_ACCOUNTING")
        need(row["index"] not in expected[row["collection"]],"UNIQUE_PREVIOUS_LANGUAGE_OWNER_ROW")
        expected[row["collection"]][row["index"]]=row["after"]
    owner=copy.deepcopy(original_owner)
    owner["current_subject"]=A.identity(before)
    owner["owners"]={key:[] for key in selected}
    for key,rows in selected.items():
        need(len(rows)==len(expected[key]),"CHAINED_LANGUAGE_OWNER_DOMAIN:"+key)
        for row in rows:
            need(expected[key].get(row["pointer"][1])==row["row"],
                 "CHAINED_LANGUAGE_OWNER_EXACT_PRIOR_AFTER:"+key)
            owner["owners"][key].append({"pointer":row["pointer"],"row":row["row"],
                                        "raw_row_identity":A.identity(row["raw"])})
    need(migration.original_path(LANGUAGE)==original_owner["original_path"],
         "CHAINED_LANGUAGE_ORIGINAL_PATH")
    return owner

def compose_document(A,I,E,L,repo,original,baseline,trees,tables,bodies,language_owner,context):
    need(len(tables)==4 and len(trees)==5 and len(bodies)==4,"FOUR_EXACT_METADATA_STAGES")
    need(bodies[0][1]==bodies[2][0] and bodies[2][1]==bodies[3][0],
         "REPEATED_LANGUAGE_WHOLE_BODY_CHAIN")
    before_text,old_doc,_,_,_=E.parse_manifest(original)
    need(old_doc.get("schema_version")==1 and old_doc.get("base_commit")==BASELINE
         and isinstance(old_doc.get(PRESERVED),dict) and KEY not in old_doc,
         "EXACT_CURRENT_LEDGER_BEFORE_METADATA")
    old_receipts=copy.deepcopy(old_doc[PRESERVED])
    E.logical_current_check(L.PhysicalMigration(repo,old_doc),A.logical_tree(baseline),A.logical_tree(trees[0]))
    current=original
    stage_patches=[]
    accounting=[]
    body_pairs=[]
    previous_language_account=None
    for number,(table,(before,after)) in enumerate(zip(tables,bodies)):
        op=table_operation(table)
        need(op["path"]==STAGE_PATHS[number],"EXACT_METADATA_STAGE_ORDER")
        if op["path"]==LANGUAGE:
            need(tuple(table["exception_counts"][k] for k in ("before","added","after")) ==
                 LANGUAGE_STEPS[0 if number==0 else number-1], "EXACT_ORDERED_LANGUAGE_COUNTS")
        if number:
            need(tables[number-1]["source_target"]==table["source_base"],"METADATA_PHYSICAL_CHAIN")
        need(len(trees[number])==table["counts"]["base_files"] and
             len(trees[number+1])==table["counts"]["target_files"],"EXACT_METADATA_TREE_COUNTS")
        physical=exact_one_modified(A,I,trees[number],trees[number+1],op)
        body_patch=metadata_body_inverse(A,E,L,table,before,after)
        text,doc,locations,arrays,close=E.parse_manifest(current)
        if number==0:
            owner=language_owner
            need(owner["current_subject"]==op["before_identity"],"ADMITTED_LANGUAGE_DOCUMENT")
        elif number==1:
            prior=table["exact_prior_A_row"]
            owner={"owner_category":"new_files","row":prior["value"]}
            need(A.identity(encoded(prior["value"]))==prior["identity"],
                 "WHOLE_PRIOR_A_README_ROW")
        else:
            owner=chained_language_owner(A,L,repo,doc,text,locations,language_owner,
                                        previous_language_account,before)
            need(owner["current_subject"]==op["before_identity"],
                 "CHAINED_LANGUAGE_DOCUMENT")
        replacements,additions,rows=owner_replacements(A,I,E,L,repo,doc,text,locations,baseline,
                                                      op["path"],before,after,owner)
        splices=[]
        for collection in ("moves","edits","new_files"):
            splices+=E.array_splices(text,collection,locations[collection],arrays[collection],
                                     replacements[collection],set(),additions[collection])
        patches=E.byte_patches(current,text,splices)
        newer=E.forward(current,patches)
        need(len(newer)<=FILE_CAP and L.restore_edits(newer,patches)==current,
             "WHOLE_METADATA_LEDGER_STAGE_INVERSE")
        newdoc=I.parsed(newer)
        need(set(newdoc)==set(doc),"NO_IMPLICIT_STAGE_TOP_LEVEL_FIELDS")
        for key,value in doc.items():
            if key not in replacements:
                need(newdoc[key]==value,"ALL_NONOWNER_TOP_LEVEL_LITERAL:"+key)
        for collection in replacements:
            expected=[replacements[collection].get(i,row) for i,row in enumerate(doc[collection])]
            expected+=additions[collection]
            need(newdoc[collection]==expected,"EXACT_OWNER_ROWS_AND_ORDER:"+collection)
        need(newdoc[PRESERVED]==old_receipts,"LITERAL_ACCEPTED_POST14D_INTEGRATION")
        E.logical_current_check(L.PhysicalMigration(repo,newdoc),A.logical_tree(baseline),
                                A.logical_tree(trees[number+1]))
        if number==1:
            row=next(r for r in newdoc["new_files"] if r["path"]==README)
            need(row==table["current_canonical_row"] and
                 A.identity(encoded(row))==table["current_canonical_row_identity"],
                 "EXACT_CURRENT_README_TABLE_ROW")
        stage_patches.append({"stage":table["stage"],"before":A.identity(current),"after":A.identity(newer),
                              "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True})
        accounting.append({"stage":table["stage"],"path":op["path"],"owner_rows":rows,
                           "physical_delta":physical,"source_base":table["source_base"],
                           "source_target":table["source_target"]})
        if op["path"]==LANGUAGE:
            previous_language_account=accounting[-1]
        body_pairs.append({"path":op["path"],"before":op["before_identity"],"after":op["after_identity"],
                           "complete_before_utf8":before.decode("utf-8"),"complete_after_utf8":after.decode("utf-8"),
                           "forward":[body_patch],"whole_inverse":True})
        current=newer
    text,document,_,_,close=E.parse_manifest(current)
    continuation={"schema":"p196.exact-metadata-owner-continuation.v1",
        "status":"EXACT_METADATA_SOURCE_EXPORT_CURRENT_GATES_PENDING",
        "input_map":A.identity(original),"metadata_stages":accounting,"context":context,
        "original_A_tables_unchanged":True,"accepted_post14d_integration_literal":True,
        "historical_approval_records":227,"native_acceptance":None,"canonical_gate_result":None}
    insertion=",\n  "+json.dumps(KEY)+": "+json.dumps(continuation,ensure_ascii=False,indent=2,
                                                      allow_nan=False).replace("\n","\n  ")+"\n"
    patches=E.byte_patches(current,text,[(close,close,insertion,"top-level/"+KEY)])
    final=E.forward(current,patches)
    need(len(final)<=FILE_CAP and len(patches)==1 and patches[0]["old"]==""
         and L.restore_edits(final,patches)==current,"ONE_EXPLICIT_METADATA_PROVENANCE_INSERTION")
    stage_patches.append({"stage":"metadata-owner-provenance","before":A.identity(current),
                          "after":A.identity(final),"coordinate_unit":"original UTF-8 bytes",
                          "forward":patches,"whole_inverse":True})
    inverse=final
    for stage in reversed(stage_patches):
        need(A.identity(inverse)==stage["after"],"STAGED_WHOLE_INVERSE_AFTER")
        inverse=L.restore_edits(inverse,stage["forward"])
        need(A.identity(inverse)==stage["before"],"STAGED_WHOLE_INVERSE_BEFORE")
    need(inverse==original,"WHOLE_FOUR_METADATA_TRANSITION_INVERSE")
    finaldoc=I.parsed(final)
    need(finaldoc[PRESERVED]==old_receipts and set(finaldoc)==set(old_doc)|{KEY},
         "PRESERVED_APPROVALS_AND_EXACT_TOP_LEVEL_DOMAIN")
    E.logical_current_check(L.PhysicalMigration(repo,finaldoc),A.logical_tree(baseline),A.logical_tree(trees[-1]))
    return final,stage_patches,accounting,body_pairs

def direct_fourth_plan(A,I,selection,table,expected_parents):
    retained=selection["original_fourth_plan"]
    raw=retained["complete_utf8"].encode("utf-8")
    A.authenticate(raw,retained["identity"],"complete original fourth metadata plan")
    plan=I.parsed(raw)
    need(retained["identity"]=={"bytes":4395,
         "sha256":"5befa0c0b04a1486323b3ed69ecf70a481f03f060e44978d540de57b6a13bc39",
         "git_blob":"565d38f66d226f4f87fd8381d287cfca30892edd"}
         and table.get("original_metadata_plan")==retained
         and table.get("original_metadata_table") is None,
         "EXACT_DIRECT_FOURTH_ORIGINAL_PLAN")
    need(plan.get("schema")=="p196.fixed4cfd-language-composition.v1"
         and plan.get("active_path")==LANGUAGE
         and plan.get("before")==table["whole_before"]
         and plan.get("after")==table["whole_after"]
         and plan.get("exception_additions")==table["exact_exception_additions"]
         and (plan.get("prior_exception_count"),plan.get("added_exception_count"),
              plan.get("after_exception_count"))==(224,1,225)
         and table["exception_counts"]=={"before":224,"added":1,"after":225},
         "DIRECT_FOURTH_EXACT_PLAN_SEMANTICS")
    p=plan["append"];h=table["whole_byte_inverse"]
    need(h.get("utf16_offset")==p["utf16_offset"]
         and h.get("utf8_offset")==p["utf8_offset"]
         and h.get("insert_utf8")==p["inserted_utf8"]
         and h.get("insert_identity")==p["inserted_identity"],
         "DIRECT_FOURTH_EXACT_WHOLE_INVERSE")
    prior=plan["required_prior_transition"]
    original_third=selection["original_metadata_tables"][2]
    third_raw=original_third["complete_utf8"].encode("utf-8")
    A.authenticate(third_raw,original_third["identity"],"complete original third metadata table")
    third=I.parsed(third_raw)
    need(prior.get("table")==original_third["identity"]
         and prior.get("before")==third["whole_before"]["git_blob"]
         and prior.get("after")==third["whole_after"]["git_blob"]
         and table["whole_before"]==third["whole_after"],
         "DIRECT_FOURTH_PRIOR_THIRD_TABLE")
    need(expected_parents==[table["source_base"]["commit"]],
         "DIRECT_FOURTH_SOLE_ACTUAL_PARENT")
    return plan

def selected_transitions(A,I,selection):
    selected=selection["Root_A_intake_adoption"]
    A.authenticate(selected["complete_utf8"].encode("utf-8"),selected["identity"],"genuine A intake adoption")
    root=I.parsed(selected["complete_utf8"].encode("utf-8"))
    need(root.get("schema")=="p196.root-physical-intake-adoption.v1"
         and root.get("status")=="ACCEPTED_PHYSICAL_PRESERVATION_INTAKE"
         and A.source_tuple(root["candidate"])==selection["append_source_target"],
         "GENUINE_SELECTED_A_INTAKE")
    need(len(selection["metadata_tables"])==len(selection["Root_physical_adoptions"])==4
         and len(selection["original_metadata_tables"])==3,
         "FOUR_GENUINE_PHYSICAL_METADATA_ADOPTIONS")
    tables=[]
    semantic_keys=("schema","new_files","removed_files","modified_files","whole_before","whole_after",
                   "whole_byte_inverse","exact_exception_additions","exception_counts","prior_A_table",
                   "exact_prior_A_row","current_canonical_row","current_canonical_row_identity",
                   "historical_manifest_correspondence")
    for index,(chosen,record) in enumerate(zip(selection["metadata_tables"],
            selection["Root_physical_adoptions"])):
        raw=chosen["complete_utf8"].encode("utf-8")
        A.authenticate(raw,chosen["identity"],"whole selected metadata table")
        table=I.parsed(raw);operation=table_operation(table)
        if index<3:
            original=selection["original_metadata_tables"][index]
            oldraw=original["complete_utf8"].encode("utf-8")
            A.authenticate(oldraw,original["identity"],"whole original metadata table")
            old=I.parsed(oldraw)
            retained=table.get("original_metadata_table",{})
            need(retained.get("identity")==original["identity"]
                 and retained.get("complete_utf8")==original["complete_utf8"],
                 "WHOLE_ORIGINAL_METADATA_TABLE_RETAINED")
        else:
            direct_fourth_plan(A,I,selection,table,chosen["ordered_parents"])
        need(table.get("original_A_tables_unchanged") is True
             and table.get("current_A_join",{}).get("target")==selection["append_source_target"]
             and table["current_A_join"].get("table")==selection["latest_A_table"],
             "EXACT_REBASED_CURRENT_A_JOIN")
        if index<3:
            for key in semantic_keys:
                need((key in table)==(key in old) and table.get(key)==old.get(key),
                     "ORIGINAL_METADATA_SEMANTICS_LITERAL:"+key)
        need(table["counts"]["base_files"]==table["counts"]["target_files"]==selection["derived_files"],
             "REBASED_METADATA_COMPLETE_FILE_COUNT")
        A.authenticate(record["complete_utf8"].encode("utf-8"),record["identity"],"genuine M physical adoption")
        adoption=I.parsed(record["complete_utf8"].encode("utf-8"))
        expected_parents=chosen["ordered_parents"]
        proof=table["physical_proof"]
        need(proof.get("base")==table["source_base"] and proof.get("target")==table["source_target"]
             and proof.get("ordered_parents")==expected_parents
             and proof.get("whole_tree_forward_inverse") is True,
             "COMPLETE_REBASED_PHYSICAL_PROOF_JOIN")
        if index<3:
            need(len(expected_parents)==2 and expected_parents[0]==table["source_base"]["commit"]
                 and expected_parents[1]==old["source_target"]["commit"],"REBASED_ORDERED_PARENT_PROVENANCE")
        need(adoption.get("schema")=="p196.root-physical-metadata-adoption.v1"
             and adoption.get("status")=="ACCEPTED_PHYSICAL_METADATA_TRANSITION"
             and adoption.get("exact_transition_table")==chosen["identity"]
             and adoption.get("A_intake_adoption")==selected["identity"]
             and A.source_tuple(adoption["candidate"])==table["source_target"]
             and adoption["candidate"]["parents"]==expected_parents
             and adoption.get("physical_delta")=={"added":0,"modified":1,"deleted":0}
             and adoption.get("whole_forward_inverse_verified") is True
             and adoption.get("historical_tables_unchanged") is True
             and adoption.get("operative_math_inputs_unchanged") is True,
             "GENUINE_EXACT_PHYSICAL_METADATA_ADOPTION")
        need(adoption.get("ledger_registration_execution") is None
             and adoption.get("distinct_prospective_registration_admission")==selection["selected_registration_admission"]["identity"]
             and adoption.get("ledger_composition") is None
             and adoption.get("current_native") is None,"PHYSICAL_IS_NOT_OWNER_OR_NATIVE_ADMISSION")
        need(operation["path"]==STAGE_PATHS[index],"EXACT_ADOPTED_METADATA_ORDER")
        if index==0:
            need(table["source_base"]==selection["append_source_target"],"EXACT_CURRENT_A_TO_METADATA")
        else:
            need(tables[-1]["source_target"]==table["source_base"],"EXACT_REBASED_METADATA_CHAIN")
        tables.append(table)
    need(tables[-1]["source_target"]==selection["final_physical_target"],
         "COMPLETE_SELECTED_PHYSICAL_M_CHAIN")
    need(tables[0]["whole_after"]==tables[2]["whole_before"] and
         tables[2]["whole_after"]==tables[3]["whole_before"],"REPEATED_LANGUAGE_WHOLE_IDENTITY_CHAIN")
    return tables

# The runtime adapter consumes the same-job successful append outputs. It never
# reruns the accepted append helper or treats physical adoption as owner admission.
INSPECTOR_PIN = {"bytes":20507,"sha256":"8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78","git_blob":"3bfed4a4433744b0d3c1932b5896feab02e07e3d"}
REGISTRATION_PIN = {"bytes":16076,"sha256":"3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3","git_blob":"81d7018d7811329fd62575ad1340130c914a3e8a"}
OUTPUTS = {"input.manifest.json","composed.manifest.json","metadata.patches.json",
           "owner-accounting.json","source-pairs.jsonl","candidate-plan.json",
           "metadata-report.json","terminal.json"}
TOTAL_OUTPUT_CAP = 805306368
STATE = {"stage":"start","outputs":{},"repository_mutated":False,
         "git_objects_created":False,"refs_changed":False,"native_commands":0}

def runtime_libraries(root):
    path=root/"inspect_metadata_owner.py"
    need(path.is_file() and not path.is_symlink() and path.stat().st_nlink==1
         and path.stat().st_size==INSPECTOR_PIN["bytes"],"EXACT_INSPECTOR_LIBRARY_FILE")
    raw=path.read_bytes()
    value={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
           "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}
    need(value==INSPECTOR_PIN,"EXACT_INSPECTOR_LIBRARY_IDENTITY")
    spec=importlib.util.spec_from_file_location("_literal_metadata_owner_inspector",path)
    module=importlib.util.module_from_spec(spec);sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    A=module.load_append(root)
    I,E,L=A.load_libraries(root)
    registration_path=root/"register_exact_metadata.py"
    need(registration_path.is_file() and not registration_path.is_symlink()
         and registration_path.stat().st_nlink==1
         and registration_path.stat().st_size==REGISTRATION_PIN["bytes"],
         "EXACT_REGISTRATION_LIBRARY_FILE")
    registration_raw=registration_path.read_bytes()
    A.authenticate(registration_raw,REGISTRATION_PIN,"literal one-path registration constructor")
    registration_spec=importlib.util.spec_from_file_location("_exact_metadata_registration",registration_path)
    registration=importlib.util.module_from_spec(registration_spec)
    sys.modules[registration_spec.name]=registration
    registration_spec.loader.exec_module(registration)
    return A,I,E,L,module,registration

def complete_append_phase(A,I,path,sha):
    raw=A.read_file(path,1048576)
    need(A.digest(sha,64) and A.identity(raw)["sha256"]==sha,"EXACT_APPEND_PHASE_SELECTION")
    phase=I.parsed(raw);label=phase.get("label")
    need(isinstance(label,str) and label.endswith("-accepted-ledger-append")
         and path.name==label+".result.json"
         and type(phase.get("exit_code")) is int and phase["exit_code"]==0
         and phase.get("status")=="PASS" and phase.get("failure") is None
         and phase.get("spawn_outcome")=="PROCESS_RETURNED"
         and phase.get("stream_complete") is True and phase.get("overflow") is False
         and phase.get("cleanup",{}).get("complete") is True
         and not phase["cleanup"].get("survivors") and not phase["cleanup"].get("errors"),
         "ACTUAL_COMPLETE_SUCCESSFUL_APPEND_PROCESS")
    need(set(phase.get("streams",{}))=={"stdout","stderr"},"BOTH_APPEND_PROCESS_STREAMS")
    for name,row in phase["streams"].items():
        stream=path.parent/(label+"."+name)
        need(Path(row["path"])==stream,"EXACT_APPEND_STREAM_PATH")
        A.authenticate(A.read_file(stream,67108864),row["identity"],"complete append "+name)
    return {"identity":A.identity(raw),"complete_record":phase,
            "scope":"Same-job child process, complete stdout/stderr and cleanup; no native acceptance."}

def complete_append_input(A,I,E,L,folder,selection,phase):
    need(folder.is_dir() and not folder.is_symlink()
         and {p.name for p in folder.iterdir()}==A.APPEND_FILES,"EXACT_EIGHT_APPEND_FILES")
    selected={}
    terminal_raw=A.read_file(folder/"terminal.json",1048576)
    terminal=I.parsed(terminal_raw)
    need(terminal.get("schema")=="p196.ledger-append.terminal.v1"
         and terminal.get("status")=="SUCCESS" and terminal.get("genuine_input_authenticated") is True
         and terminal.get("native_commands")==0 and terminal.get("refs_changed") is False,
         "CURRENT_SUCCESSFUL_APPEND_TERMINAL")
    pins=dict(terminal.get("outputs",{}))
    need(set(pins)==A.APPEND_FILES-{"terminal.json"},"ALL_SEVEN_APPEND_OUTPUT_IDENTITIES")
    pins["terminal.json"]=A.identity(terminal_raw)
    for name in sorted(A.APPEND_FILES):
        raw=A.read_file(folder/name,A.FILE_CAP)
        A.authenticate(raw,pins[name],"complete same-job append/"+name)
        if name in {"input.manifest.json","appended.manifest.json","append.patches.json",
                    "candidate-plan.json","append-report.json","tree-proof.json"}:
            selected[name]=raw
    before,after=selected["input.manifest.json"],selected["appended.manifest.json"]
    need(A.identity(before)==selection["current_successful_input"],"SAME_GENUINE_DATA584_LEDGER")
    report=I.parsed(selected["append-report.json"])
    need(report.get("schema")=="p196.ledger-append.report.v1"
         and report.get("status")=="EXACT_APPEND_EXPORT_ONLY"
         and report.get("helper")==selection["append_helper"]
         and report.get("profile")==selection["append_profile"]
         and report.get("table")==selection["append_table"]
         and report.get("source_target")==selection["append_source_target"]
         and report.get("before")==pins["input.manifest.json"]
         and report.get("after")==pins["appended.manifest.json"]
         and report.get("whole_manifest_inverse") is True
         and report.get("whole_old_bytes_preserved") is True
         and report.get("historical_approval_records")==227
         and report.get("unchanged_preservation_receipt")==A.RECEIPT_PIN
         and report.get("repository_mutated") is False and report.get("git_objects_created") is False
         and report.get("refs_changed") is False and report.get("native_commands")==0
         and report.get("actual_candidate") is None
         and report.get("input_custody",{}).get("Root_DATA_adoption")==selection["original_DATA"],
         "EXACT_SAME_JOB_APPEND_REPORT")
    need(report.get("output_identities_before_report")==
         {n:p for n,p in pins.items() if n not in {"append-report.json","terminal.json"}},
         "COMPLETE_APPEND_REPORT_OUTPUT_JOIN")
    patches=I.parsed(selected["append.patches.json"])
    need(patches.get("before")==pins["input.manifest.json"]
         and patches.get("after")==pins["appended.manifest.json"]
         and patches.get("coordinate_unit")=="original UTF-8 bytes"
         and patches.get("whole_inverse") is True and patches.get("all_other_bytes_literal") is True
         and patches.get("profile")==selection["append_profile"]
         and patches.get("table")==selection["append_table"]
         and len(patches["forward"])==2 and all(p["old"]=="" for p in patches["forward"]),
         "LITERAL_TWO_INSERTION_APPEND_CONTRACT")
    need(E.forward(before,patches["forward"])==after
         and L.restore_edits(after,patches["forward"])==before,"COMPLETE_CURRENT_APPEND_WHOLE_INVERSE")
    plan=I.parsed(selected["candidate-plan.json"])
    need(report.get("candidate_plan")==pins["candidate-plan.json"]
         and plan["operation"]["action"]=="M" and plan["operation"]["path"]==A.MANIFEST
         and plan["operation"]["after"]==pins["appended.manifest.json"],"CURRENT_APPEND_PLAN_JOIN")
    A.verify_input_plan(I,plan,selection["append_source_target"],pins["appended.manifest.json"])
    proof=I.parsed(selected["tree-proof.json"])
    need(proof.get("source_target")==selection["append_source_target"]
         and proof.get("all_before_and_after_leaf_domains_checked") is True
         and proof.get("whole_trees_rehashed") is True
         and proof.get("actual_target_files")==selection["derived_files"],"CURRENT_APPEND_TREE_PROOF")
    need(I.parsed(before)[PRESERVED]==I.parsed(after)[PRESERVED],
         "ALL_PRIOR_POST14D_APPROVALS_LITERAL")
    return before,after,{"phase":phase,"terminal":pins["terminal.json"],"report":pins["append-report.json"],
        "files":pins,"input_inverse":True,"same_job_append_complete":True,"native_acceptance":None}

def runtime_owner_binding(A,I,selection,selection_pin,binding_raw,report_raw,admission_raw,original):
    binding=I.parsed(binding_raw)
    need(binding.get("schema")=="p196.exact-metadata-owner-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_EXACT_OBSERVED_OWNER"
         and binding.get("selection")==selection_pin
         and binding.get("original_DATA")==selection["original_DATA"]
         and binding.get("input_ledger")==A.identity(original)
         and binding.get("subject")==LANGUAGE
         and binding.get("execution_authority") is None,"EXACT_OWNER_BINDING_SCOPE")
    current=dict(selection,owner_report=binding["owner_report"],owner_admission=binding["owner_admission"])
    owner=admitted_language_owner(A,I,original,report_raw,admission_raw,current)
    return owner,{"binding":A.identity(binding_raw),"owner_report":current["owner_report"],
                  "owner_admission":current["owner_admission"],"subject":LANGUAGE}

def runtime_registration_binding(A,I,P,R,selection,selection_pin,binding_raw,report_raw,admission_raw,original):
    binding=I.parsed(binding_raw)
    need(binding.get("schema")=="p196.exact-metadata-registration-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_EXACT_UNDECLARED_REGISTRATION"
         and binding.get("selection")==selection_pin
         and binding.get("original_DATA")==selection["original_DATA"]
         and binding.get("input_ledger")==A.identity(original)
         and binding.get("subject")==LANGUAGE
         and binding.get("registration_constructor")==REGISTRATION_PIN
         and binding.get("registration_admission")==selection["selected_registration_admission"]["identity"]
         and binding.get("original_owner_category")=="undeclared"
         and binding.get("original_owner_established") is False
         and binding.get("execution_authority") is None,"EXACT_REGISTRATION_BINDING_SCOPE")
    current=dict(selection,owner_report=binding["owner_report"],
                 owner_admission=binding["registration_admission"])
    evidence=R.admitted_registration(A,I,P,current,report_raw,admission_raw)
    return evidence,{"binding":A.identity(binding_raw),"owner_report":current["owner_report"],
                     "registration_admission":current["owner_admission"],"subject":LANGUAGE,
                     "original_owner_category":"undeclared","original_owner_established":False}

def output_file(A,out,name,data):
    need(name in OUTPUTS|{"failure.json"} and name not in STATE["outputs"]
         and len(STATE["outputs"])<9,"EXACT_METADATA_OUTPUT_DOMAIN")
    need(len(data)<=FILE_CAP and sum(p["bytes"] for p in STATE["outputs"].values())+len(data)<=TOTAL_OUTPUT_CAP,
         "BOUNDED_METADATA_OUTPUT")
    path=out/name
    with path.open("xb") as stream:
        need(stream.write(data)==len(data),"COMPLETE_METADATA_WRITE")
        stream.flush();os.fsync(stream.fileno())
    expected=A.identity(data)
    A.authenticate(A.read_file(path),expected,"metadata output readback/"+name)
    STATE["outputs"][name]=expected
    return expected

def runtime_run(args):
    root=Path(args.inputs).resolve(strict=True);repo=Path(args.repo).resolve(strict=True)
    out=Path(args.out).absolute()
    need(repo.is_dir() and out.parent.is_dir() and not out.exists() and not out.is_symlink()
         and not out.resolve().is_relative_to(repo),"FRESH_EXTERNAL_METADATA_OUTPUT")
    out.mkdir(mode=0o700)
    A=None
    try:
        STATE["stage"]="literal-libraries"
        A,I,E,L,P,R=runtime_libraries(root);I.install_limits()
        raw=A.read_file(Path(args.selection),2097152)
        need(A.digest(args.selection_sha256,64)
             and A.identity(raw)["sha256"]==args.selection_sha256,"EXACT_METADATA_SELECTION")
        selection=I.parsed(raw);selection_pin=A.identity(raw)
        need(selection.get("schema")=="p196.exact-metadata-owner-selection.v1"
             and selection.get("authority") is None and selection.get("native_acceptance") is None,
             "INERT_METADATA_SELECTION")
        tables=selected_transitions(A,I,selection)
        STATE["stage"]="same-job-eight-file-append"
        phase=complete_append_phase(A,I,Path(args.append_phase),args.append_phase_sha256)
        original,appended,append_custody=complete_append_input(A,I,E,L,Path(args.append_output),selection,phase)
        adoption_raw=A.read_file(Path(args.input_adoption),1048576)
        A.authenticate(adoption_raw,selection["original_DATA"],"original genuine DATA584")
        adoption=I.parsed(adoption_raw)
        need(adoption.get("schema")=="p196.Root-ledger-input-DATA.v1"
             and adoption.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
             and adoption.get("current_successful_input")==A.identity(original)
             and adoption.get("actual_source_process_complete") is True
             and type(adoption.get("actual_source_process_exit")) is int
             and adoption["actual_source_process_exit"]==0,"ORIGINAL_SUCCESSFUL_DATA_SCOPE")
        STATE["stage"]="genuine-exact-registration-admission"
        binding_raw=A.read_file(Path(args.owner_binding),1048576)
        need(A.digest(args.owner_binding_sha256,64)
             and A.identity(binding_raw)["sha256"]==args.owner_binding_sha256,"EXACT_OWNER_BINDING_SELECTION")
        registration_evidence,owner_custody=runtime_registration_binding(A,I,P,R,selection,selection_pin,binding_raw,
            A.read_file(Path(args.owner_report),16777216),A.read_file(Path(args.owner_admission),1048576),original)
        STATE["stage"]="whole-physical-metadata-chain"
        need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==
             selection["append_source_target"]["commit"],"UNCHANGED_A_ONLY_CHECKOUT")
        need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]),"CLEAN_METADATA_INPUT")
        baseline=A.size_tree(I,E,repo,{"commit":BASELINE,"tree":A.BASELINE_TREE})
        tuples=[selection["append_source_target"]]+[t["source_target"] for t in tables]
        trees=[A.size_tree(I,E,repo,selected) for selected in tuples]
        for tree in trees:
            need(len(tree)==selection["derived_files"],"UNCHANGED_METADATA_FILE_COUNT")
            for path,expected in ((A.PRESERVATION,A.RECEIPT_PIN),
                                  ("tools/physical_migration.py",A.LIBRARIES["physical_migration.py"]),
                                  ("tools/audit_preservation.py",A.AUDIT_PIN)):
                need(tree.get(path)=={"mode":"100644","git_blob":expected["git_blob"],"bytes":expected["bytes"]},
                     "LITERAL_METADATA_ACTIVE_SUPPORT:"+path)
        receipt=A.read_file(E.repository_file(repo,A.PRESERVATION))
        A.authenticate(receipt,A.RECEIPT_PIN,"whole227 receipt")
        need(len(I.parsed(receipt)["changes"])==227,"EXACT_227_RECORDS")
        bodies=[]
        for table in tables:
            row=table_operation(table);pair=[]
            for side in ("before","after"):
                expected=row[side+"_identity"]
                body=E.git_read(repo,["cat-file","blob",expected["git_blob"]],expected["bytes"]+1)
                A.authenticate(body,expected,"whole actual metadata "+side)
                pair.append(body)
            bodies.append(tuple(pair))
        STATE["stage"]="exact-one-path-owner-registration"
        registered,registration_patch,registration_account,owner=R.register(
            A,I,E,L,P,repo,original,appended,baseline,trees[0],bodies[0][0],selection,registration_evidence)
        STATE["stage"]="four-exact-ledger-owner-transitions"
        context={"selection":selection_pin,"original_DATA":selection["original_DATA"],
                 "same_job_append":append_custody,"owner_registration":owner_custody,
                 "registration_accounting":registration_account,
                 "Root_A_intake_adoption":selection["Root_A_intake_adoption"]["identity"],
                 "Root_physical_adoptions":[r["identity"] for r in selection["Root_physical_adoptions"]],
                 "original_transition_tables":[r["identity"] for r in selection["original_metadata_tables"]],
                 "original_fourth_plan":selection["original_fourth_plan"]["identity"],
                 "native_acceptance":None}
        final,patches,accounting,pairs=compose_document(A,I,E,L,repo,registered,baseline,trees,tables,bodies,owner,context)
        patches=[registration_patch]+patches
        inverse=final
        for stage in reversed(patches):
            need(A.identity(inverse)==stage["after"],"REGISTERED_METADATA_INVERSE_AFTER")
            inverse=L.restore_edits(inverse,stage["forward"])
            need(A.identity(inverse)==stage["before"],"REGISTERED_METADATA_INVERSE_BEFORE")
        need(inverse==appended,"WHOLE_REGISTRATION_AND_FOUR_METADATA_INVERSE")
        need(0<len(final)<=selection["publication_blob_bytes"],"FINAL_METADATA_LEDGER_PUBLICATION_FIT")
        output_file(A,out,"input.manifest.json",appended)
        final_pin=output_file(A,out,"composed.manifest.json",final)
        output_file(A,out,"metadata.patches.json",I.encoded({
            "schema":"p196.exact-metadata-owner.whole-correspondence.v1",
            "before":A.identity(appended),"after":final_pin,"stages":patches,
            "coordinate_unit":"original UTF-8 bytes","whole_inverse":True,"selected_owner_rows_only":True}))
        output_file(A,out,"owner-accounting.json",I.encoded({
            "schema":"p196.exact-metadata-owner.row-accounting.v1","selection":selection_pin,
            "registration":registration_account,"stages":accounting,"preserved_approval_records":227,"original_A_rows_other_than_README_literal":True}))
        output_file(A,out,"source-pairs.jsonl",b"".join((json.dumps(p,ensure_ascii=False,allow_nan=False)+"\n").encode("utf-8") for p in pairs))
        plan=A.candidate_plan(I,E,repo,selection["final_physical_target"],trees[-1],final_pin)
        plan_pin=output_file(A,out,"candidate-plan.json",I.encoded(plan))
        need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"])
             and E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==
             selection["append_source_target"]["commit"],"METADATA_SOURCE_CHECKOUT_UNCHANGED")
        A.authenticate(A.read_file(E.repository_file(repo,A.PRESERVATION)),A.RECEIPT_PIN,"final whole227 receipt")
        report={"schema":"p196.exact-metadata-owner.report.v1","status":"EXACT_FOUR_METADATA_EXPORT_ONLY",
            "helper":A.identity(A.read_file(Path(__file__))),"selection":selection_pin,
            "source_base":selection["append_source_target"],"source_target":selection["final_physical_target"],
            "before":A.identity(appended),"after":final_pin,"whole_manifest_inverse":True,
            "whole_body_pairs":4,"metadata_stages":4,"unique_metadata_paths":2,
            "owner_registration_stages":1,"registration_derived_input":A.identity(registered),
            "registration_physical_delta":{"added":0,"modified":0,"deleted":0},
            "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,
            "context":context,"candidate_plan":plan_pin,"output_identities_before_report":dict(STATE["outputs"]),
            "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0,
            "actual_candidate":None,"canonical_gate_result":None,"native_acceptance":None}
        output_file(A,out,"metadata-report.json",I.encoded(report))
        output_file(A,out,"terminal.json",I.encoded({
            "schema":"p196.exact-metadata-owner.terminal.v1","status":"SUCCESS",
            "outputs":dict(STATE["outputs"]),"genuine_registration_authenticated":True,
            "original_owner_category":"undeclared","original_owner_established":False,
            "same_job_append_authenticated":True,
            "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0}))
        STATE["stage"]="complete"
        print(json.dumps({"status":report["status"],"manifest_after":final_pin,"candidate_tree":plan["tree"],
                          "current_native":None},sort_keys=True))
        return 0
    except BaseException as exc:
        if A is not None and not (out/"failure.json").exists():
            failure={"schema":"p196.exact-metadata-owner.failure.v1","status":"FAILED",
                     "stage":STATE["stage"],"exception":type(exc).__name__,"message":str(exc)[:8192],
                     "outputs":dict(STATE["outputs"]),"repository_mutated":False,"git_objects_created":False,
                     "refs_changed":False,"native_commands":0,"native_acceptance":None}
            output_file(A,out,"failure.json",encoded(failure))
            print(json.dumps(failure,ensure_ascii=True,sort_keys=True),file=sys.stderr)
        raise

def main():
    parser=argparse.ArgumentParser()
    for name in ("inputs","repo","out","selection","selection-sha256","append-output",
                 "append-phase","append-phase-sha256","input-adoption","owner-binding",
                 "owner-binding-sha256","owner-report","owner-admission"):
        parser.add_argument("--"+name,required=True)
    return runtime_run(parser.parse_args())

if __name__=="__main__":
    raise SystemExit(main())
