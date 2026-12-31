#!/usr/bin/env python3
"""Owned metadata-owner composition fixtures; no actual owner is inferred."""
from pathlib import Path
import copy
import importlib.util
import json
import tempfile
import unittest
from unittest import mock
HERE=Path(__file__).resolve().parent
def load(name):
    spec=importlib.util.spec_from_file_location("_owned_"+name,HERE/(name+".py"))
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result
M=load("compose_metadata_owners")
Q=load("inspect_metadata_owner")
A=Q.load_append(HERE)
I,E,L=A.load_libraries(HERE)
SELECTION=I.parsed(A.read_file(HERE/"metadata-selection.json"))
def leaf(raw):
    p=A.identity(raw)
    return {"mode":"100644","git_blob":p["git_blob"],"bytes":p["bytes"]}
def fixture():
    bodies=[(p["before"]["complete_utf8"].encode("utf-8"),p["after"]["complete_utf8"].encode("utf-8"))
            for p in SELECTION["body_pairs"]]
    tables=[I.parsed(p["complete_utf8"].encode("utf-8")) for p in SELECTION["metadata_tables"]]
    tables=copy.deepcopy(tables)
    for table in tables:
        table["counts"]["base_files"]=table["counts"]["target_files"]=2
    p=A.identity(bodies[0][0])
    language={"path":M.LANGUAGE,"mode":"100644","blob":p["git_blob"],"bytes":p["bytes"],
              "sha256":p["sha256"],"reason":"Owned declared-new fixture"}
    readme=copy.deepcopy(tables[1]["exact_prior_A_row"]["value"])
    doc={"schema_version":1,"base_commit":M.BASELINE,"moves":[],"edits":[],
         "new_files":[language,readme],"accepted_post14d_integration":{"owned_receipt":"literal"},
         "previous_accepted_append":{"rows":"literal"}}
    trees=[{M.LANGUAGE:leaf(bodies[0][0]),M.README:leaf(bodies[1][0])}]
    trees.append(dict(trees[0],**{M.LANGUAGE:leaf(bodies[0][1])}))
    trees.append(dict(trees[1],**{M.README:leaf(bodies[1][1])}))
    trees.append(dict(trees[2],**{M.LANGUAGE:leaf(bodies[2][1])}))
    trees.append(dict(trees[3],**{M.LANGUAGE:leaf(bodies[3][1])}))
    return doc,tables,bodies,trees
def observed(doc,category="new_files",old=None):
    raw=I.encoded(doc);text,parsed,locations,arrays,close=E.parse_manifest(raw)
    selected=M.selected_rows(parsed,locations,text,L.PhysicalMigration(HERE,parsed),M.LANGUAGE)
    owners={key:[{"row":r["row"],"raw_row_identity":A.identity(r["raw"])} for r in rows] for key,rows in selected.items()}
    return {"owner_category":category,"original_path":old or M.LANGUAGE,"owners":owners,
            "current_subject":A.identity(SELECTION["body_pairs"][0]["before"]["complete_utf8"].encode("utf-8"))}

def owned_append_phase(folder):
    label="78-accepted-ledger-append"
    streams={}
    for name,raw in (("stdout",b"owned complete append\n"),("stderr",b"")):
        path=folder/(label+"."+name);path.write_bytes(raw)
        streams[name]={"path":str(path),"identity":A.identity(raw)}
    phase={"label":label,"exit_code":0,"status":"PASS","failure":None,
        "spawn_outcome":"PROCESS_RETURNED","stream_complete":True,"overflow":False,
        "cleanup":{"complete":True,"survivors":[],"errors":[]},"streams":streams}
    path=folder/(label+".result.json");raw=I.encoded(phase);path.write_bytes(raw)
    return path,A.identity(raw)["sha256"],phase

def owned_append_outputs(folder):
    original=I.encoded({"new_files":[],"accepted_post14d_integration":{"owned":"literal"}})
    text=original.decode("utf-8")
    forward=[{"offset":original.index(b"[]")+1,"old":"","new":'{"owned":"row"}'},
             {"offset":len(text[:text.rfind("}")].encode("utf-8")),"old":"",
              "new":', "accepted_owned_append": {"fixture": true}'}]
    appended=E.forward(original,forward)
    before_pin,after_pin=A.identity(original),A.identity(appended)
    directories=[];old_child=before_pin["git_blob"];new_child=after_pin["git_blob"]
    for directory,name,kind,mode in (("docs/history","physical_migration.json","blob","100644"),
                                    ("docs","history","tree","040000"),("","docs","tree","040000")):
        before=[{"path":name,"type":kind,"mode":mode,"sha":old_child}]
        after=[dict(before[0],sha=new_child)]
        old_tree,new_tree=I.tree_hash(before),I.tree_hash(after)
        directories.append({"directory":directory,"changed_name":name,"before_tree":old_tree,
                            "after_tree":new_tree,"before":before,"after":after})
        old_child,new_child=old_tree,new_tree
    selected={"commit":"a"*40,"tree":old_child}
    selection={"current_successful_input":before_pin,"append_helper":A.identity(A.read_file(HERE/"append_accepted_ledger.py")),
               "append_profile":A.identity(b"owned profile"),"append_table":A.identity(b"owned table"),
               "append_source_target":selected,"derived_files":1,"original_DATA":A.identity(b"owned DATA")}
    plan={"schema":"p196.ledger-append.candidate-plan.v1","base_commit":selected["commit"],
        "base_tree":selected["tree"],"ordered_parents":[selected["commit"]],"tree":new_child,
        "directories":directories,"operation":{"action":"M","path":A.MANIFEST,"mode":"100644",
        "before":before_pin,"after":after_pin},"actual_commit":None,"actual_tree_created":False,
        "authority":None,"native_acceptance":None}
    values={"input.manifest.json":original,"appended.manifest.json":appended,
        "append.patches.json":I.encoded({"before":before_pin,"after":after_pin,
            "coordinate_unit":"original UTF-8 bytes","whole_inverse":True,"all_other_bytes_literal":True,
            "profile":selection["append_profile"],"table":selection["append_table"],"forward":forward}),
        "row-accounting.json":I.encoded({"owned":True}),
        "tree-proof.json":I.encoded({"source_target":selected,"all_before_and_after_leaf_domains_checked":True,
                                    "whole_trees_rehashed":True,"actual_target_files":1}),
        "candidate-plan.json":I.encoded(plan)}
    pins={name:A.identity(raw) for name,raw in values.items()}
    report={"schema":"p196.ledger-append.report.v1","status":"EXACT_APPEND_EXPORT_ONLY",
        "helper":selection["append_helper"],"profile":selection["append_profile"],"table":selection["append_table"],
        "source_target":selected,"before":before_pin,"after":after_pin,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":True,"historical_approval_records":227,
        "unchanged_preservation_receipt":A.RECEIPT_PIN,"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0,"actual_candidate":None,
        "input_custody":{"Root_DATA_adoption":selection["original_DATA"]},
        "candidate_plan":pins["candidate-plan.json"],"output_identities_before_report":dict(pins)}
    values["append-report.json"]=I.encoded(report)
    pins["append-report.json"]=A.identity(values["append-report.json"])
    values["terminal.json"]=I.encoded({"schema":"p196.ledger-append.terminal.v1","status":"SUCCESS",
        "genuine_input_authenticated":True,"native_commands":0,"refs_changed":False,"outputs":pins})
    for name,raw in values.items(): (folder/name).write_bytes(raw)
    return selection,original,appended


R=load("register_exact_metadata")

def registration_fixture():
    document,tables,bodies,trees=fixture()
    document["new_files"]=[row for row in document["new_files"] if row["path"]!=M.LANGUAGE]
    document["owned_unicode_note"]="owned \u03c0"
    raw=(json.dumps(document,ensure_ascii=False,indent=3)+"\n  ").encode("utf-8")
    return raw,tables,bodies,trees

def registration_admission_fixture():
    M.need(SELECTION.get("current_successful_input")==R.CONTRACT["input_ledger"],
           "OWNED_CURRENT_PRODUCTION_INPUT_SELECTION")
    M.need(SELECTION.get("original_DATA")==R.CONTRACT["original_DATA"],
           "OWNED_CURRENT_PRODUCTION_DATA_SELECTION")
    selection=copy.deepcopy(SELECTION)
    selection["owner_report"]=R.CONTRACT["owner_report"]
    selection["owner_inspector"]=R.CONTRACT["query_helper"]
    selection["original_DATA"]=R.CONTRACT["original_DATA"]
    selection["registration_constructor"]=A.identity(A.read_file(HERE/"register_exact_metadata.py"))
    selection["append_helper"]=A.identity(A.read_file(HERE/"append_accepted_ledger.py"))
    admission=copy.deepcopy(R.CONTRACT)
    admission["registration_constructor"]=selection["registration_constructor"]
    admission["qualification"]="Owned synthetic admission fixture only; never operative Root authority."
    raw=I.encoded(admission)
    selection["owner_admission"]=A.identity(raw)
    report=selection["registration_original_observation"]["complete_utf8"].encode("utf-8")
    return selection,report,raw

class MetadataOwners(unittest.TestCase):
    def compose(self,doc,tables,bodies,trees,baseline=None,owner=None,base=None):
        owner=owner or observed(doc)
        with mock.patch.object(E,"git_read",return_value=base):
            return M.compose_document(A,I,E,L,HERE,I.encoded(doc),baseline or {},trees,tables,
                                      bodies,owner,{"owned_fixture":True})

    def test01_four_transitions_two_owners_and_whole_inverse(self):
        doc,tables,bodies,trees=fixture()
        after,patches,accounting,pairs=self.compose(doc,tables,bodies,trees)
        current=after
        for stage in reversed(patches):
            current=L.restore_edits(current,stage["forward"])
        self.assertEqual(current,I.encoded(doc))
        value=I.parsed(after)
        self.assertEqual(value[M.PRESERVED],doc[M.PRESERVED])
        self.assertEqual(value["previous_accepted_append"],doc["previous_accepted_append"])
        self.assertEqual(len(value["new_files"]),2)
        self.assertEqual(value["new_files"][1],tables[1]["current_canonical_row"])
        self.assertEqual([r["path"] for r in accounting],list(M.STAGE_PATHS))
        self.assertEqual(len(pairs),4)

    def test02_actual_pairs_and_ordered_six_plus_one_plus_one_rows(self):
        _,tables,bodies,_=fixture()
        for table,(before,after) in zip(tables,bodies):
            patch=M.metadata_body_inverse(A,E,L,table,before,after)
            self.assertEqual(E.forward(before,[patch]),after)
            self.assertEqual(L.restore_edits(after,[patch]),before)
        self.assertEqual(len(json.loads(bodies[0][1])["exceptions"]),223)
        self.assertEqual(len(json.loads(bodies[2][1])["exceptions"]),224)
        self.assertEqual(bodies[2][0],bodies[0][1])
        self.assertEqual(json.loads(bodies[2][1])["exceptions"][:223],json.loads(bodies[2][0])["exceptions"])
        self.assertEqual(json.loads(bodies[0][1])["exceptions"][:217],json.loads(bodies[0][0])["exceptions"])
        self.assertEqual(len(json.loads(bodies[3][1])["exceptions"]),225)
        self.assertEqual(bodies[3][0],bodies[2][1])
        self.assertEqual(json.loads(bodies[3][1])["exceptions"][:224],json.loads(bodies[3][0])["exceptions"])

    def test03_baseline_owner_creates_exact_edit(self):
        doc,tables,bodies,trees=fixture();doc["new_files"].pop(0);before=bodies[0][0]
        after,_,_,_=self.compose(doc,tables,bodies,trees,{M.LANGUAGE:leaf(before)},observed(doc,"baseline"),before)
        row=I.parsed(after)["edits"][0]
        self.assertEqual(L.restore_edits(bodies[3][1],row["content_edits"]),before)

    def test04_moved_baseline_updates_both_owners(self):
        doc,tables,bodies,trees=fixture();doc["new_files"].pop(0)
        before=bodies[0][0];p=A.identity(before);old="docs/owned-original.json"
        doc["moves"]=[{"old_path":old,"new_path":M.LANGUAGE,"old_blob":p["git_blob"],
            "new_blob":p["git_blob"],"old_mode":"100644","new_mode":"100644","reason":"Owned move"}]
        after,_,_,_=self.compose(doc,tables,bodies,trees,{old:leaf(before)},observed(doc,"baseline",old),before)
        value=I.parsed(after)
        self.assertEqual(value["moves"][0]["new_blob"],value["edits"][0]["new_blob"])
        self.assertEqual(value["moves"][0]["old_blob"],p["git_blob"])
        self.assertEqual(L.restore_edits(bodies[3][1],value["edits"][0]["content_edits"]),before)

    def test05_existing_edit_keeps_true_baseline(self):
        doc,tables,bodies,trees=fixture();doc["new_files"].pop(0)
        base=b'{"owned_original":true}\n';bp=A.identity(base);cp=A.identity(bodies[0][0])
        doc["edits"]=[{"path":M.LANGUAGE,"old_blob":bp["git_blob"],"new_blob":cp["git_blob"],
            "old_mode":"100644","new_mode":"100644","reason":"Owned existing edit",
            "content_edits":E.exact_hunk(base,bodies[0][0]),"earlier_source":{"literal":True}}]
        after,_,_,_=self.compose(doc,tables,bodies,trees,{M.LANGUAGE:leaf(base)},observed(doc,"baseline"),base)
        row=I.parsed(after)["edits"][0]
        self.assertEqual(L.restore_edits(bodies[3][1],row["content_edits"]),base)
        self.assertEqual(row["earlier_source"],{"literal":True})

    def test06_unadmitted_owner_rejected(self):
        doc,tables,bodies,trees=fixture();owner=observed(doc);owner["owner_category"]="undeclared"
        with self.assertRaisesRegex(ValueError,"EXACT_BASELINE_METADATA_OWNER"):
            self.compose(doc,tables,bodies,trees,owner=owner)

    def test07_changed_report_owner_rejected(self):
        doc,tables,bodies,trees=fixture();owner=observed(doc)
        owner["owners"]["new_files"][0]["row"]=dict(owner["owners"]["new_files"][0]["row"],reason="changed")
        with self.assertRaisesRegex(ValueError,"ADMITTED_COMPLETE_OWNER_LITERAL"):
            self.compose(doc,tables,bodies,trees,owner=owner)

    def test08_extra_physical_change_rejected(self):
        doc,tables,bodies,trees=fixture();trees[1][M.README]=leaf(b"unselected")
        with self.assertRaisesRegex(ValueError,"EXACT_ONE_PHYSICAL_METADATA_CHANGE"):
            self.compose(doc,tables,bodies,trees)

    def test09_no_A_or_delete_masking(self):
        doc,tables,bodies,trees=fixture();tables[0]["new_files"]=[{"path":"unselected"}]
        with self.assertRaisesRegex(ValueError,"EXACT_ONE_M_TABLE"):
            self.compose(doc,tables,bodies,trees)

    def test10_swapped_stage_order_rejected(self):
        doc,tables,bodies,trees=fixture()
        with self.assertRaisesRegex(ValueError,"EXACT_METADATA_STAGE_ORDER"):
            self.compose(doc,[tables[1],tables[0],tables[2],tables[3]],bodies,trees)

    def test11_wrong_README_prior_A_row_rejected(self):
        doc,tables,bodies,trees=fixture();tables[1]["exact_prior_A_row"]["value"]["reason"]="changed"
        with self.assertRaisesRegex(ValueError,"WHOLE_PRIOR_A_README_ROW"):
            self.compose(doc,tables,bodies,trees)

    def test12_immutable_baseline_owner_rejected(self):
        doc,tables,bodies,trees=fixture();doc["new_files"].pop(0);before=bodies[0][0];p=A.identity(before)
        doc["moves"]=[{"old_path":"docs/owned-original.json","new_path":M.LANGUAGE,
            "old_blob":p["git_blob"],"new_blob":p["git_blob"],"old_mode":"100644",
            "new_mode":"100644","reason":"Owned immutable fixture","immutable":True}]
        with self.assertRaisesRegex(ValueError,"IMMUTABLE_METADATA_REFUSAL"):
            self.compose(doc,tables,bodies,trees,{"docs/owned-original.json":leaf(before)},
                         observed(doc,"baseline","docs/owned-original.json"),before)

    def test13_repeated_provenance_key_rejected(self):
        doc,tables,bodies,trees=fixture();doc[M.KEY]={"old":True}
        with self.assertRaisesRegex(ValueError,"EXACT_CURRENT_LEDGER_BEFORE_METADATA"):
            self.compose(doc,tables,bodies,trees)

    def test14_truncated_afterimage_rejected(self):
        doc,tables,bodies,trees=fixture();bodies[3]=(bodies[3][0],bodies[3][1][:-1])
        with self.assertRaisesRegex(ValueError,"IDENTITY:metadata after"):
            self.compose(doc,tables,bodies,trees)

    def test15_genuine_physical_adoptions_do_not_admit_owner(self):
        tables=M.selected_transitions(A,I,SELECTION)
        self.assertEqual([t["modified_files"][0]["path"] for t in tables],list(M.STAGE_PATHS))
        self.assertIsNone(SELECTION["owner_admission"])
        changed=copy.deepcopy(SELECTION)
        record=changed["Root_physical_adoptions"][0]
        value=I.parsed(record["complete_utf8"].encode("utf-8"))
        value["physical_delta"]["modified"]=2
        record["complete_utf8"]=I.encoded(value).decode("utf-8")
        record["identity"]=A.identity(record["complete_utf8"].encode("utf-8"))
        with self.assertRaisesRegex(ValueError,"GENUINE_EXACT_PHYSICAL_METADATA_ADOPTION"):
            M.selected_transitions(A,I,changed)

    def test16_wrong_ordered_language_counts_rejected(self):
        doc,tables,bodies,trees=fixture()
        tables[2]["exception_counts"]={"before":217,"added":6,"after":223}
        with self.assertRaisesRegex(ValueError,"EXACT_ORDERED_LANGUAGE_COUNTS"):
            self.compose(doc,tables,bodies,trees)

    def test17_repeated_language_preimage_must_match_first_after(self):
        doc,tables,bodies,trees=fixture()
        bodies[2]=(bodies[0][0],bodies[2][1])
        with self.assertRaisesRegex(ValueError,"REPEATED_LANGUAGE_WHOLE_BODY_CHAIN"):
            self.compose(doc,tables,bodies,trees)

    def test18_chained_owner_cannot_use_changed_row(self):
        doc,tables,bodies,trees=fixture();owner=observed(doc)
        prior=copy.deepcopy(doc["new_files"][0])
        after_pin=A.identity(bodies[0][1])
        current=dict(prior,blob=after_pin["git_blob"],bytes=after_pin["bytes"],sha256=after_pin["sha256"])
        first={"owner_rows":[{"collection":"new_files","index":0,"after":current}]}
        doc["new_files"][0]=dict(current,reason="unadmitted concurrent change")
        text,value,locations,_,_=E.parse_manifest(I.encoded(doc))
        with self.assertRaisesRegex(ValueError,"CHAINED_LANGUAGE_OWNER_EXACT_PRIOR_AFTER"):
            M.chained_language_owner(A,L,HERE,value,text,locations,owner,first,bodies[0][1])

    def test19_unselected_fifth_transition_rejected(self):
        doc,tables,bodies,trees=fixture()
        with self.assertRaisesRegex(ValueError,"FOUR_EXACT_METADATA_STAGES"):
            self.compose(doc,tables+[copy.deepcopy(tables[-1])],bodies+[bodies[-1]],trees+[trees[-1]])

    def test20_same_job_phase_requires_complete_real_streams(self):
        with tempfile.TemporaryDirectory() as temp:
            folder=Path(temp);path,sha,phase=owned_append_phase(folder)
            result=M.complete_append_phase(A,I,path,sha)
            self.assertEqual(result["identity"],A.identity(path.read_bytes()))
            self.assertEqual(result["complete_record"],phase)
            (folder/(phase["label"]+".stdout")).write_bytes(b"truncated")
            with self.assertRaises(A.Refusal):
                M.complete_append_phase(A,I,path,sha)
            (folder/(phase["label"]+".stdout")).write_bytes(b"owned complete append\n")
            phase["overflow"]=True;raw=I.encoded(phase);path.write_bytes(raw)
            with self.assertRaisesRegex(ValueError,"ACTUAL_COMPLETE_SUCCESSFUL_APPEND_PROCESS"):
                M.complete_append_phase(A,I,path,A.identity(raw)["sha256"])

    def test21_complete_eight_file_append_join_and_input_selection(self):
        with tempfile.TemporaryDirectory() as temp:
            folder=Path(temp);selection,before,after=owned_append_outputs(folder)
            actual_before,actual_after,custody=M.complete_append_input(A,I,E,L,folder,selection,{"owned":True})
            self.assertEqual((actual_before,actual_after),(before,after))
            self.assertEqual(set(custody["files"]),A.APPEND_FILES)
            self.assertTrue(custody["same_job_append_complete"])
            changed=dict(selection,current_successful_input=A.identity(b"unselected source"))
            with self.assertRaisesRegex(ValueError,"SAME_GENUINE_DATA584_LEDGER"):
                M.complete_append_input(A,I,E,L,folder,changed,{"owned":True})

    def test22_fourth_language_requires_the_immediate224_owner(self):
        doc,tables,bodies,trees=fixture()
        wrong=list(bodies);wrong[3]=(bodies[0][1],bodies[3][1])
        with self.assertRaisesRegex(ValueError,"REPEATED_LANGUAGE_WHOLE_BODY_CHAIN"):
            self.compose(doc,tables,wrong,trees)
        tables[3]["exception_counts"]={"before":223,"added":1,"after":224}
        with self.assertRaisesRegex(ValueError,"EXACT_ORDERED_LANGUAGE_COUNTS"):
            self.compose(doc,tables,bodies,trees)


    def test23_direct_fourth_plan_and_sole_parent(self):
        chosen=SELECTION["metadata_tables"][3]
        table=I.parsed(chosen["complete_utf8"].encode("utf-8"))
        plan=M.direct_fourth_plan(A,I,SELECTION,table,chosen["ordered_parents"])
        self.assertEqual(plan["after"],table["whole_after"])
        self.assertEqual(chosen["ordered_parents"],[table["source_base"]["commit"]])
        changed=copy.deepcopy(table)
        changed["whole_byte_inverse"]["utf8_offset"]+=1
        with self.assertRaisesRegex(ValueError,"DIRECT_FOURTH_EXACT_WHOLE_INVERSE"):
            M.direct_fourth_plan(A,I,SELECTION,changed,chosen["ordered_parents"])
        with self.assertRaisesRegex(ValueError,"DIRECT_FOURTH_SOLE_ACTUAL_PARENT"):
            M.direct_fourth_plan(A,I,SELECTION,table,
                                chosen["ordered_parents"]+[table["source_target"]["commit"]])


    def test24_registration_exact_insert_preserves_all_prior_bytes(self):
        raw,tables,bodies,trees=registration_fixture()
        after,patch,account,owner=R.insert_row(A,I,E,L,Q,HERE,raw,{},trees[0],bodies[0][0],R.ROW)
        self.assertEqual(len(patch["forward"]),1)
        self.assertEqual(patch["forward"][0]["old"],"")
        self.assertEqual(L.restore_edits(after,patch["forward"]),raw)
        self.assertEqual(I.parsed(after)["new_files"],I.parsed(raw)["new_files"]+[R.ROW])
        self.assertEqual(account["physical_delta"],{"added":0,"modified":0,"deleted":0})
        self.assertEqual(account["physical_file_count"],2)
        self.assertEqual(owner["owner_category"],"new_files")
        self.assertEqual(owner["original_owner_category"],"undeclared")
        self.assertFalse(owner["original_owner_established"])

    def test25_registration_refuses_repeated_or_existing_owner(self):
        raw,tables,bodies,trees=registration_fixture()
        after,patch,account,owner=R.insert_row(A,I,E,L,Q,HERE,raw,{},trees[0],bodies[0][0],R.ROW)
        with self.assertRaisesRegex(ValueError,"REGISTRATION_EXISTING_OWNER:new_files"):
            R.insert_row(A,I,E,L,Q,HERE,after,{},trees[0],bodies[0][0],R.ROW)

    def test26_registration_refuses_other_path_and_baseline_owner(self):
        raw,tables,bodies,trees=registration_fixture()
        changed=copy.deepcopy(R.ROW);changed["path"]=M.README
        with self.assertRaisesRegex(ValueError,"ONE_LITERAL_REGISTRATION_ROW"):
            R.insert_row(A,I,E,L,Q,HERE,raw,{},trees[0],bodies[0][0],changed)
        with self.assertRaisesRegex(ValueError,"REGISTRATION_BASELINE_OWNER_COLLISION"):
            R.insert_row(A,I,E,L,Q,HERE,raw,{M.LANGUAGE:trees[0][M.LANGUAGE]},
                         trees[0],bodies[0][0],R.ROW)

    def test27_registration_refuses_move_and_edit_owners(self):
        raw,tables,bodies,trees=registration_fixture()
        document=I.parsed(raw);before=A.identity(bodies[0][0])["git_blob"]
        document["moves"]=[{"old_path":"docs/audit/prior-owned.json","new_path":M.LANGUAGE,
                           "old_blob":before,"new_blob":before,"old_mode":"100644","new_mode":"100644",
                           "reason":"Owned move collision fixture"}]
        with self.assertRaisesRegex(ValueError,"REGISTRATION_BASELINE_OWNER_COLLISION"):
            R.insert_row(A,I,E,L,Q,HERE,I.encoded(document),{},trees[0],bodies[0][0],R.ROW)
        document=I.parsed(raw)
        document["edits"]=[{"path":M.LANGUAGE,"old_blob":"0"*40,"new_blob":before,
                            "reason":"Owned edit collision fixture"}]
        with self.assertRaisesRegex(ValueError,"REGISTRATION_EXISTING_OWNER:edits"):
            R.insert_row(A,I,E,L,Q,HERE,I.encoded(document),{},trees[0],bodies[0][0],R.ROW)

    def test28_registration_refuses_wrong_body_and_current_tuple(self):
        raw,tables,bodies,trees=registration_fixture()
        wrong=copy.deepcopy(trees[0]);wrong[M.LANGUAGE]["git_blob"]="0"*40
        with self.assertRaisesRegex(ValueError,"REGISTRATION_CURRENT_PHYSICAL_TUPLE"):
            R.insert_row(A,I,E,L,Q,HERE,raw,{},wrong,bodies[0][0],R.ROW)
        with self.assertRaises(ValueError):
            R.insert_row(A,I,E,L,Q,HERE,raw,{},trees[0],bodies[0][0]+b" ",R.ROW)

    def test29_registration_complete_actual_evidence_and_distinct_admission(self):
        selection,report,admission=registration_admission_fixture()
        result=R.admitted_registration(A,I,Q,selection,report,admission)
        self.assertEqual(result["report_raw"],report)
        self.assertEqual(result["report"]["owner_category"],"undeclared")
        self.assertFalse(result["report"]["owner_established"])
        self.assertEqual(result["baseline_path"],{})
        for key,value in (("subject",M.README),("original_owner_category","new_files"),
                          ("original_owner_established",True)):
            changed=I.parsed(admission);changed[key]=value
            mutated=I.encoded(changed);selected=dict(selection,owner_admission=A.identity(mutated))
            with self.assertRaisesRegex(ValueError,"EXACT_REGISTRATION_ADMISSION:"):
                R.admitted_registration(A,I,Q,selected,report,mutated)

    def test30_registration_refuses_corrupt_selected_receipt_or_path_packet(self):
        selection,report,admission=registration_admission_fixture()
        for key in ("query_receipt","path_membership_packet","query_terminal"):
            changed=copy.deepcopy(selection)
            changed["registration_evidence"][key]["complete_utf8"]+=" "
            with self.assertRaises(ValueError):
                R.admitted_registration(A,I,Q,changed,report,admission)
        changed=copy.deepcopy(selection);changed["registration_constructor"]=dict(selection["registration_constructor"],bytes=1)
        with self.assertRaisesRegex(ValueError,"DISTINCT_REGISTRATION_NOT_OWNER_OBSERVATION"):
            R.admitted_registration(A,I,Q,changed,report,admission)

    def test31_registration_then_four_transitions_has_complete_inverse(self):
        raw,tables,bodies,trees=registration_fixture()
        registered,registration,account,owner=R.insert_row(A,I,E,L,Q,HERE,raw,{},trees[0],bodies[0][0],R.ROW)
        final,patches,accounts,pairs=M.compose_document(A,I,E,L,HERE,registered,{},trees,tables,bodies,owner,
                                                       {"owned_registration":registration["after"]})
        stages=[registration]+patches;inverse=final
        for stage in reversed(stages):
            self.assertEqual(A.identity(inverse),stage["after"])
            inverse=L.restore_edits(inverse,stage["forward"])
            self.assertEqual(A.identity(inverse),stage["before"])
        self.assertEqual(inverse,raw)
        row=next(row for row in I.parsed(final)["new_files"] if row["path"]==M.LANGUAGE)
        self.assertEqual(row["blob"],A.identity(bodies[3][1])["git_blob"])
        self.assertEqual(len(pairs),4)
        self.assertEqual(len(accounts),4)
        self.assertEqual(account["physical_delta"],{"added":0,"modified":0,"deleted":0})

if __name__=="__main__":
    unittest.main(verbosity=2)
