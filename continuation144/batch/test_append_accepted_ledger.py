#!/usr/bin/env python3
"""Twenty-two owned source fixtures. Synthetic receipts are not real approvals."""
from pathlib import Path
import argparse
import copy
import importlib.util
import json
import os
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("owned_ledger_append", HERE/"append_accepted_ledger.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)
I, E, L = M.load_libraries(HERE)

def row(data, mode="100644"):
    p = M.identity(data)
    return {"mode":mode,"git_blob":p["git_blob"],"bytes":p["bytes"]}

def fixture(new_path="research/new.txt"):
    original_body, existing_body, new_body = b"original\n", b"existing\n", "new lambda \u03bb\n".encode()
    old = "research/original.txt"
    dest = "research/canonical.txt"
    document = {"schema_version":1,"base_commit":M.BASELINE,
        "moves":[{"old_path":old,"new_path":dest,"old_blob":M.identity(original_body)["git_blob"],
                  "new_blob":M.identity(original_body)["git_blob"],"old_mode":"100644",
                  "new_mode":"100644","reason":"Owned fixture unchanged move."}],
        "edits":[],"new_files":[{"path":"research/existing.txt","blob":M.identity(existing_body)["git_blob"],
            "mode":"100644","reason":"Owned fixture existing addition."}],
        M.PRESERVED_KEY:{"status":"OWNED_FIXTURE_NOT_AN_APPROVAL"},
        "reading":"Owned Unicode \u03bb and old spacing."}
    raw = I.encoded(document)
    baseline = {old:row(original_body)}
    base = {dest:row(original_body),"research/existing.txt":row(existing_body),M.MANIFEST:row(raw)}
    addition = {"path":new_path,"blob":M.identity(new_body)["git_blob"],"mode":"100644",
        "bytes":len(new_body),"sha256":M.identity(new_body)["sha256"],
        "reason":"Owned fixture addition; no acceptance.","post09c8_stage":"owned"}
    target = {**base,new_path:row(new_body)}
    source_base = {"commit":"a"*40,"tree":I.hierarchy_hash(base)}
    source_target = {"commit":"b"*40,"tree":I.hierarchy_hash(target)}
    stage = {"name":"owned","before_commit":source_base["commit"],"before_tree":source_base["tree"],
        "after_commit":source_target["commit"],"after_tree":source_target["tree"],"added":1,"original_paths":1}
    table = {"schema":"p196.declared-post09c8-new-files.v1","source_base":source_base,
        "source_target":source_target,"stages":[stage],"new_files":[addition],
        "retained_predecessor_aliases":[],"counts":{"added":1,"modified":0,"deleted":0,
        "base_files":len(base),"target_files":len(target)}}
    profile = {"schema":"p196.ledger-append.profile.v1","source_contract":M.identity(b"owned contract"),
        "baseline":{"commit":M.BASELINE,"tree":M.BASELINE_TREE},"limits":M.LIMITS,
        "maximum_tree_rows":M.ROW_CAP,"current_successful_input":None,"Root_DATA_admission":None,
        "execution_authority":None,"native_acceptance":None,"canonical_gate_result":None,
        "table_schema":table["schema"],"source_base":source_base,"source_target":source_target,
        "stages":table["stages"],"counts":table["counts"],"allowed_roots":["docs","research"],
        "input_kind":"ledger-append","predecessor_table":M.identity(b"owned prior table")}
    select(profile,table)
    return {"raw":raw,"baseline":baseline,"base":base,"target":target,
            "table":table,"profile":profile,"new_body":new_body}

def select(profile, table):
    raw = I.encoded(table)
    profile.update({"table":M.identity(raw),"continuation_key":"accepted_intake_append_"+M.identity(raw)["git_blob"],
                    "source_base":table["source_base"],"source_target":table["source_target"],
                    "stages":table["stages"],"counts":table["counts"]})
    return raw

def compose(f):
    return M.append_document(I,E,L,Path("."),f["raw"],f["baseline"],f["base"],f["target"],
                             f["profile"],f["table"],{"owned_fixture":True},[])

def owned_plan(base, map_before, map_after):
    research = [{"path":p.split("/")[-1],"mode":r["mode"],"type":"blob","sha":r["git_blob"]}
                for p,r in base.items() if p.startswith("research/")]
    history = [{"path":"physical_migration.json","mode":"100644","type":"blob","sha":map_before["git_blob"]}]
    docs = [{"path":"history","mode":"040000","type":"tree","sha":I.tree_hash(history)}]
    root = [{"path":"docs","mode":"040000","type":"tree","sha":I.tree_hash(docs)},
            {"path":"research","mode":"040000","type":"tree","sha":I.tree_hash(research)}]
    before = [history,docs,root]
    child, directories = map_after["git_blob"], []
    for rows,(directory,name) in zip(before,[("docs/history","physical_migration.json"),("docs","history"),("","docs")]):
        newer = [dict(r,sha=child) if r["path"] == name else dict(r) for r in rows]
        child = I.tree_hash(newer)
        directories.append({"directory":directory,"changed_name":name,"before_tree":I.tree_hash(rows),
                            "after_tree":child,"before":rows,"after":newer})
    return {"schema":"p196.post14d.integration-candidate.v1","base_commit":"a"*40,
        "base_tree":I.tree_hash(root),"ordered_parents":["a"*40],"tree":child,
        "directories":directories,"operation":{"action":"M","path":M.MANIFEST,"mode":"100644",
        "before":map_before,"after":map_after},"actual_commit":None,"actual_tree_created":False,
        "authority":None,"native_acceptance":None,"canonical_gate_result":None}

def owned_input(folder, terminal_status="SUCCESS", corrupt_inverse=False):
    """Only temporary synthetic source data for exercising the real parser."""
    f = fixture()
    profile = copy.deepcopy(f["profile"])
    profile["input_kind"] = "post14d"
    profile["input_producer"] = {"program":M.identity(b"owned synthetic diagnostic producer")}
    profile["source_base"] = {"commit":"a"*40,"tree":I.hierarchy_hash(f["base"])}
    context = {"specification":M.SPEC_PIN,"target":profile["source_base"]}
    doc = I.parsed(f["raw"])
    doc[M.PRESERVED_KEY] = {"source_context":context}
    after = I.encoded(doc)
    before = f["raw"]
    patches = E.exact_hunk(before,after)
    if corrupt_inverse:
        patches[0]["old"] += "wrong"
    data = {"fixed14d.manifest.json":before,"integrated.manifest.json":after,
        "integration.patches.json":I.encoded({"before":M.identity(before),"after":M.identity(after),
          "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}),
        "source-pairs.jsonl":b"".join(I.encoded({"owned_fixture":i}) for i in range(7)),
        "operation-accounting.json":I.encoded({"owned_fixture":True})}
    plan = owned_plan(f["base"],M.identity(before),M.identity(after))
    data["candidate-plan.json"] = I.encoded(plan)
    report = {"schema":"p196.post14d.integration-report.v1","status":"EXACT_INTEGRATED_SOURCE_EXPORT_ONLY",
        "context":context,"before":M.identity(before),"after":M.identity(after),"whole_manifest_inverse":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":M.RECEIPT_PIN,
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0,
        "actual_candidate":None,"candidate_plan":M.identity(data["candidate-plan.json"]),
        "output_identities_before_report":{n:M.identity(v) for n,v in data.items()},
        "whole_source_pairs":7,"delta":{"added":5560,"modified":7,"deleted":0}}
    data["integration-report.json"] = I.encoded(report)
    data["terminal.json"] = I.encoded({"schema":"p196.post14d.terminal.v1","status":terminal_status,
        "outputs":{n:M.identity(v) for n,v in data.items()},"actual_export_authenticated":True,
        "native_commands":0,"refs_changed":False})
    pins = {n:M.identity(v) for n,v in data.items()}
    for name,raw in data.items():
        (folder/name).write_bytes(raw)
    adoption = {"schema":"p196.Root-ledger-input-DATA.v1",
        "status":"ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT","author":"/root",
        "input_kind":"post14d","source_target":profile["source_base"],"source_input_files":pins,
        "actual_source_process_exit":0,"actual_source_process_complete":True,"native_acceptance":None,
        "current_successful_input":M.identity(after),"source_program":profile["input_producer"]["program"],
        "qualification":"OWNED SYNTHETIC FIXTURE ONLY; not a real Root receipt."}
    adoption_raw = I.encoded(adoption)
    profile_pin = M.identity(I.encoded(profile))
    binding = {"schema":"p196.ledger-append.input-binding.v1",
        "status":"ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT","profile":profile_pin,
        "input_kind":"post14d","source_base":profile["source_base"],"source_target":profile["source_target"],
        "execution_authority":None,"source_input_files":pins,"Root_DATA_adoption":M.identity(adoption_raw),
        "current_successful_input":M.identity(after)}
    return profile,profile_pin,I.encoded(binding),adoption_raw,after

class AppendTests(unittest.TestCase):
    def test_01_whole_UTF8_append_and_inverse(self):
        f = fixture(); after,patches,accounting = compose(f)
        self.assertEqual(len(patches),2)
        self.assertTrue(all(h["old"] == "" for h in patches))
        self.assertEqual(L.restore_edits(after,patches),f["raw"])
        self.assertEqual(E.forward(f["raw"],patches),after)
        self.assertEqual(I.parsed(after)["new_files"],I.parsed(f["raw"])["new_files"]+f["table"]["new_files"])
        self.assertTrue(accounting["whole_old_bytes_retained"])

    def test_02_all_existing_whitespace_and_metadata_survive(self):
        f = fixture()
        f["raw"] = f["raw"].replace(b'  "reading":',b' \t "reading" \t:').replace(b"\n}",b"\r\n \t}")
        f["base"][M.MANIFEST] = row(f["raw"]); f["target"][M.MANIFEST] = row(f["raw"])
        after,patches,_ = compose(f)
        self.assertEqual(L.restore_edits(after,patches),f["raw"])
        self.assertEqual(I.parsed(after)[M.PRESERVED_KEY],I.parsed(f["raw"])[M.PRESERVED_KEY])
        self.assertTrue(all(h["old"] == "" for h in patches))

    def test_03_undeclared_extra_addition_rejects(self):
        f = fixture(); f["target"]["research/unlisted.txt"] = row(b"unlisted")
        with self.assertRaisesRegex(M.Refusal,"COMPLETE_ADDITION_DOMAIN"): compose(f)

    def test_04_any_existing_payload_change_rejects(self):
        f = fixture(); f["target"]["research/existing.txt"] = row(b"changed")
        with self.assertRaisesRegex(M.Refusal,"EXISTING_LEAF_CHANGED"): compose(f)

    def test_05_deletion_rejects(self):
        f = fixture(); del f["target"]["research/existing.txt"]
        with self.assertRaisesRegex(M.Refusal,"COMPLETE_ADDITION_DOMAIN"): compose(f)

    def test_06_wrong_added_mode_blob_or_size_rejects(self):
        for key,value in (("mode","100755"),("git_blob","f"*40),("bytes",999)):
            with self.subTest(key=key):
                f = fixture(); f["target"]["research/new.txt"][key] = value
                with self.assertRaisesRegex(M.Refusal,"ADDITION_IDENTITY"): compose(f)

    def test_07_duplicate_addition_path_rejects(self):
        f = fixture(); t = f["table"]
        t["new_files"].append(dict(t["new_files"][0])); t["stages"][0]["added"] = 2
        t["counts"]["added"] = 2; t["counts"]["target_files"] += 1
        with self.assertRaisesRegex(M.Refusal,"NEW_PATH_DOMAIN"):
            M.selected_table(I,f["profile"],select(f["profile"],t))

    def test_08_unsafe_paths_and_nonregular_modes_reject(self):
        for bad in ("../escape",".git/config","research//empty","research/../escape","/absolute"):
            with self.subTest(path=bad),self.assertRaises(M.Refusal): M.safe_path(bad)
        f = fixture(); f["table"]["new_files"][0]["mode"] = "120000"
        with self.assertRaisesRegex(M.Refusal,"ADDITION_ROW_VALUES"):
            M.selected_table(I,f["profile"],select(f["profile"],f["table"]))

    def test_09_stage_chain_and_row_order_reject(self):
        f = fixture(); f["table"]["stages"][0]["before_commit"] = "f"*40
        with self.assertRaisesRegex(M.Refusal,"STAGE_CHAIN"):
            M.selected_table(I,f["profile"],select(f["profile"],f["table"]))
        f = fixture(); f["table"]["new_files"][0]["post09c8_stage"] = "unselected"
        with self.assertRaisesRegex(M.Refusal,"ADDITION_ROW_VALUES"):
            M.selected_table(I,f["profile"],select(f["profile"],f["table"]))

    def test_10_repeated_continuation_cannot_append_twice(self):
        f = fixture(); d = I.parsed(f["raw"]); d[f["profile"]["continuation_key"]] = {"old":True}
        f["raw"] = I.encoded(d)
        with self.assertRaisesRegex(M.Refusal,"APPEND_BASE_OR_REPEATED_KEY"): compose(f)

    def test_11_baseline_source_owner_collision_rejects(self):
        f = fixture("research/original.txt")
        with self.assertRaisesRegex(M.Refusal,"NEW_LEDGER_OWNER_COLLISION"): compose(f)

    def test_12_stage_alias_and_inline_identity_domains(self):
        f = fixture()
        value = M.identity(b"existing\n")
        f["table"]["retained_predecessor_aliases"] = [{"stage":"owned","original_path":"old/location",
            "canonical_path":"research/existing.txt","mode":"100644","identity":value},
            {"stage":"owned","original_path":"old/explicit-null-sha",
             "canonical_path":"research/existing.txt","mode":"100644",
             "identity":{"git_blob":value["git_blob"],"bytes":value["bytes"],"sha256":None}}]
        f["table"]["within_attachment_aliases"] = [{"original_path":"old/duplicate",
            "canonical_path":"research/new.txt","identity":dict(M.identity(f["new_body"]),mode="100644",type="blob")}]
        f["table"]["inline_originals"] = [{"original_path":"old/empty","identity":dict(M.identity(b""),mode="100644",type="blob"),
            "complete_utf8":""}]
        f["table"]["opaque_content_aliases"] = [{"stage":"owned","original_path":"old/opaque",
            "logical_subject_path":"research/owned-logical/opaque","canonical_path":"research/existing.txt",
            "mode":"100644","identity":{"git_blob":value["git_blob"],"bytes":value["bytes"]},
            "source_snapshot":"c"*40,"qualification":"Owned Git-only alias, not proof acceptance."}]
        bodies = {value["git_blob"]:b"existing\n",M.identity(f["new_body"])["git_blob"]:f["new_body"]}
        reads = []
        def read_blob(sha, size):
            reads.append(sha)
            return bodies[sha]
        got = M.verify_aliases(f["table"],f["base"],f["target"],read_blob,"owned")
        self.assertEqual(len(got),5)
        self.assertEqual(len(reads),2)
        with mock.patch.object(M,"size_tree",return_value=f["target"]):
            actual,proofs,aliases = M.verify_stages(I,E,Path("."),f["profile"],f["table"],f["base"],read_blob)
        self.assertEqual(actual,f["target"])
        self.assertEqual(len(proofs),1)
        self.assertEqual(len(aliases),5)
        self.assertEqual(sum(a["kind"] == "opaque_content_aliases" for a in aliases),1)
        self.assertEqual(M.verify_aliases(f["table"],f["base"],f["target"],lambda sha,size:bodies[sha],"other"),[])

    def test_13_wrong_alias_or_inline_payload_rejects(self):
        f = fixture()
        f["table"]["retained_predecessor_aliases"] = [{"stage":"owned","original_path":"old/place",
            "canonical_path":"research/existing.txt","mode":"100644","identity":M.identity(b"wrong")}]
        with self.assertRaisesRegex(M.Refusal,"ALIAS_TARGET"):
            M.verify_aliases(f["table"],f["base"],f["target"],lambda sha,size:b"wrong","owned")
        f["table"]["retained_predecessor_aliases"] = []
        f["table"]["inline_originals"] = [{"original_path":"old/empty","identity":dict(M.identity(b""),mode="100644",type="blob"),
            "complete_utf8":"not empty"}]
        with self.assertRaisesRegex(M.Refusal,"INLINE_WHOLE_IDENTITY"):
            M.verify_aliases(f["table"],f["base"],f["target"],lambda sha,size:b"","owned")

    def test_14_exact_three_selected_real_tables_remain_inert(self):
        for name,count in (("4073",4073),("cp268625",625),("intake1755",1755)):
            p = I.parsed(M.read_file(HERE/"profiles"/(name+".json")))
            t = M.selected_table(I,p,M.read_file(HERE/"tables"/(name+".json")))
            self.assertEqual(len(t["new_files"]),count)
            self.assertIsNone(p["current_successful_input"])
            self.assertIsNone(p["Root_DATA_admission"])

    def test_15_missing_genuine_input_is_a_hard_refusal(self):
        f = fixture()
        binding = I.encoded({"schema":"p196.ledger-append.input-binding.v1",
                            "status":"UNBOUND_PENDING_SUCCESSFUL_INPUT"})
        with self.assertRaisesRegex(M.Refusal,"MISSING_GENUINE_SUCCESSFUL_INPUT"):
            M.input_custody(I,E,L,Path("."),f["profile"],M.identity(b"profile"),binding,b"{}",M.identity(b"self"))

    def test_16_owned_complete_input_and_failed_terminal(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d); p,pp,b,a,after = owned_input(folder)
            got,_ = M.input_custody(I,E,L,folder,p,pp,b,a,M.identity(b"self"))
            self.assertEqual(got,after)
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d); p,pp,b,a,_ = owned_input(folder,terminal_status="FAILED")
            with self.assertRaisesRegex(M.Refusal,"ACTUAL_SUCCESS_TERMINAL"):
                M.input_custody(I,E,L,folder,p,pp,b,a,M.identity(b"self"))

    def test_17_owned_inverse_corruption_and_missing_output_reject(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d); p,pp,b,a,_ = owned_input(folder,corrupt_inverse=True)
            with self.assertRaises(ValueError):
                M.input_custody(I,E,L,folder,p,pp,b,a,M.identity(b"self"))
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d); p,pp,b,a,_ = owned_input(folder)
            (folder/"source-pairs.jsonl").unlink()
            with self.assertRaises(FileNotFoundError):
                M.input_custody(I,E,L,folder,p,pp,b,a,M.identity(b"self"))

    def test_18_second_append_preserves_the_first_whole_continuation(self):
        f = fixture(); first,_,_ = compose(f); old_key = f["profile"]["continuation_key"]
        f["raw"] = first; f["base"] = copy.deepcopy(f["target"])
        body = b"second"; r = {"path":"research/second.txt","blob":M.identity(body)["git_blob"],
            "mode":"100644","bytes":len(body),"reason":"Owned second append.","post09c8_stage":"owned-second"}
        f["table"]["new_files"] = [r]
        f["table"]["source_base"] = f["table"]["source_target"]
        f["target"] = {**f["base"],r["path"]:row(body)}
        f["table"]["source_target"] = {"commit":"c"*40,"tree":I.hierarchy_hash(f["target"])}
        s = {"name":"owned-second","before_commit":f["table"]["source_base"]["commit"],
             "before_tree":f["table"]["source_base"]["tree"],"after_commit":"c"*40,
             "after_tree":f["table"]["source_target"]["tree"],"added":1,"original_paths":1}
        f["table"]["stages"] = [s]
        f["table"]["counts"] = {"added":1,"modified":0,"deleted":0,"base_files":len(f["base"]),"target_files":len(f["target"])}
        select(f["profile"],f["table"])
        second,patches,_ = compose(f)
        self.assertEqual(L.restore_edits(second,patches),first)
        self.assertEqual(I.parsed(second)[old_key],I.parsed(first)[old_key])

    def test_19_output_and_input_filesystem_guards(self):
        saved = copy.deepcopy(M.STATE)
        try:
            M.STATE["outputs"] = {}
            with tempfile.TemporaryDirectory() as d:
                out = Path(d)
                with mock.patch.object(M,"FILE_CAP",3),self.assertRaisesRegex(M.Refusal,"OUTPUT_BYTES"):
                    M.emit(I,out,"append-report.json",b"four")
                self.assertEqual(list(out.iterdir()),[])
                target = out/"real"; target.write_bytes(b"x")
                link = out/"link"; link.symlink_to(target)
                with self.assertRaisesRegex(M.Refusal,"SYMLINK_INPUT"): M.read_file(link)
                hard = out/"hard"; os.link(target,hard)
                with self.assertRaisesRegex(M.Refusal,"REGULAR_INPUT_BOUND"): M.read_file(hard)
        finally:
            M.STATE.clear(); M.STATE.update(saved)

    def test_20_literal_libraries_and_complete227_receipt(self):
        for name,p in M.LIBRARIES.items():
            self.assertEqual(M.identity(M.read_file(HERE/name)),p)
        receipt = M.read_file(HERE/"preservation_changes.json")
        self.assertEqual(M.identity(receipt),M.RECEIPT_PIN)
        self.assertEqual(len(I.parsed(receipt)["changes"]),227)

    def test_21_genuine_physical_adoptions_and_wrong_stage_reject(self):
        for name in ("4073","cp268625","intake1755"):
            p = I.parsed(M.read_file(HERE/"profiles"/(name+".json")))
            got = M.physical_adoptions(I,HERE,p)
            self.assertEqual(len(got),len(p["stages"]))
            producer = M.input_producer_adoption(I,HERE,p)
            if name == "4073":
                self.assertEqual(producer["program"],p["input_producer"]["program"])
                self.assertEqual(producer["tests"],p["input_producer"]["tests"])
                self.assertEqual(producer["required_python_cases"],18)
                self.assertEqual(producer["independent_review"],p["input_producer"]["independent_review"])
                for field in ("program","tests","independent_review"):
                    bad_producer = copy.deepcopy(p)
                    bad_producer["input_producer"][field]["git_blob"] = "f"*40
                    with self.assertRaisesRegex(M.Refusal,"EXACT_FIVE_PRODUCER_SOURCE_JOIN"):
                        M.input_producer_adoption(I,HERE,bad_producer)
                for count in (13,17,19,True):
                    bad_producer = copy.deepcopy(p)
                    bad_producer["input_producer"]["required_python_cases"] = count
                    with self.assertRaisesRegex(M.Refusal,"EXACT_FIVE_PRODUCER_SOURCE_JOIN"):
                        M.input_producer_adoption(I,HERE,bad_producer)
                actual = I.parsed(M.read_file(HERE/p["input_producer"]["adoption_file"]))
                mutations = [
                    ("status","ACCEPTED_DIAGNOSTIC_ONLY_SOURCE"),
                    ("schema","p196.owned.wrong-source-schema"),
                    ("actual_python",{"owned_fixture_only":True}),
                    ("actual_integration",{"owned_fixture_only":True}),
                    ("actual_canonical_gates",{"owned_fixture_only":True}),
                    ("actual_native",{"owned_fixture_only":True}),
                    ("actual_activation",{"owned_fixture_only":True})]
                for field,value in mutations:
                    changed = copy.deepcopy(actual); changed[field] = value
                    raw = I.encoded(changed)
                    owned = copy.deepcopy(p)
                    owned["input_producer"]["Root_source_adoption"] = M.identity(raw)
                    with mock.patch.object(M,"read_file",return_value=raw):
                        with self.assertRaisesRegex(M.Refusal,"EXACT_FIVE_PRODUCER_SOURCE_JOIN"):
                            M.input_producer_adoption(I,HERE,owned)
                missing = copy.deepcopy(p)
                missing["input_producer"]["Root_source_adoption"]["git_blob"] = "0"*40
                with self.assertRaises(M.Refusal):
                    M.input_producer_adoption(I,HERE,missing)
            else:
                self.assertIsNone(producer)
            bad = copy.deepcopy(p); bad["stages"][0]["after_commit"] = "f"*40
            with self.assertRaisesRegex(M.Refusal,"PHYSICAL_ADOPTION_EXACT_JOIN"):
                M.physical_adoptions(I,HERE,bad)

    def test_22_duplicate_JSON_and_incomplete_pin_reject(self):
        with self.assertRaises(ValueError): I.parsed(b'{"same":1,"same":2}')
        with self.assertRaises(M.Refusal): M.pin({"git_blob":"0"*40,"bytes":1})
        f = fixture()
        duplicate = f["raw"].replace(b'"schema_version": 1',b'"schema_version": 1, "schema_version": 1')
        with self.assertRaises(ValueError): E.parse_manifest(duplicate)

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--result",required=True)
    args = p.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(AppendTests)
    if suite.countTestCases() != 22:
        raise RuntimeError("OWNED22_DOMAIN")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    record = {"schema":"p196.ledger-append.owned-fixtures.v1","status":"PASS" if result.wasSuccessful() else "FAIL",
        "cases":suite.countTestCases(),"ran":result.testsRun,"failures":len(result.failures),
        "errors":len(result.errors),"skipped":len(result.skipped),
        "fixture_names":unittest.defaultTestLoader.getTestCaseNames(AppendTests),
        "synthetic_DATA_is_not_genuine_admission":True,"original_requests":0,"native_commands":0}
    path = Path(args.result)
    with path.open("xb") as stream:
        stream.write(I.encoded(record))
    return 0 if result.wasSuccessful() and result.testsRun == 22 and not result.skipped else 1

if __name__ == "__main__":
    raise SystemExit(main())
