#!/usr/bin/env python3
"""Real-file synthetic bridge tests; no original request, native result, or Root authority."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

BOOTSTRAP_PIN={"bytes":3577,"sha256":"9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e","git_blob":"d3d469226b8fda4256be75884ec7f40fcb601fef"}
def bootstrap():
    path=Path(__file__).with_name("resume_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact continuation bootstrap")
    spec=importlib.util.spec_from_file_location("resume_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S=B.C,B.P,B.S

import argparse
import inspect
import sys
import unittest

CORE_PIN={"bytes":40541,"sha256":"9b71e225c93be6b470beaf5c6e970bb0dd934b7dbb914882eee5047df6cbcedf","git_blob":"33ff5117b5f48fc2f6af6754ab99d8f54adeb668"}
NATIVE_PIN={"bytes":32032,"sha256":"7173ec4b77482b2466c5bbdea4768a5c76f2177f68e0a8dc83ec4ba89ee80efe","git_blob":"0a5b317017ae669e1e6ac0950b551c7eaf1d969a"}
R=B.local_module("resume_core.py",CORE_PIN)
N=B.local_module("resume_native.py",NATIVE_PIN)
MODULE="P196.Boundaries.Seams.MovingAntiCopyTransfer"

def current_source(cfg,held):
    files=copy.deepcopy(held["original-inputs.json"]["files"])
    change=cfg["changed_source"];extra=cfg["independent_source"]
    files[change["path"]]={"mode":"100644","identity":change["after"]}
    files[extra["path"]]={"mode":"100644","identity":extra["identity"]}
    files[extra["registry_path"]]={"mode":"100644","identity":extra["registry_identity"]}
    registry=copy.deepcopy(held["original-registry.json"])
    registry["projects"][extra["project"]]=copy.deepcopy(held["independent-registry.json"][extra["project"]])
    rh=hashlib.sha256(json.dumps(registry,sort_keys=True).encode()).hexdigest()
    modules={n:p["sha256"] for n,p in S.module_pins(files).items()}
    weights={n:p["bytes"] for n,p in S.module_pins(files).items()}
    graph=copy.deepcopy(held["original-graph.json"]["graph"]);graph[MODULE]=[]
    th=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":rh,
        "toolchain":"leanprover/lean4:v4.19.0"},sort_keys=True).encode()).hexdigest()
    return {"files":files,"modules_sha256":modules,"weights":weights,"graph":graph,"registry":registry,
            "registry_sha256":rh,"source_tree_sha256":th}

def source_key(cfg,observed):
    return {"snapshot":cfg["current"],"input_inventory":C.pin(C.encoded(observed["files"])),
            "source_tree_sha256":observed["source_tree_sha256"],"module_count":len(observed["modules_sha256"])}

def fixture_authority(cfg):
    cp=C.file_pin(B.PACKAGE/"configuration.json");mp=C.file_pin(B.PACKAGE/"controls.json")
    value={"schema":"p196.public-native.resume619-current7526-root-input.v1",
      "selection_status":"ROOT_SELECTED_SIX_ORIGINAL_ARCHIVES_AND_CURRENT_NATIVE_CONTINUATION",
      "repository":cfg["repository"],"branch":cfg["branch"],"current_snapshot":cfg["current"],
      "configuration":cp,"controls_manifest":mp,
      "original_run":{k:cfg["original"][k] for k in ("run","attempt","head")},
      "original_jobs":cfg["original"]["jobs"],"original_artifacts":cfg["original"]["artifacts"],
      "original_request_counts_before":{str(a["id"]):0 for a in cfg["original"]["artifacts"]},
      "original_LOG_requests_authorized":0,"original_ZIP_requests_per_artifact_authorized":1,
      "fresh_suffix_compilations":6907,"fresh_same_object_replays":7526,"literal_audits":5,
      "early_source_precheck":cfg["early_precheck"],"expected_ci_parents":["1"*40],
      "expected_workflow":N.WORKFLOW,"expected_run_number":2,"expected_attempt":1,
      "previous_failed_attempt":copy.deepcopy(cfg["previous_failed_attempt"]),
      "source_actual":cfg["current_actual"],"root_review":C.pin(b"SYNTHETIC UNIT REVIEW; NO ROOT AUTHORITY"),
      "native_acceptance":None,"remote_ref_writes":False}
    return cp,mp,value

class CurrentDomainTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg=B.regular_json(B.PACKAGE/"configuration.json")[1]
        cls.held=R.data(cls.cfg)
        cls.observed=current_source(cls.cfg,cls.held)
        cls.selection,cls.automatic,cls.boundary=R.source_boundary(cls.cfg,cls.held,cls.observed)

    def test_01_whole_current_source_registry_and_exact_7526_coverage(self):
        q=self.selection
        self.assertEqual((len(self.observed["files"]),len(self.observed["modules_sha256"])),(8230,7526))
        self.assertEqual(len(self.observed["registry"]["projects"]),689)
        owners={n:r["index"] for r in q["parts"] for n in r["targets"]}
        self.assertEqual(owners,q["module_owners"])
        self.assertEqual(set(owners),set(self.observed["graph"]))
        self.assertEqual(sum(len(r["targets"]) for r in q["parts"][3:]),6907)
        self.assertEqual(self.boundary["source_additions"][0]["path"],self.cfg["independent_source"]["path"])
        self.assertEqual(self.boundary["official_replay_credit"],0)
        self.assertFalse(self.boundary["native_acceptance"])

    def test_02_original_619_and_all_old_owners_literal_new_topology_closed(self):
        old=self.held["original-plan.json"];q=self.selection
        for i in (0,1,2):self.assertEqual(q["parts"][i]["targets"],old["parts"][i]["targets"])
        self.assertEqual(sum(len(q["parts"][i]["targets"]) for i in (0,1,2)),619)
        self.assertEqual({n:i for n,i in q["module_owners"].items() if n!=MODULE},old["module_owners"])
        self.assertEqual(q["parts"][3]["topological_targets"],[MODULE,*old["parts"][3]["topological_targets"]])
        self.assertEqual(q["parts"][3]["targets"],sorted([MODULE,*old["parts"][3]["targets"]]))
        self.assertEqual(S.part(q,3),q["parts"][3])
        self.assertIn(MODULE,S.command(q,3))
        for row in q["parts"]:
            prior=set().union(*(set(q["parts"][i]["targets"]) for i in row["predecessors"])) if row["predecessors"] else set()
            self.assertTrue(all(set(self.observed["graph"][n])<=prior|set(row["targets"]) for n in row["targets"]))

    def test_03_changed_predecessor_missing_addition_or_extra_input_refused(self):
        extra=self.cfg["independent_source"]
        variants=[]
        o=copy.deepcopy(self.observed);n=next(n for n in o["files"] if n!=self.cfg["changed_source"]["path"])
        o["files"][n]["identity"]["sha256"]="0"*64;variants.append(o)
        o=copy.deepcopy(self.observed);del o["files"][extra["path"]];variants.append(o)
        o=copy.deepcopy(self.observed);o["files"]["lean/unselected.txt"]={"mode":"100644","identity":C.pin(b"x")};variants.append(o)
        for o in variants:
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)

    def test_04_complete_old_registry_value_cannot_drift(self):
        o=copy.deepcopy(self.observed);o["registry"]["projects"].pop("MovingAntiCopyTransfer")
        self.assertEqual(o["registry"],self.held["original-registry.json"])
        o=copy.deepcopy(self.observed)
        name=next(n for n in o["registry"]["projects"] if n!="MovingAntiCopyTransfer")
        o["registry"]["projects"][name]["title"]="UNSELECTED CHANGE"
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)
        o=copy.deepcopy(self.observed);o["registry"]["allowed_axioms"].append("unselectedAxiom")
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)

    def test_05_new_registry_must_preserve_all_fourteen_exact_endpoints(self):
        for mutation in ("missing","wrong","extra"):
            held=copy.deepcopy(self.held);entry=held["independent-registry.json"]["MovingAntiCopyTransfer"]
            if mutation=="missing":entry["endpoints"].pop()
            elif mutation=="wrong":entry["endpoints"][0]="Other.prefixBalance"
            else:entry["endpoints"].append("MovingAntiCopyTransfer.mass")
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_06_header_pair_cannot_substitute_original_or_any_proof(self):
        for field in ("original_utf8","canonical_utf8"):
            held=copy.deepcopy(self.held)
            held["independent-source.json"][field]+="\n-- unselected source drift\n"
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        held=copy.deepcopy(self.held)
        held["independent-source.json"]["canonical_utf8"]=held["independent-source.json"]["original_utf8"]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_07_new_and_existing_import_edges_are_exact(self):
        o=copy.deepcopy(self.observed);o["graph"][MODULE]=[next(iter(self.held["original-graph.json"]["graph"]))]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)
        o=copy.deepcopy(self.observed);n=next(n for n in o["graph"] if n!=MODULE);o["graph"][n]=[MODULE]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)

    def test_08_canonical_source_bytes_weight_and_mode_are_exact(self):
        for field in ("weight","hash","mode"):
            o=copy.deepcopy(self.observed)
            if field=="weight":o["weights"][MODULE]-=4
            elif field=="hash":o["modules_sha256"][MODULE]=self.cfg["independent_source"]["original"]["sha256"]
            else:o["files"][self.cfg["independent_source"]["path"]]["mode"]="100755"
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,o)

    def test_09_old_schedule_or_failed_batch_credit_cannot_be_inserted(self):
        held=copy.deepcopy(self.held);name=held["original-plan.json"]["parts"][3]["targets"][0]
        held["original-plan.json"]["parts"][2]["targets"].append(name)
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        cfg=copy.deepcopy(self.cfg);cfg["exact_domain"]["old_prefix_parts"]=[0,1,2,3]
        with self.assertRaises(ValueError):R.source_boundary(cfg,self.held,self.observed)

    def test_10_early_view_uses_literal_part_command_and_uncredited_domain(self):
        early=R.early_selection(self.cfg,self.selection);key=source_key(self.cfg,self.observed)
        self.assertEqual(len(early["parts"]),36)
        for i in range(36):self.assertEqual(S.part(early,i)["targets"],[MODULE] if i==3 else [])
        self.assertEqual(S.command(early,3),["lake","build",MODULE])
        self.assertEqual(S.domain(early,3,key)["modules"],[MODULE])
        self.assertEqual(early["early_precheck"]["continuation_compilation_credit"],0)
        self.assertFalse(early["early_precheck"]["kernel_replay_acceptance"])
        self.assertIsNone(early["early_precheck"]["Root_native_acceptance"])

    def test_11_early_call_requires_exact_source_compiler_context_and_limits(self):
        early=R.early_selection(self.cfg,self.selection);key=source_key(self.cfg,self.observed)
        native=C.pin(b"SYNTHETIC UNIT COMPILER; NOT NATIVE EVIDENCE")
        runtime={"compiler_native":native}
        ctx={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
             "compilation_domain":S.domain(early,3,key),"lean":{"native_identity":native}}
        identity=self.cfg["independent_source"]["identity"]
        metadata={"kind":"lean","compilation_module":MODULE,"context":C.pin(C.encoded(ctx)),"native":native,
          "compilation_source_before":identity,"compilation_source_after":identity,
          "per_module_wall_seconds":1200,"per_module_address_space":8589934592}
        row={"schema":"p196.public-full.command.v1","status":"PASSED","returncode":0,"complete_streams":True,
             "overflow":False,"interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"metadata":metadata}
        S.validate_calls([row],ctx,early,3,key,runtime,{MODULE:identity})
        for field,value in (("compilation_module","P196.Other"),("compilation_source_after",C.pin(b"changed")),
                            ("per_module_wall_seconds",1201),("context",C.pin(b"other"))):
            r=copy.deepcopy(row);r["metadata"][field]=value
            with self.assertRaises(ValueError):S.validate_calls([r],ctx,early,3,key,runtime,{MODULE:identity})
        with self.assertRaises(ValueError):S.validate_calls([],ctx,early,3,key,runtime,{MODULE:identity})
        with self.assertRaises(ValueError):S.validate_calls([row,row],ctx,early,3,key,runtime,{MODULE:identity})

    def test_12_early_scope_rejects_wrong_module_owner_or_total(self):
        q=copy.deepcopy(self.selection);q["module_owners"][MODULE]=0
        with self.assertRaises(ValueError):R.early_selection(self.cfg,q)
        q=copy.deepcopy(self.selection);q["module_count"]=7525
        with self.assertRaises(ValueError):R.early_selection(self.cfg,q)
        cfg=copy.deepcopy(self.cfg);cfg["independent_source"]["module"]="P196.Other"
        with self.assertRaises(ValueError):R.early_selection(cfg,self.selection)

    def test_13_current_Root_contract_has_exact_7526_and_early_requirements(self):
        cp,mp,value=fixture_authority(self.cfg)
        self.assertEqual(N.root_authority(value,self.cfg,cp,mp),value)
        for key,bad in (("fresh_suffix_compilations",6906),("fresh_same_object_replays",7525),
                        ("expected_attempt",True),("native_acceptance",True),("remote_ref_writes",True)):
            wrong=copy.deepcopy(value);wrong[key]=bad
            with self.assertRaises(ValueError):N.root_authority(wrong,self.cfg,cp,mp)
        wrong=copy.deepcopy(value);wrong["early_source_precheck"]["product_reuse"]=True
        with self.assertRaises(ValueError):N.root_authority(wrong,self.cfg,cp,mp)

    def test_14_old_grant_missing_or_additional_authority_is_refused(self):
        cp,mp,value=fixture_authority(self.cfg)
        variants=[]
        v=copy.deepcopy(value);v["schema"]="p196.public-native.resume619-root-input.v1";variants.append(v)
        v=copy.deepcopy(value);del v["early_source_precheck"];variants.append(v)
        v=copy.deepcopy(value);v["reuse_early_products"]=True;variants.append(v)
        v=copy.deepcopy(value);v["original_request_counts_before"][str(self.cfg["original"]["artifacts"][0]["id"])]=1;variants.append(v)
        for v in variants:
            with self.assertRaises(ValueError):N.root_authority(v,self.cfg,cp,mp)

    def test_15_antecedent_fiftysix_methods_and_thirteen_whole_files_literal(self):
        directory,files=N.antecedent_inputs()
        self.assertEqual(len(files),13)
        source=(directory/"test_resume.py").read_text("utf-8")
        names=re.findall(r"^    def (test_[A-Za-z0-9_]+)\(",source,re.M)
        self.assertEqual(len(names),56);self.assertEqual(len(set(names)),56)
        self.assertEqual(files["test_resume.py"]["git_blob"],"cc2e9615dd3f269900d6376f093ff0444a3e2de5")
        self.assertEqual({n:C.file_pin(directory/n,16777216) for n in files},files)
        self.assertTrue(B.unchanged_old_controls())

    def test_16_resources_and_original_restore_scope_remain_literal(self):
        directory,_=N.antecedent_inputs()
        oldcfg=B.regular_json(directory/"configuration.json")[1]
        self.assertEqual(self.cfg["artifact_limits"],oldcfg["artifact_limits"])
        self.assertEqual(self.cfg["original_archive_policy"],oldcfg["original_archive_policy"])
        self.assertEqual(self.cfg["original"],oldcfg["original"])
        self.assertEqual(self.cfg["old_controls"],oldcfg["old_controls"])
        oldsource=(directory/"resume_core.py").read_text("utf-8")
        current=(B.PACKAGE/"resume_core.py").read_text("utf-8")
        self.assertEqual(current[current.index("def fresh_name("):],oldsource[oldsource.index("def fresh_name("):])
        self.assertEqual((B.PACKAGE/"resume_transport.py").read_bytes(),(directory/"resume_transport.py").read_bytes())
        self.assertEqual((B.PACKAGE/"resume_bootstrap.py").read_bytes(),(directory/"resume_bootstrap.py").read_bytes())

    def test_17_exact_hho_repair_inverse_and_prior_failed_run_refusals(self):
        pair=self.held["independent-source.json"]
        repair=pair["hypothesis_repair"]
        before=pair["canonical_before_utf8"];after=pair["canonical_utf8"]
        forward=before
        for span in repair["spans"]:
            self.assertEqual(forward.count(span["before"]),1)
            forward=forward.replace(span["before"],span["after"])
        self.assertEqual(forward,after)
        inverse=after
        for span in reversed(repair["spans"]):
            self.assertEqual(inverse.count(span["after"]),1)
            inverse=inverse.replace(span["after"],span["before"])
        self.assertEqual(inverse,before)
        self.assertEqual(len(after.encode())-len(before.encode()),36)
        for mutation in ("missing","wrong-hypothesis","before-drift","failure-drift"):
            held=copy.deepcopy(self.held);p=held["independent-source.json"]
            if mutation=="missing":p["hypothesis_repair"]["spans"].pop()
            elif mutation=="wrong-hypothesis":p["hypothesis_repair"]["spans"][0]["after"]=p["hypothesis_repair"]["spans"][0]["after"].replace("hho","hli")
            elif mutation=="before-drift":p["canonical_before_utf8"]+="\n-- unselected\n"
            else:p["hypothesis_repair"]["previous_failed_attempt"]["prefix_started"]=True
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        cp,mp,value=fixture_authority(self.cfg)
        self.assertEqual(value["expected_run_number"],2)
        self.assertEqual(N.root_authority(value,self.cfg,cp,mp),value)
        for number in (1,3,True):
            wrong=copy.deepcopy(value);wrong["expected_run_number"]=number
            with self.assertRaises(ValueError):N.root_authority(wrong,self.cfg,cp,mp)
        wrong=copy.deepcopy(value)
        wrong["previous_failed_attempt"]["original_request_counts"][str(self.cfg["original"]["artifacts"][0]["id"])]=1
        with self.assertRaises(ValueError):N.root_authority(wrong,self.cfg,cp,mp)
        self.assertFalse(value["previous_failed_attempt"]["prefix_started"])
        self.assertIsNone(value["previous_failed_attempt"]["current_native_acceptance"])

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    out=Path(args.out).resolve();C.need(not out.exists() and not out.is_symlink(),"Fresh owned current-domain report")
    current_names=sorted(N.FILES|{"controls.json"})
    before={n:C.file_pin(B.PACKAGE/n,16777216) for n in current_names}
    prior,prior_pins=N.antecedent_inputs()
    old={n:C.file_pin(B.OLD/n,1048576) for n in B.OLD_PINS}
    C.enable_reaping();suite=unittest.defaultTestLoader.loadTestsFromTestCase(CurrentDomainTests)
    methods=[n for n in dir(CurrentDomainTests) if n.startswith("test_")]
    C.need(len(methods)==17 and suite.countTestCases()==17,"Exactly seventeen current-domain methods")
    result=unittest.TextTestRunner(stream=sys.stderr,verbosity=2).run(suite)
    cleanup=C.cleanup_owned()
    unchanged=before=={n:C.file_pin(B.PACKAGE/n,16777216) for n in current_names} and old=={n:C.file_pin(B.OLD/n,1048576) for n in B.OLD_PINS} and (prior,prior_pins)==N.antecedent_inputs()
    good=result.wasSuccessful() and not result.skipped and result.testsRun==17 and unchanged and cleanup=={"killed":[],"remaining":{}}
    report={"schema":"p196.public-native.current7526-domain-cases.v1","status":"PASSED" if good else "FAILED",
      "ran":result.testsRun,"expected":17,"methods":methods,"failures":[str(x[0]) for x in result.failures],
      "errors":[str(x[0]) for x in result.errors],"skipped":[str(x[0]) for x in result.skipped],
      "unchanged_inputs":unchanged,"cleanup":cleanup,"original_endpoint_requests":0,"native_execution":False,"Root_authority":None}
    C.atomic(out,report,initial=True)
    print(json.dumps({"report":C.file_pin(out),"status":report["status"],"ran":result.testsRun},sort_keys=True),flush=True)
    return 0 if good else 1

if __name__=="__main__":raise SystemExit(main())
