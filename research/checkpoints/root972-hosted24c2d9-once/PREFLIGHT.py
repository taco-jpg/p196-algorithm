#!/usr/bin/env python3
"""Eight pure integration checks. No archive, provider execution or native source entry."""
import argparse
import ast
import copy
import importlib.util
import json
from pathlib import Path
import sys
import unittest

parser=argparse.ArgumentParser()
parser.add_argument("--controller",required=True)
parser.add_argument("--original",required=True)
parser.add_argument("--plan",required=True)
parser.add_argument("--inputs",required=True)
args=parser.parse_args()
spec=importlib.util.spec_from_file_location("eighth_boundary_hosted_under_test",args.controller)
M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
G=M.load_original(args.original)
P=json.loads(Path(args.plan).read_text())
FILES=Path(args.inputs)
C=json.loads((FILES/"CONFIG.json").read_text())
T=json.loads((FILES/"TARGET.json").read_text())
MAP=json.loads((FILES/"INPUT_MAP.json").read_text())

def selected_plan():
    p=copy.deepcopy(P)
    p["status"]="ROOT_FROZEN_HOSTED24C2D9_THREE_PROVIDER"
    p["execution"]["authorized"]=True
    p["fresh"]["status"]="ROOT_SELECTED_EIGHTH_BOUNDARY_THREE_PROVIDER"
    if p["fresh"]["independent_adapter_peer"] is None:
        p["fresh"]["independent_adapter_peer"]={"bytes":1,"sha256":"0"*64,"git_blob":"0"*40}
    return p

def ready_fixture():
    rows=[]
    for module,pin in C["provider_basis"]["providers"].items():
        rows.append({"module":module,"source_git_blob":pin["source"]["git_blob"],
             "object_git_blob":pin["object"]["git_blob"],"bytes":pin["object"]["bytes"],
             "sha256":pin["object"]["sha256"],"permissions":0o444,
             "source_identity":{"bytes":pin["source"]["bytes"],"sha256":pin["source"]["sha256"],
                                "permissions":0o444},"provider_compilation_or_replay":False})
    r={"schema":"p196.root972.three-provider-preparation.v1",
       "status":"PASS_COPY_ONLY_THREE_PROVIDER_PREPARATION_UNENTERED",
       "target":M.TARGET,"source":M.SOURCE,"module":M.MODULE,"context":str(M.CONTEXT),
       "config":P["fresh"]["config"],"adapter":P["fresh"]["adapter"],
       "provider_basis":C["provider_basis"],"basis_ready":P["original"]["ready"],
       "provider_count":3,"restored_accepted_objects":rows,"runtime_records":[{} for _ in range(1497)],
       "context_files":[{} for _ in range(9)],"native_actions":0,"provider_builds":0,
       "provider_replays":0,"restoration_actions":0,"selected_target":copy.deepcopy(T)}
    pin=M.identity((json.dumps(r,sort_keys=True)+"\n").encode())
    printed={"target":M.TARGET,"ready":pin,"ready_path":str(M.CONTEXT/"READY.json"),
             "provider_count":3,"context_files":9,"native_actions":0}
    return r,pin,printed

class ThreeProviderIntegration(unittest.TestCase):
    def test_01_python_sources_compile_without_execution(self):
        for path in [Path(args.controller),FILES/"ADAPTER.py",FILES/"FINALIZER.py"]:
            compile(path.read_bytes(),str(path),"exec")
        self.assertEqual(M.SOURCE,"24c2d96d2f94ab7010a120ce8f84b99c00ba695d")
        self.assertEqual(M.TARGET,"24c2d9")

    def test_02_only_original_named_exports_are_loaded(self):
        raw=Path(args.original).read_bytes()
        self.assertEqual(M.identity(raw),M.ORIGINAL_ENVELOPE_PIN)
        tree=ast.parse(raw.decode())
        for name in M.ORIGINAL_EXPORTS:
            found=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name==name]
            self.assertEqual(len(found),1)
            self.assertTrue(callable(G[name]))
        self.assertEqual(G["ROOT"],M.BASIS_ROOT)
        self.assertEqual(G["CONTEXT"],M.BASIS_CONTEXT)
        self.assertEqual(G["SOURCE"],"646137d668645465989a23a11863737669216e09")
        self.assertEqual(str(M.ROOT),"/workspace/scratch/5c8c105226cc/eighth_boundary_firstentry_24c2d9_v1")

    def test_03_unselected_plan_is_rejected_before_hydration(self):
        p=selected_plan()
        p["status"]="UNSELECTED_THREE_PROVIDER_REVIEW_PENDING"
        with self.assertRaises(RuntimeError):
            M.validate_plan(p,G)
        p=selected_plan();p["execution"]["authorized"]=False
        with self.assertRaises(RuntimeError):
            M.validate_plan(p,G)

    def test_04_selected_exact_scope_and_counts(self):
        p=selected_plan();M.validate_plan(p,G)
        for mutate in [
            lambda q:q["execution"].update(query_events=[3,0,6,3]),
            lambda q:q["fresh"].update(effective_provider_count=1),
            lambda q:q["preceding646"].update(source_entry_status="UNENTERED"),
            lambda q:q["preceding6f47"].update(status="PENDING_ACTUAL_OUTCOME")]:
            q=copy.deepcopy(p);mutate(q)
            with self.assertRaises(RuntimeError):
                M.validate_plan(q,G)

    def test_05_exact86_new_root_paths_and_rejections(self):
        p=selected_plan()
        self.assertEqual(M.checked_stage_rows(p,G),MAP["files"])
        self.assertEqual(len(p["fresh"]["files"]),86)
        q=copy.deepcopy(p);q["fresh"]["files"][1]["path"]=q["fresh"]["files"][0]["path"]
        with self.assertRaises(RuntimeError):M.checked_stage_rows(q,G)
        q=copy.deepcopy(p);q["fresh"]["files"][0]["mode"]=0o755
        with self.assertRaises(RuntimeError):M.checked_stage_rows(q,G)
        q=copy.deepcopy(p);q["fresh"]["files"][0]["path"]="../outside"
        with self.assertRaises(RuntimeError):M.checked_stage_rows(q,G)

    def test_06_exact_dynamic_ready_three_pairs_nine_files(self):
        r,pin,printed=ready_fixture()
        self.assertTrue(M.validate_three_ready(P,C,r,printed,pin))
        self.assertEqual({row["module"] for row in r["restored_accepted_objects"]},
                         set(C["provider_basis"]["providers"]))

    def test_07_wrong_ready_or_replay_claim_is_rejected(self):
        r,pin,printed=ready_fixture()
        for mutate in [
            lambda q:q.update(provider_count=1),
            lambda q:q.update(context_files=[{} for _ in range(5)]),
            lambda q:q.update(provider_replays=1),
            lambda q:q["restored_accepted_objects"][0].update(object_git_blob="0"*40),
            lambda q:q["selected_target"].update(imported_axiom_queries=[])]:
            bad=copy.deepcopy(r);mutate(bad)
            with self.assertRaises(RuntimeError):M.validate_three_ready(P,C,bad,printed,pin)
        bad=copy.deepcopy(printed);bad["ready"]={"bytes":0,"sha256":"0"*64,"git_blob":"0"*40}
        with self.assertRaises(RuntimeError):M.validate_three_ready(P,C,r,bad,pin)

    def test_08_actual_target_pin_types_queries_and_finalizer_cardinality(self):
        for kind in ("source","imported_axiom","audit"):
            pin=C["inputs"][kind]["pin"]
            self.assertEqual(T[kind+"_pin"],[pin["bytes"],pin["sha256"]])
            self.assertEqual(T[kind+"_git_sha1"],pin["git_blob"])
        self.assertEqual([len(T[k+"_queries"]) for k in ("source","imported_axiom","audit")],[7,14,7])
        self.assertEqual([T["public_theorem_declarations"],T["predicate_declarations"],T["literal_declarations"]],[2,5,7])
        source=(FILES/"FINALIZER.py").read_text()
        self.assertIn('len(self.report["restored_accepted_objects"]) == 3',source)
        self.assertIn("return len(admitted) == 1",source)
        self.assertEqual(M.identity((FILES/"ADAPTER.py").read_bytes()),C["adapter_pin"])
        self.assertEqual(M.identity((FILES/"FINALIZER.py").read_bytes()),C["provider_finalizer"]["pin"])
        self.assertEqual(C["target"],M.TARGET)
        self.assertEqual(C["context"],str(M.CONTEXT))

if __name__=="__main__":
    unittest.main(argv=[sys.argv[0]],verbosity=2)
