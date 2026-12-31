#!/usr/bin/env python3
"""Fourteen pure metadata regressions for the disabled original-queue3 provider bridge.

No network, subprocess, binary provider, Lean, or runtime mutation is used.
Python execution is a mandatory future preflight, not an authoring-time claim.
"""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

ARGS=None
NS=None
RAW=None
DOC=None
DELTA=None
ORIGINAL=None
CANDIDATE=None
MODULE="P196.Direct196Overflow.COneAOneG42PairedHistory"
FINITE="P196.Direct196Overflow.COneAOneFiveParentFinite"
ACTUAL="P196.Direct196Overflow.COneAOneFiveParentActual"

class Rejected(RuntimeError):
    pass

def need(value,message):
    if not value:
        raise Rejected(message)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
        "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def exact_file(root,item):
    relative=Path(item["path"])
    need(not relative.is_absolute() and ".." not in relative.parts,"Unsafe fixture path")
    path=(root/relative).resolve()
    need(path.is_relative_to(root) and path.is_file() and not (root/relative).is_symlink(),
         "Missing regular fixture")
    data=path.read_bytes()
    need(pin(data)==item["pin"],"Fixture identity differs")
    return data

def initialize(args):
    global NS,RAW,DOC,DELTA,ORIGINAL,CANDIDATE
    root=Path(args.root).resolve()
    manifest=json.loads(Path(args.fixture_manifest).read_bytes())
    need(manifest["schema"]=="P196_QUEUE5_QUEUE3_CONTEXT_REGRESSION_FIXTURE_V1" and
         manifest["status"]=="TEST_ONLY_ORIGINAL_METADATA_NO_NATIVE_CONTEXT",
         "Wrong fixture scope")
    RAW={role:exact_file(root,item) for role,item in manifest["files"].items()}
    DOC={role:json.loads(data) for role,data in RAW.items() if role!="adapter"}
    CANDIDATE=Path(args.component).read_bytes()
    ORIGINAL=Path(args.original_function).read_bytes()
    DELTA=json.loads(Path(args.delta).read_bytes())
    need(pin(CANDIDATE)==DELTA["selected_component"] and
         pin(ORIGINAL)==DELTA["original_function"],"Component/donor identity differs")
    tree=ast.parse(CANDIDATE)
    need(all(isinstance(n,(ast.Assign,ast.FunctionDef)) for n in tree.body),
         "Component has an unexpected top-level effect")
    NS={"need":need,"pin":pin}
    exec(compile(tree,"<pinned-queue3-metadata-component>","exec"),NS)
    need(all(pin(RAW[role])==expected for role,expected in
             NS["QUEUE3_ORIGINAL_CONTEXT_PINS"].items()),"Original context fixture differs")

def shared(P=None,old=None,ready=None,config=None):
    return NS["queue3_original_shared_intersection"](
        DOC["provider_plan"] if old is None else old,
        DOC["queue_ready"] if ready is None else ready,
        DOC["config"] if config is None else config,
        DOC["selected_plan"] if P is None else P)

def leaf(role,P=None,ready=None):
    return NS["queue3_original_leaf_intersection"](
        DOC[role] if ready is None else ready,DOC["provider_plan"],DOC["selection"],
        DOC["selected_plan"] if P is None else P)

class OriginalQueue3ContextTests(unittest.TestCase):
    def test01_actual_shared88_191_intersection87(self):
        self.assertEqual(len(DOC["provider_plan"]["providers"]),88)
        self.assertEqual(len(DOC["queue_ready"]["context_files"]),191)
        self.assertEqual(len(shared()),87)
        self.assertEqual(set(DOC["provider_plan"]["providers"])-set(shared()),{FINITE})

    def test02_original_three_leaf_intersections(self):
        for role,count in (("leaf_e2d2",87),("leaf_c29",88),("leaf_002",89)):
            with self.subTest(role=role):
                self.assertEqual(len(leaf(role)),count)
                self.assertEqual({r["module"] for r in DOC[role]["restored_accepted_objects"]}
                    -set(leaf(role)),{FINITE,ACTUAL})

    def test03_hard_context_pins_reject_self_consistent_descriptor_repin(self):
        roles={"source","audit","imported_axiom","plan","target","report","completion",
            "source_consumption","ready","promotion","accepted_object","publication_manifest",
            "queue_result","queue_completion","queue_ready","queue_started","config","adapter",
            "guard","selection","provider_plan","stage_compile","stage_default_replay",
            "stage_imported_axiom_audit","stage_full_literal_audit","custody_adoption","qualified_row"}
        source=DOC["selection"]["targets"][1]["source"]
        for changed in ("queue_ready","provider_plan","queue_result","publication_manifest"):
            with self.subTest(role=changed):
                raw={role:RAW.get(role,b"{}") for role in roles}
                raw[changed]=raw[changed]+b"\n"
                descriptor={"schema":"p196.original-queue3-four-gate-copied-provider.v1",
                    "status":"LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY","module":MODULE,
                    "source":source,"query_events":[1,0,2,1],
                    "provider_execution_permitted":False,"canonical_registry_promotion":False,
                    "files":{role:{"pin":pin(value)} for role,value in raw.items()}}
                with self.assertRaisesRegex(Rejected,"Pinned original queue3 context differs"):
                    NS["verify_queue3_provider"](descriptor,{}, {},raw,MODULE)

    def test04_selected_source_identity_change_rejected(self):
        P=copy.deepcopy(DOC["selected_plan"])
        name=shared()[0]
        P["providers"][name]["source"]["sha256"]="0"*64
        with self.assertRaisesRegex(Rejected,"Shared queue3 source/object/import"):
            shared(P=P)

    def test05_selected_object_identity_change_rejected(self):
        P=copy.deepcopy(DOC["selected_plan"])
        name=shared()[0]
        P["providers"][name]["object"]["git_blob"]="0"*40
        with self.assertRaisesRegex(Rejected,"Shared queue3 source/object/import"):
            shared(P=P)

    def test06_selected_import_identity_change_rejected(self):
        P=copy.deepcopy(DOC["selected_plan"])
        name=shared()[0]
        P["providers"][name]["imports"].append("P196.Unselected.Fixture")
        with self.assertRaisesRegex(Rejected,"Shared queue3 source/object/import"):
            shared(P=P)

    def test07_required_original_provider_cannot_be_omitted(self):
        P=copy.deepcopy(DOC["selected_plan"])
        del P["providers"][shared()[0]]
        with self.assertRaisesRegex(Rejected,"metadata-only rows leaked"):
            shared(P=P)

    def test08_finite_and_d763_cannot_enter_native_union(self):
        for name in (FINITE,ACTUAL):
            with self.subTest(module=name):
                P=copy.deepcopy(DOC["selected_plan"])
                P["providers"][name]={}
                with self.assertRaisesRegex(Rejected,"metadata-only rows leaked"):
                    shared(P=P)

    def test09_original_finite_metadata_cannot_be_rebound(self):
        old=copy.deepcopy(DOC["provider_plan"])
        ready=copy.deepcopy(DOC["queue_ready"])
        config=copy.deepcopy(DOC["config"])
        old["providers"][FINITE]["source"]["git_blob"]="0"*40
        config["provider_basis"]["providers"][FINITE]["source"]["git_blob"]="0"*40
        next(r for r in ready["restored_accepted_objects"] if r["module"]==FINITE)[
            "source_git_blob"]="0"*40
        with self.assertRaisesRegex(Rejected,"Unselected original finite metadata identity"):
            shared(old=old,ready=ready,config=config)

    def test10_prior_d763_metadata_cannot_be_rebound(self):
        ready=copy.deepcopy(DOC["leaf_e2d2"])
        next(r for r in ready["restored_accepted_objects"] if r["module"]==ACTUAL)[
            "object_git_blob"]="0"*40
        with self.assertRaisesRegex(Rejected,"Original nonimport source/object identity"):
            leaf("leaf_e2d2",ready=ready)

    def test11_duplicate_original_leaf_provider_rejected(self):
        ready=copy.deepcopy(DOC["leaf_e2d2"])
        ready["restored_accepted_objects"].append(copy.deepcopy(
            ready["restored_accepted_objects"][0]))
        with self.assertRaisesRegex(Rejected,"leaf metadata-only scope differs"):
            leaf("leaf_e2d2",ready=ready)

    def test12_prior_promoted_intersection_identity_required(self):
        for field in ("object","imports"):
            with self.subTest(field=field):
                P=copy.deepcopy(DOC["selected_plan"])
                if field=="object":
                    P["providers"][MODULE]["object"]["sha256"]="0"*64
                else:
                    P["providers"][MODULE]["imports"].append("P196.Unselected.Fixture")
                with self.assertRaisesRegex(Rejected,"Selected queue3 leaf intersection"):
                    leaf("leaf_c29",P=P)

    def test13_whole_function_inverse_and_gate_invariants(self):
        transformed=ORIGINAL.decode()
        for edit in DELTA["edits"]:
            self.assertEqual(transformed.count(edit["old"]),edit["occurrences"])
            transformed=transformed.replace(edit["old"],edit["new"])
        self.assertEqual(pin(transformed.encode()),DELTA["selected_function"])
        self.assertTrue(CANDIDATE.decode().endswith(transformed))
        for edit in reversed(DELTA["edits"]):
            self.assertEqual(transformed.count(edit["new"]),edit["occurrences"])
            transformed=transformed.replace(edit["new"],edit["old"])
        self.assertEqual(transformed.encode(),ORIGINAL)
        candidate=CANDIDATE.decode()
        for text in ("POLICY.verify_completed_gate_rows(report,done,source,module)",
            'marker["automatic_reentry_allowed"] is False',
            'stage["effective_limits"]["cpu_seconds"]==600',
            'stage["effective_limits"]["memory_bytes"]==8589934592',
            'stage["effective_limits"]["cpu_count"]==1',
            'objects[0]["component_accepted"] is True',
            'promotion["authority"]["provider_replay_allowed"] is False'):
            self.assertIn(text,candidate)

    def test14_no_io_and_exact_original_metadata_scope(self):
        self.assertEqual(len(NS["QUEUE3_ORIGINAL_CONTEXT_PINS"]),11)
        self.assertEqual(set(NS["QUEUE3_METADATA_ONLY"]),{FINITE,ACTUAL})
        tree=ast.parse(CANDIDATE)
        forbidden={"open","exec","eval","compile","__import__","read_bytes","write_bytes",
            "read_text","write_text","Popen","run","system","urlopen","request","unlink",
            "mkdir","rmdir","chmod","replace","rename"}
        for node in ast.walk(tree):
            if isinstance(node,ast.Call):
                called=node.func.id if isinstance(node.func,ast.Name) else (
                    node.func.attr if isinstance(node.func,ast.Attribute) else None)
                self.assertNotIn(called,forbidden)
        self.assertFalse(any(isinstance(n,(ast.Import,ast.ImportFrom)) for n in ast.walk(tree)))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--component",required=True)
    parser.add_argument("--original-function",required=True)
    parser.add_argument("--delta",required=True)
    parser.add_argument("--fixture-manifest",required=True)
    parser.add_argument("--root",required=True)
    args=parser.parse_args()
    initialize(args)
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OriginalQueue3ContextTests)
    need(suite.countTestCases()==14,"Expected fourteen pure metadata regressions")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if result.wasSuccessful() else 1

if __name__=="__main__":
    sys.exit(main())
