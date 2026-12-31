#!/usr/bin/env python3
"""Owned graph, typing, inverse-weight, and bounded-evidence fixtures; no native calls."""
from pathlib import Path
import argparse
import copy
import importlib.util
import tempfile
import unittest
from unittest import mock

spec=importlib.util.spec_from_file_location("owned_public_graph_probe",Path(__file__).with_name("public_graph_probe.py"))
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
C=G.C

def model():
    graph={"P196.A":[],"P196.B":["P196.A"],"P196.C":["P196.A"],
           "P196.D":["P196.B","P196.C"],"P196.E":["P196.D"],"P196.F":[]}
    return set(graph),graph,{n:i+1 for i,n in enumerate(sorted(graph))}

def repair_model():
    row={"path":"lean/P196/A.lean","mode":"100644","before":C.pin(b"old-A"),"after":C.pin(b"A")}
    return {"files":[row]},{"lean/P196/A.lean":{"mode":"100644","identity":row["after"]}},model()[2]

def tree_row(name,mode="100644",size="1"):
    return (mode+" blob "+"a"*40+" "+size+"\t"+name).encode()+b"\0"

def consolidation_model():
    canonical=b"import Std\n-- owned canonical\n"
    compatibility=("import "+G.CANONICAL_MODULE+"\n").encode("ascii")
    other=("import "+G.CONSOLIDATION_MODULE+"\n").encode("ascii")
    old_registry=b'{"scope":"old"}\n';new_registry=b'{"scope":"new"}\n'
    files={G.CONSOLIDATION_PATH:{"mode":"100644","identity":C.pin(compatibility)},
           G.CANONICAL_PATH:{"mode":"100644","identity":C.pin(canonical)},
           G.CONSOLIDATION_REGISTRY:{"mode":"100644","identity":C.pin(new_registry)},
           "lean/P196/Other.lean":{"mode":"100644","identity":C.pin(other)},
           "tools/lean_source.py":{"mode":"100644","identity":C.pin(b"owned lexical\n")}}
    baseline={"commit":"1"*40,"tree":"2"*40,"lean_tree":"de294c0c59f2f8d99f33a2b68933efb9562eddaa"}
    current={"commit":"3"*40,"tree":"4"*40,"lean_tree":"6f769c1267758a7e252cdab8efcb79d45df8b041"}
    operations=[{"operation":"M","path":G.CONSOLIDATION_PATH,
                 "before":{"mode":"100644",**C.pin(canonical)},"after":{"mode":"100644",**C.pin(compatibility)}},
                {"operation":"M","path":G.CONSOLIDATION_REGISTRY,
                 "before":{"mode":"100644",**C.pin(old_registry)},"after":{"mode":"100644",**C.pin(new_registry)}}]
    selection={"schema":"p196.public-native.BaseBirths-consolidation.selection.v1",
               "original_source_snapshot":baseline,"current_module_count":3,"operations":operations,
               "canonical_implementation":{"path":G.CANONICAL_PATH,"identity":C.pin(canonical),"changed":False},
               "semantic_graph_delta":{"module":G.CONSOLIDATION_MODULE,"before_P196_imports":[],
                 "after_P196_imports":[G.CANONICAL_MODULE],"canonical_P196_imports":[],
                 "old_source_bytes":len(canonical),"new_source_bytes":len(compatibility),
                 "all_other_import_bodies_changed":False}}
    graph={G.CANONICAL_MODULE:[],G.CONSOLIDATION_MODULE:[G.CANONICAL_MODULE],"P196.Other":[G.CONSOLIDATION_MODULE]}
    weights={G.CANONICAL_MODULE:len(canonical),G.CONSOLIDATION_MODULE:len(compatibility),"P196.Other":len(other)}
    return selection,files,graph,weights,baseline,current

class GraphProbeTests(unittest.TestCase):
    def test01_literal_four_way_output(self):
        modules,graph,weights=model()
        self.assertEqual(C.encoded(G.balanced_plan(modules,graph,weights,4)),
                         C.encoded(G.P.plan(modules,graph,weights)))

    def test02_all_four_finite_partition_counts(self):
        modules,graph,weights=model()
        for count in (4,8,16,32):
            with self.subTest(count=count):
                value=G.balanced_plan(modules,graph,weights,count)
                self.assertEqual(len(value["partitions"]),count)
                self.assertEqual(sum(len(r["targets"]) for r in value["partitions"]),6)
                self.assertEqual(set().union(*(set(r["targets"]) for r in value["partitions"])),modules)
                for row in value["partitions"]:
                    self.assertTrue(set(row["targets"])<=set(row["closure"]))
                    for n in row["closure"]:self.assertTrue(set(graph[n])<=set(row["closure"]))
                self.assertFalse(value["native_acceptance"]);self.assertEqual(value["inherited_replay_credit"],0)

    def test03_cycle_refused(self):
        modules,graph,weights=model();graph["P196.A"]=["P196.E"]
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test04_missing_dependency_refused(self):
        modules,graph,weights=model();graph["P196.A"]=["P196.Missing"]
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test05_duplicate_dependency_refused(self):
        modules,graph,weights=model();graph["P196.B"]=["P196.A","P196.A"]
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test06_boolean_weight_refused(self):
        modules,graph,weights=model();weights["P196.A"]=True
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test07_negative_weight_refused(self):
        modules,graph,weights=model();weights["P196.A"]=-1
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test08_incomplete_weight_domain_refused(self):
        modules,graph,weights=model();weights.pop("P196.A")
        with self.assertRaises(ValueError):G.balanced_plan(modules,graph,weights,8)

    def test09_mapping_order_is_irrelevant(self):
        modules,graph,weights=model()
        reverse_graph=dict(reversed(list(graph.items())));reverse_weights=dict(reversed(list(weights.items())))
        for count in (4,8,16,32):
            self.assertEqual(C.encoded(G.balanced_plan(modules,graph,weights,count)),
                             C.encoded(G.balanced_plan(modules,reverse_graph,reverse_weights,count)))

    def test10_complete_transitive_closure(self):
        modules,graph,weights=model()
        value=G.balanced_plan(modules,graph,weights,8)
        row=next(r for r in value["partitions"] if "P196.E" in r["targets"])
        self.assertEqual(row["closure"],["P196.A","P196.B","P196.C","P196.D","P196.E"])
        self.assertEqual(row["closed_source_bytes"],15)

    def test11_zero_weight_tie_rule_literal(self):
        modules,graph,weights=model();graph={n:[] for n in graph};weights={n:0 for n in weights}
        value=G.balanced_plan(modules,graph,weights,4)
        self.assertEqual(value["partitions"][0]["targets"],["P196.A","P196.E"])
        self.assertEqual(value["partitions"][1]["targets"],["P196.B","P196.F"])
        self.assertEqual(C.encoded(value),C.encoded(G.P.plan(modules,graph,weights)))

    def test12_unselected_partition_count_refused(self):
        with self.assertRaises(ValueError):G.balanced_plan(*model(),2)

    def test13_boolean_partition_count_refused(self):
        with self.assertRaises(ValueError):G.balanced_plan(*model(),True)

    def test14_complete_single_module_masks(self):
        modules,graph,weights=model();names,masks,depths,order,reverse=G.dependency_masks(modules,graph,weights)
        self.assertEqual(masks["P196.D"],15);self.assertEqual(masks["P196.E"],31)
        self.assertEqual(masks["P196.F"],32)
        self.assertEqual(G.mask_weight(masks["P196.E"],names,weights),15)
        for n in modules:
            expected={n};pending=[n]
            while pending:
                for dep in graph[pending.pop()]:
                    if dep not in expected:expected.add(dep);pending.append(dep)
            self.assertEqual({name for i,name in enumerate(names) if masks[n]&(1<<i)},expected)

    def test15_topological_depth_and_reverse_domain(self):
        modules,graph,weights=model();names,masks,depths,order,reverse=G.dependency_masks(modules,graph,weights)
        self.assertEqual(depths["P196.E"],4);self.assertEqual(depths["P196.F"],1)
        self.assertEqual(reverse["P196.A"],["P196.B","P196.C"])
        positions={n:i for i,n in enumerate(order)}
        for n,deps in graph.items():
            for dep in deps:self.assertLess(positions[dep],positions[n])

    def test16_shared_dependency_work_is_counted(self):
        modules,graph,weights=model();value=G.balanced_plan(modules,graph,weights,4)
        result=G.partition_metrics(value,modules,weights)
        self.assertEqual(result["scheduled_module_memberships"],13)
        self.assertEqual(result["duplicate_module_memberships"],7)
        self.assertEqual(result["scheduled_source_bytes"],37)
        self.assertEqual(result["duplicate_source_bytes"],16)
        self.assertEqual(result["largest_closed_modules"],5)
        self.assertEqual(sum(result["multiplicity_histogram"].values()),6)
        self.assertEqual(sum(result["module_multiplicity"].values()),13)
        self.assertIsNone(result["wall_seconds_prediction"]);self.assertFalse(result["native_acceptance"])

    def test17_changed_dependents_are_complete(self):
        graph=model()[1]
        self.assertEqual(G.changed_dependents(graph,["P196.A"]),
                         ["P196.A","P196.B","P196.C","P196.D","P196.E"])
        self.assertEqual(G.changed_dependents(graph,["P196.F"]),["P196.F"])
        with self.assertRaises(ValueError):G.changed_dependents(graph,["P196.Missing"])

    def test18_exact_original_weight_inverse(self):
        selection,files,weights=repair_model();before=copy.deepcopy((selection,files,weights))
        old,changed=G.original_weights(selection,files,weights,1)
        self.assertEqual(old["P196.A"],5);self.assertEqual(weights["P196.A"],1)
        self.assertEqual(changed,["P196.A"]);self.assertEqual((selection,files,weights),before)
        for n in weights:
            if n!="P196.A":self.assertEqual(old[n],weights[n])

    def test19_current_afterimage_mismatch_refused(self):
        selection,files,weights=repair_model();files=copy.deepcopy(files)
        files["lean/P196/A.lean"]["identity"]["git_blob"]="b"*40
        with self.assertRaises(ValueError):G.original_weights(selection,files,weights,1)

    def test20_duplicate_repair_path_refused(self):
        selection,files,weights=repair_model();selection["files"].append(copy.deepcopy(selection["files"][0]))
        with self.assertRaises(ValueError):G.original_weights(selection,files,weights,2)

    def test21_boolean_original_byte_size_refused(self):
        selection,files,weights=repair_model();selection["files"][0]["before"]["bytes"]=True
        with self.assertRaises(ValueError):G.original_weights(selection,files,weights,1)

    def test22_complete_typed_tree_stream(self):
        raw=tree_row("lean/P196/A.lean")+tree_row("tools/lean_source.py",size="0")
        rows=G.parse_tree(raw)
        self.assertEqual(set(rows),{"lean/P196/A.lean","tools/lean_source.py"})
        self.assertEqual(rows["lean/P196/A.lean"],{"mode":"100644","git_blob":"a"*40,"bytes":1})
        with self.assertRaises(ValueError):G.parse_tree(raw[:-1])

    def test23_wrong_domain_duplicate_or_mode_refused(self):
        for raw in (tree_row("../lean/P196/A.lean"),tree_row("tools/verify.py"),
                    tree_row("lean/P196/A.lean",mode="120000"),
                    tree_row("lean/P196/A.lean")+tree_row("lean/P196/A.lean")):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):G.parse_tree(raw)

    def test24_complete_bounded_evidence_and_symlink_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/"body").write_bytes(b"12345")
            result=G.evidence_census(root)
            self.assertEqual(result["files"],{"body":C.pin(b"12345")})
            self.assertEqual(result["total_bytes"],5);self.assertFalse(result["native_acceptance"])
            expected=G.write_evidence(root,"owned.json",{"value":"owned"},initial=True)
            self.assertEqual(expected,C.file_pin(root/"owned.json"))
            with mock.patch.object(G,"OUTPUT_FILE_CAP",4):
                with self.assertRaises(ValueError):G.write_evidence(root,"overflow.json",{"long":"value"},initial=True)
            self.assertFalse((root/"overflow.json").exists())
            (root/"owned.json").unlink()
            record={"status":"FAILED_OR_INCOMPLETE"};config={"snapshot":{"fixture":True},"preserved_future_requirements":{"fixture":True}}
            G.write_evidence(root,"execution.json",record,initial=True)
            G.write_evidence(root,"probe-error.json",{"type":"OwnedError","message":"complete exact owned failure"},initial=True)
            summary=G.diagnostic_summary(root,record,config)
            self.assertTrue(summary["diagnostics"]["probe-error.json"]["complete_details_in_stdout"])
            self.assertEqual(summary["diagnostics"]["probe-error.json"]["complete_value"]["message"],"complete exact owned failure")
            self.assertFalse(summary["native_acceptance"]);self.assertIsNone(summary["future_schedule_acceptance"])
            G.write_evidence(root,"probe-error.json",{"message":"x"*196608})
            summary=G.diagnostic_summary(root,record,config)
            self.assertFalse(summary["diagnostics"]["probe-error.json"]["complete_details_in_stdout"])
            self.assertNotIn("complete_value",summary["diagnostics"]["probe-error.json"])
            (root/"execution.json").unlink();(root/"probe-error.json").unlink()
            with mock.patch.object(G,"OUTPUT_FILE_CAP",4):
                with self.assertRaises(ValueError):G.evidence_census(root)
            (root/"alias").symlink_to(root/"body")
            with self.assertRaises(ValueError):G.evidence_census(root)

    def test25_complete_two_file_inverse(self):
        args=consolidation_model();frozen=copy.deepcopy(args)
        graph,weights,changed,inverse=G.consolidation_baseline(*args)
        self.assertEqual(args,frozen)
        self.assertEqual(changed,[G.CONSOLIDATION_MODULE])
        self.assertEqual(graph[G.CONSOLIDATION_MODULE],[])
        self.assertEqual(weights[G.CONSOLIDATION_MODULE],args[0]["operations"][0]["before"]["bytes"])
        self.assertEqual(inverse["baseline_lean_tree"],args[4]["lean_tree"])
        self.assertEqual(inverse["current_lean_tree"],args[5]["lean_tree"])
        self.assertEqual(G.native_lean_tree(inverse["files"]),args[4]["lean_tree"])
        self.assertEqual(set(inverse["files"]),set(args[1]))
        for path,row in args[1].items():
            if path not in (G.CONSOLIDATION_PATH,G.CONSOLIDATION_REGISTRY):
                self.assertEqual(inverse["files"][path],row)
        for module in args[2]:
            if module!=G.CONSOLIDATION_MODULE:
                self.assertEqual(graph[module],args[2][module]);self.assertEqual(weights[module],args[3][module])
        self.assertTrue(inverse["complete_selected_input_inverse"]);self.assertFalse(inverse["native_acceptance"])

    def test26_wrong_or_reordered_operation_domain_refused(self):
        for kind in ("missing","extra","reordered","rename","wrong_path"):
            args=consolidation_model();rows=args[0]["operations"]
            if kind=="missing":rows.pop()
            elif kind=="extra":rows.append(copy.deepcopy(rows[0]))
            elif kind=="reordered":rows.reverse()
            elif kind=="rename":rows[0]["operation"]="R"
            else:rows[1]["path"]="lean/registry.d/unselected.json"
            with self.subTest(kind=kind):
                with self.assertRaises(ValueError):G.consolidation_baseline(*args)

    def test27_strict_two_file_identity_types(self):
        for side in ("before","after"):
            for index in (0,1):
                for key,value in (("bytes",True),("bytes",1.0),("sha256",int("1"*64)),
                                  ("git_blob",int("1"*40)),("bytes",-1)):
                    args=consolidation_model();args[0]["operations"][index][side][key]=value
                    with self.subTest(side=side,index=index,key=key,value=value):
                        with self.assertRaises(ValueError):G.consolidation_baseline(*args)

    def test28_whole_current_afterimages_are_required(self):
        for path in (G.CONSOLIDATION_PATH,G.CONSOLIDATION_REGISTRY,G.CANONICAL_PATH):
            for field in ("git_blob","mode"):
                args=consolidation_model()
                if field=="mode":args[1][path]["mode"]="100755"
                else:args[1][path]["identity"]["git_blob"]="f"*40
                with self.subTest(path=path,field=field):
                    with self.assertRaises(ValueError):G.consolidation_baseline(*args)

    def test29_exact_edge_and_canonical_selection(self):
        for kind in ("missing_edge","canonical_cycle","old_edge","wrong_supplier","canonical_changed","old_weight"):
            args=consolidation_model();selection,files,graph,weights,baseline,current=args
            if kind=="missing_edge":graph[G.CONSOLIDATION_MODULE]=[]
            elif kind=="canonical_cycle":graph[G.CANONICAL_MODULE]=[G.CONSOLIDATION_MODULE]
            elif kind=="old_edge":selection["semantic_graph_delta"]["before_P196_imports"]=[G.CANONICAL_MODULE]
            elif kind=="wrong_supplier":selection["semantic_graph_delta"]["after_P196_imports"]=["P196.Other"]
            elif kind=="canonical_changed":selection["canonical_implementation"]["changed"]=True
            else:selection["semantic_graph_delta"]["old_source_bytes"]=True
            with self.subTest(kind=kind):
                with self.assertRaises(ValueError):G.consolidation_baseline(*args)

    def test30_complete_tree_inverse_refuses_unselected_change(self):
        for kind in ("baseline","current","extra_leaf","registry_before","baseline_identity"):
            args=consolidation_model()
            if kind=="baseline":args[4]["lean_tree"]="0"*40
            elif kind=="current":args[5]["lean_tree"]="0"*40
            elif kind=="extra_leaf":
                args[1]["lean/P196/Extra.lean"]={"mode":"100644","identity":C.pin(b"unselected\n")}
            elif kind=="registry_before":args[0]["operations"][1]["before"]["git_blob"]="0"*40
            else:args[4]["commit"]=int("1"*40)
            with self.subTest(kind=kind):
                with self.assertRaises(ValueError):G.consolidation_baseline(*args)

    def test31_native_tree_byte_order_and_path_collisions(self):
        files={"lean/a.b":{"mode":"100644","identity":C.pin(b"x")},
               "lean/a/z":{"mode":"100644","identity":C.pin(b"y")},
               "lean/z":{"mode":"100644","identity":C.pin(b"z")},
               "tools/lean_source.py":{"mode":"100644","identity":C.pin(b"unused")}}
        self.assertEqual(G.native_lean_tree(files),"e5306b72b6bb595362e0b75b62edc24f71ccc116")
        self.assertEqual(G.native_lean_tree(dict(reversed(list(files.items())))),"e5306b72b6bb595362e0b75b62edc24f71ccc116")
        for name in ("lean/a","lean/a/../bad","tools/unselected.py"):
            changed=copy.deepcopy(files);changed[name]={"mode":"100644","identity":C.pin(b"bad")}
            with self.subTest(name=name):
                with self.assertRaises(ValueError):G.native_lean_tree(changed)

    def test32_literal_shared_plan_covers_current_modules_once(self):
        args=consolidation_model();graph=args[2];weights=args[3];modules=set(graph)
        current=G.P.plan(modules,graph,weights);shared=G.S.plan(modules,graph,weights)
        self.assertEqual(shared["literal_four_plan"],C.pin(C.encoded(current)))
        self.assertEqual(shared["common_batches"],32);self.assertEqual(len(shared["parts"]),36)
        self.assertEqual(shared["scheduled_compilation_memberships"],len(modules))
        self.assertEqual(shared["duplicated_compilation_memberships"],0)
        owned=[name for row in shared["parts"] for name in row["targets"]]
        self.assertEqual(len(owned),len(set(owned)));self.assertEqual(set(owned),modules)
        for row in shared["parts"]:
            prior=set().union(*(set(shared["parts"][i]["targets"]) for i in row["predecessors"]))
            local=set(row["targets"])
            for module in local:self.assertTrue(set(graph[module])<=prior|local)
        self.assertFalse(shared["native_acceptance"]);self.assertEqual(shared["inherited_replay_credit"],0)


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    names=unittest.defaultTestLoader.getTestCaseNames(GraphProbeTests)
    if len(names)!=32:raise ValueError("Exact32 graph fixture methods")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(GraphProbeTests)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":"p196.public-graph-probe.owned-fixtures.v1",
            "status":"PASSED" if result.wasSuccessful() else "FAILED",
            "ran":result.testsRun,"expected":32,"methods":names,
            "failures":[{"case":str(case),"traceback":text} for case,text in result.failures],
            "errors":[{"case":str(case),"traceback":text} for case,text in result.errors],
            "skipped":[{"case":str(case),"reason":text} for case,text in result.skipped],
            "native_executed":False}
    C.atomic(Path(args.out),record,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun==32 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
