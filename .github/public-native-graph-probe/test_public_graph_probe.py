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

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    names=unittest.defaultTestLoader.getTestCaseNames(GraphProbeTests)
    if len(names)!=24:raise ValueError("Exact24 graph fixture methods")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(GraphProbeTests)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":"p196.public-graph-probe.owned-fixtures.v1",
            "status":"PASSED" if result.wasSuccessful() else "FAILED",
            "ran":result.testsRun,"expected":24,"methods":names,
            "failures":[{"case":str(case),"traceback":text} for case,text in result.failures],
            "errors":[{"case":str(case),"traceback":text} for case,text in result.errors],
            "skipped":[{"case":str(case),"reason":text} for case,text in result.skipped],
            "native_executed":False}
    C.atomic(Path(args.out),record,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun==24 and not result.skipped else 1

if __name__=="__main__":
    raise SystemExit(main())
