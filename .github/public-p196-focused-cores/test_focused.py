#!/usr/bin/env python3
"""Offline boundary cases for the focused strict compiler caller; no Lean calls."""
from pathlib import Path
import argparse
import copy
import importlib.util
import json
import sys
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("focused_cores",HERE/"run.py")
F = importlib.util.module_from_spec(spec)
spec.loader.exec_module(F)
C = F.C
NAMES = ["test_01_exact_closure","test_02_missing_dependency","test_03_cycle",
         "test_04_source_and_edge_binding","test_05_compiled_domain",
         "test_06_source_identity_and_limits","test_07_complete_command","test_08_target_axioms"]

def fixture():
    modules = ["P196.A","P196.B"]
    graph = {"P196.A":[],"P196.B":["P196.A"]}
    files = {"lean/P196/A.lean":{"mode":"100644","identity":C.pin(b"source A")},
             "lean/P196/B.lean":{"mode":"100644","identity":C.pin(b"source B")}}
    sources = {m:{"path":"lean/"+m.replace(".","/")+".lean",
                  "identity":files["lean/"+m.replace(".","/")+".lean"]["identity"]} for m in modules}
    projection = {"target":"P196.B","modules":modules,"closure_count":2,"graph":copy.deepcopy(graph),
                  "sources":sources,"raw_source_bytes":16}
    context = C.pin(b"current context")
    native = C.pin(b"current native")
    calls = []
    for module in modules:
        identity = sources[module]["identity"]
        calls.append({"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
                      "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},
                      "metadata":{"kind":"lean","context":context,"native":native,
                                  "compilation_module":module,"compilation_source_before":identity,
                                  "compilation_source_after":identity,"per_module_wall_seconds":1200,
                                  "per_module_address_space":8589934592}})
    return {"graph":graph,"files":files},projection,calls,context,native

class FocusedCases(unittest.TestCase):
    def test_01_exact_closure(self):
        state, projection, _, _, _ = fixture()
        state["graph"]["P196.Unrelated"] = []
        self.assertEqual(F.closed_modules(state["graph"],"P196.B"),["P196.A","P196.B"])
        self.assertEqual(F.verify_projection(state,projection),["P196.A","P196.B"])

    def test_02_missing_dependency(self):
        for graph in ({"P196.B":["P196.Missing"]},{"P196.B":None},{"P196.B":["P196.A","P196.A"],"P196.A":[]}):
            with self.subTest(graph=graph), self.assertRaises(ValueError):
                F.closed_modules(graph,"P196.B")

    def test_03_cycle(self):
        for graph in ({"P196.B":["P196.B"]},{"P196.A":["P196.B"],"P196.B":["P196.A"]}):
            with self.subTest(graph=graph), self.assertRaises(ValueError):
                F.closed_modules(graph,"P196.B")

    def test_04_source_and_edge_binding(self):
        for fault in ("payload","edge","mode","path","bytes","omitted"):
            state, projection, _, _, _ = fixture()
            if fault == "payload":
                state["files"]["lean/P196/A.lean"]["identity"] = C.pin(b"other A")
            elif fault == "edge":
                projection["graph"]["P196.B"] = []
            elif fault == "mode":
                state["files"]["lean/P196/A.lean"]["mode"] = "100755"
            elif fault == "path":
                projection["sources"]["P196.A"]["path"] = "lean/P196/B.lean"
            elif fault == "bytes":
                projection["raw_source_bytes"] = 17
            else:
                projection["sources"].pop("P196.A")
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                F.verify_projection(state,projection)

    def test_05_compiled_domain(self):
        _, projection, calls, context, native = fixture()
        self.assertEqual(F.verify_compilation(calls,projection,context,native),["P196.A","P196.B"])
        for fault in ("duplicate","outside","missing","extra"):
            changed = copy.deepcopy(calls)
            if fault == "duplicate":
                changed[1] = copy.deepcopy(changed[0])
            elif fault == "outside":
                changed[1]["metadata"]["compilation_module"] = "P196.Outside"
            elif fault == "missing":
                changed.pop()
            else:
                changed.append(copy.deepcopy(changed[0]))
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                F.verify_compilation(changed,projection,context,native)

    def test_06_source_identity_and_limits(self):
        for field, value in (("compilation_source_before",C.pin(b"old source")),
                             ("compilation_source_after",C.pin(b"mutated source")),
                             ("context",C.pin(b"old context")),("native",C.pin(b"other binary")),
                             ("kind","checker"),("per_module_wall_seconds",1201),
                             ("per_module_address_space",8589934593)):
            _, projection, calls, context, native = fixture()
            calls[0]["metadata"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                F.verify_compilation(calls,projection,context,native)

    def test_07_complete_command(self):
        for field, value in (("status","FAILED"),("returncode",1),("returncode",False),
                             ("complete_streams",False),("overflow",True),
                             ("interrupted_signal",15),("cleanup",{"killed":[42],"remaining":{}})):
            _, projection, calls, context, native = fixture()
            calls[0][field] = value
            with self.subTest(field=field,value=value), self.assertRaises(ValueError):
                F.verify_compilation(calls,projection,context,native)

    def test_08_target_axioms(self):
        names = ["PaperBandBudgets."+x for x in
                 ("protected_step","protected_core","protected_core_length","iter_width","ordinary_protected_core")]
        lines = ["info: ././P196/DigitCarry/RunDynamics/BandBudgets/Cores.lean:%d:0: '%s' depends on axioms: [propext, Quot.sound]" %
                 (157+i,name) for i,name in enumerate(names)]
        raw = ("\n".join(lines)+"\n").encode()
        self.assertEqual(set(F.target_axioms(raw,names)),set(names))
        for changed in (("\n".join(lines[:-1])+"\n").encode(),raw+lines[0].encode()+b"\n",
                        raw.replace(b"propext, Quot.sound",b"sorryAx"),
                        raw.replace(b"depends on axioms:",b"warning: depends on axioms:")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                F.target_axioms(changed,names)

class Result(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.started_names = []
        self.passed_names = []
    def startTest(self,test):
        self.started_names.append(test.id().rsplit(".",1)[1])
        super().startTest(test)
    def addSuccess(self,test):
        self.passed_names.append(test.id().rsplit(".",1)[1])
        super().addSuccess(test)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    actual = unittest.TestLoader().getTestCaseNames(FocusedCases)
    if actual != NAMES:
        raise ValueError("Exact eight focused case domain")
    suite = unittest.TestSuite(FocusedCases(name) for name in NAMES)
    result = unittest.TextTestRunner(stream=sys.stderr,verbosity=2,resultclass=Result).run(suite)
    report = {"schema":"p196.focused-cores.owned-cases.v1","status":"FAILED","ran":result.testsRun,
              "expected":NAMES,"started":result.started_names,"passed":result.passed_names,
              "errors":[[t.id(),s] for t,s in result.errors],"failures":[[t.id(),s] for t,s in result.failures],
              "skipped":[[t.id(),s] for t,s in result.skipped],
              "expected_failures":[[t.id(),s] for t,s in result.expectedFailures],
              "unexpected_successes":[t.id() for t in result.unexpectedSuccesses],
              "native_calls":0}
    passed = (result.testsRun == 8 and report["started"] == report["passed"] == NAMES
              and all(report[k] == [] for k in ("errors","failures","skipped","expected_failures","unexpected_successes")))
    if passed:
        report["status"] = "PASSED"
    C.need(len(C.encoded(report)) <= 1048576,"Complete bounded focused case report")
    C.atomic(Path(args.out),report,initial=True)
    return 0 if passed else 1

if __name__ == "__main__":
    raise SystemExit(main())
