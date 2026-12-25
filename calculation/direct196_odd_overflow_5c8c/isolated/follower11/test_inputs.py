#!/usr/bin/env python3
"""Synthetic tests for new scope and cross-context guards; no Lean/network/cache writes."""
import importlib.util, unittest
from pathlib import Path
spec = importlib.util.spec_from_file_location("follower11_prepare",Path(__file__).with_name("prepare.py"))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)

def scope_fixture():
    new = ["N"+str(i) for i in range(6)]
    context = ["C0","C1"]
    targets = {}
    for n in new:
        targets[n] = {"endpoints":[n+".a",n+".b"],"verification_role":"NEW_MATHEMATICAL_SOURCE"}
    for n,count in (("C0",3),("C1",2)):
        targets[n] = {"endpoints":[n+"."+str(i) for i in range(count)],
            "verification_role":"SOURCE_CONTEXT_REVALIDATION_NO_NEW_MATHEMATICAL_CREDIT"}
    history = ["H"+str(i) for i in range(159)]
    glob = ["G0","G1"]
    return {"targets":targets,"target_order":context+new,
        "new_mathematical_modules":new,"context_revalidation_modules":context,
        "required_history_modules":history,"required_global_modules":glob,
        "required_original_modules":history+glob}

def binding_fixture():
    name = "P196.Direct196Overflow.AZeroEarlierMiddle"
    row = {"source_sha256":"source","olean_sha256":"object","computed_kernel_key":"key",
        "imports":["P196.Foundations.LychrelDigitSums"],"source_matches_report":True,
        "selected_by_report":True,"current_gate_kernel_acceptance":True,
        "files":[{"path":"lean/P196/Direct196Overflow/AZeroEarlierMiddle.trace","sha256":"trace"}]}
    pin = {"source_sha256":"source","object_sha256":"object","trace_sha256":"trace",
        "kernel_key":"key","imports":row["imports"][:]}
    report = {"source_modules_sha256":{name:"source"},
        "phases":{"kernel_replay":{"accepted_module_keys":{name:"key"}}}}
    return name,row,{name:"key"},report,{"required_global_modules":[name],
        "global_reuse_bindings":{name:pin}}

def context_fixture():
    base = "P196.Foundations.LychrelDigitSums"
    carry = "P196.Direct196Overflow.AZeroRunCarry"
    roots = ["P196.Direct196Overflow.AZeroEarlierMiddle","P196.Direct196Overflow.AZeroEarlierSeven"]
    contexts = ["P196.Direct196Overflow.AZeroFollowerZero","P196.Direct196Overflow.FirstHitTwoTailFrontier"]
    def row(s="same",o="same-object",k="same-key",imports=None):
        return {"source_sha256":s,"olean_sha256":o,"computed_kernel_key":k,"imports":imports or []}
    history = {base:row(),carry:row("history-carry")}
    glob = {base:row(),carry:row("global-carry")}
    for n in roots:
        glob[n] = row(n,n+"-object",n+"-key",[base])
    for n in contexts:
        glob[n] = row(n)
    policy = {"required_history_modules":[base,carry],"required_global_modules":roots,
        "intentional_dependency_source_changes":{carry:{"global":"global-carry","history":"history-carry"}},
        "global_independent_closure":sorted(roots+[base]),"context_revalidation_modules":contexts,
        "targets":{n:{"source_sha256":n} for n in contexts}}
    return history,glob,policy

class ScopeTests(unittest.TestCase):
    def test_valid_scope(self):
        p.validate_scope(scope_fixture())
    def reject(self,modify):
        x=scope_fixture();modify(x)
        with self.assertRaises(ValueError):p.validate_scope(x)
    def test_duplicate_order(self):
        self.reject(lambda x:x["target_order"].__setitem__(7,x["target_order"][6]))
    def test_new_context_overlap(self):
        self.reject(lambda x:x["new_mathematical_modules"].__setitem__(0,"C0"))
    def test_missing_global_input(self):
        self.reject(lambda x:x["required_global_modules"].pop())
    def test_duplicate_history_input(self):
        self.reject(lambda x:x["required_history_modules"].__setitem__(158,"H0"))
    def test_missing_union_input(self):
        self.reject(lambda x:x["required_original_modules"].pop())
    def test_target_input_overlap(self):
        self.reject(lambda x:(x["required_history_modules"].__setitem__(0,"N0"),
                              x["required_original_modules"].__setitem__(0,"N0")))
    def test_wrong_context_role(self):
        self.reject(lambda x:x["targets"]["C0"].__setitem__("verification_role","NEW_MATHEMATICAL_SOURCE"))
    def test_missing_endpoint(self):
        self.reject(lambda x:x["targets"]["N0"]["endpoints"].pop())
    def test_duplicate_endpoint(self):
        self.reject(lambda x:x["targets"]["N0"]["endpoints"].__setitem__(1,"N0.a"))

class BindingTests(unittest.TestCase):
    def test_valid_original_binding(self):
        args=binding_fixture()
        self.assertEqual(p.global_acceptance_source(*args),p.GLOBAL_ORIGIN)
    def reject(self,modify):
        x=list(binding_fixture());modify(x)
        with self.assertRaises(ValueError):p.global_acceptance_source(*x)
    def test_missing_report_key(self):
        self.reject(lambda x:x[3]["phases"]["kernel_replay"]["accepted_module_keys"].clear())
    def test_source_mismatch(self):
        self.reject(lambda x:x[1].__setitem__("source_sha256","changed"))
    def test_object_mismatch(self):
        self.reject(lambda x:x[1].__setitem__("olean_sha256","changed"))
    def test_trace_mismatch(self):
        self.reject(lambda x:x[1]["files"][0].__setitem__("sha256","changed"))
    def test_key_mismatch(self):
        self.reject(lambda x:x[1].__setitem__("computed_kernel_key","changed"))
    def test_ledger_mismatch(self):
        self.reject(lambda x:x[2].__setitem__(x[0],"changed"))
    def test_not_selected(self):
        self.reject(lambda x:x[1].__setitem__("selected_by_report",False))
    def test_unaccepted_original(self):
        self.reject(lambda x:x[1].__setitem__("current_gate_kernel_acceptance",False))
    def test_import_mismatch(self):
        self.reject(lambda x:x[1].__setitem__("imports",[]))

class ContextTests(unittest.TestCase):
    def test_valid_independent_inputs(self):
        h,g,policy=context_fixture()
        r=p.global_context_compatibility(h,g,policy)
        self.assertEqual(len(r["independent_closure"]),3)
        self.assertFalse(r["context_revalidation_new_mathematical_credit"])
    def reject(self,modify):
        x=list(context_fixture());modify(x)
        with self.assertRaises(ValueError):p.global_context_compatibility(*x)
    def test_undeclared_source_change(self):
        self.reject(lambda x:x[2]["intentional_dependency_source_changes"].clear())
    def test_changed_shared_object(self):
        self.reject(lambda x:x[0]["P196.Foundations.LychrelDigitSums"].__setitem__("olean_sha256","changed"))
    def test_changed_shared_key(self):
        self.reject(lambda x:x[0]["P196.Foundations.LychrelDigitSums"].__setitem__("computed_kernel_key","changed"))
    def test_unaccepted_shared_input(self):
        self.reject(lambda x:x[2]["required_history_modules"].remove("P196.Foundations.LychrelDigitSums"))
    def test_changed_context_target_source(self):
        self.reject(lambda x:x[2]["targets"]["P196.Direct196Overflow.AZeroFollowerZero"].__setitem__("source_sha256","changed"))
    def test_wrong_independent_closure(self):
        self.reject(lambda x:x[2]["global_independent_closure"].pop())

if __name__=="__main__":
    unittest.main()
