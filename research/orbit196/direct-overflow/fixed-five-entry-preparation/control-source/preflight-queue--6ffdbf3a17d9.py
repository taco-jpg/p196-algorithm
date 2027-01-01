#!/usr/bin/env python3
"""Eighteen pure fixed-queue regressions. No artifact, Lean, checker, or provider execution."""
import argparse
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
import unittest.mock
import sys

parser=argparse.ArgumentParser()
parser.add_argument("--policy",required=True)
parser.add_argument("--runner",required=True)
parser.add_argument("--authority",required=True)
parser.add_argument("--finalizer",required=True)
parser.add_argument("--original-finalizer",required=True)
parser.add_argument("--donor",required=True)
parser.add_argument("--selection",required=True)
parser.add_argument("--controller",required=True)
parser.add_argument("--plan",required=True)
parser.add_argument("--original-envelope",required=True)
args=parser.parse_args()
def imported(name,path):
    s=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
    return m
P=imported("fixed_queue_policy_under_test",args.policy)
R=imported("fixed_queue_runner_under_test",args.runner)
REAL=json.loads(Path(args.selection).read_text())
HOSTED=json.loads(Path(args.plan).read_text())
HOST=imported("fixed_queue_hosted_under_test",args.controller)
ORIGINAL=HOST.load_original(args.original_envelope)
PIN={"bytes":1,"sha256":"a"*64,"git_blob":"b"*40}
def fixture():
    """Synthetic policy-only fixture; never substituted into a real activation."""
    rows=[{"source":dict(PIN,git_blob=s),"module":m,"events":list(e),"queue_dependencies":list(d),
           "full":dict(PIN),"imported":dict(PIN),"source_plan":dict(PIN),"source_peer":dict(PIN)}
          for s,m,e,d in P.FIXED]
    return {"schema":"p196.root972.fixed-five-source-queue.v1","status":"ROOT_FROZEN_FIXED_FIVE_QUEUE",
        "execution_authorized":True,"targets":rows,"initial_original_provider_count":83,
        "initial_local_sources":list(P.INITIAL_LOCAL_SOURCES),"initial_provider_count":88,
        "trace_scope":"CONSUMPTION_ONLY_NOT_A_PROVIDER","missing_inputs":[],
        "initial_local_providers":[{"source":dict(PIN,git_blob=s),"object":dict(PIN),
             "status":"ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED",
             "evidence":{k:dict(PIN) for k in ("report","consumption","completion","ready","publication_manifest")}}
             for s in P.INITIAL_LOCAL_SOURCES],
        "limits":{"per_stage_wall_seconds":600,"per_stage_cpu_seconds":600,
             "per_stage_memory_bytes":8589934592,"cpu_count":1,"per_source_seconds":750,
             "per_source_final_reserve_seconds":30,"queue_seconds":3900,
             "queue_final_reserve_seconds":150,"max_native_processes":20,
             "provider_builds":0,"provider_replays":0,"automatic_source_retry":False}}
def accepted(states,source):
    P.record_entered(states,source,PIN)
    P.record_terminal(states,source,PIN,True,4)
def complete_fixture():
    source,module,_,_=P.FIXED[0]
    report={"status":"PASS_LOCAL_ALL_FOUR_GATES","target_order":[module],"accepted_modules":[module],
        "stages":[{"kind":k,"status":"PASS","role":"leaf","returncode":0} for k in P.STAGES],
        "final_input_integrity_errors":[],"local_final_integrity_errors":[],
        "accepted_provider_stage_reruns_started":0,"accepted_source_recompilations_started":0,
        "accepted_provider_replays_started":0}
    completion={"source":source,"module":module,"status":"PASS_LOCAL_ALL_FOUR_GATES","accepted":True,
        "actual_stages":4,"started_stages":4,"not_run_stages":[],"provider_executions":0}
    return report,completion,source,module

def queued_original_fixture(module):
    root=Path(args.selection).parent.parent
    config=json.loads((root/"CONFIG.local.json").read_text())
    descriptor=config["local_verified_providers"][module]
    plan=json.loads((root/config["provider_plan"]["path"]).read_text())
    raw={role:(root/item["path"]).read_bytes() for role,item in descriptor["files"].items()}
    base={"runtime_records":json.loads(raw["queue_ready"])["runtime_records"]}
    return descriptor,plan,base,raw

class FixedQueueRegressions(unittest.TestCase):
    def test_01_exact_real_five_source_tuple_and_events(self):
        P.validate_selection(REAL)
        self.assertEqual([r["source"]["git_blob"] for r in REAL["targets"]],[r[0] for r in P.FIXED])
        self.assertEqual([r["events"] for r in REAL["targets"]],[[1,0,2,1],[1,0,2,1],[3,0,6,3],[3,0,6,3],[3,0,6,3]])
        self.assertEqual(sum(r["events"][0] for r in REAL["targets"]),11)
        HOST.validate_plan(HOSTED,ORIGINAL)
        for malformed in (None, {}, "not-a-pin"):
            broken=copy.deepcopy(HOSTED)
            broken["fresh"]["independent_adapter_peer"]=malformed
            with self.assertRaises(RuntimeError):HOST.validate_plan(broken,ORIGINAL)
        self.assertEqual(HOSTED["sources"],[r[0] for r in P.FIXED])
        # Exercise all six exact historical peer encodings, including the hash-only completion.
        fields={k:{"pin":dict(PIN)} for k in ("source","audit","imported_axiom","plan")}
        selected={k:dict(PIN) for k in ("source","full","imported","plan")}
        forms=("SELECTED_PIN_REPORT","TOP_LEVEL_PINS_REVIEW_PACKET","TOP_LEVEL_PINS_FAILED_PACKET",
               "SELECTED_FAILURES_PACKET","TOP_LEVEL_PINS_FAILURES_PACKET","SELECTED_GIT_IDS_FAILED_PACKET")
        for form in forms:
            row={"source_peer_format":form,"source_peer_schema":"fixture.only","source_peer_status":"CLOSED"}
            peer={"schema":"fixture.only","status":"CLOSED"}
            if form=="SELECTED_PIN_REPORT":peer.update(failed=0,selected=selected)
            elif form=="TOP_LEVEL_PINS_REVIEW_PACKET":peer.update(review={"failures":0},**selected)
            elif form=="TOP_LEVEL_PINS_FAILED_PACKET":peer.update(failed=0,**selected)
            elif form=="SELECTED_FAILURES_PACKET":peer.update(failures=0,selected=selected)
            elif form=="TOP_LEVEL_PINS_FAILURES_PACKET":peer.update(failures=0,**selected)
            else:peer.update(failed=0,**{"selected_"+k:PIN["git_blob"] for k in selected})
            R.source_peer_binding(peer,row,fields)
            bad=copy.deepcopy(peer)
            if form in ("SELECTED_PIN_REPORT","SELECTED_FAILURES_PACKET"):
                bad["selected"]["source"]["git_blob"]="c"*40
            elif form=="SELECTED_GIT_IDS_FAILED_PACKET":bad["selected_source"]="c"*40
            else:bad["source"]["git_blob"]="c"*40
            with self.assertRaises(R.QueueError):R.source_peer_binding(bad,row,fields)
            bad=copy.deepcopy(peer)
            if form=="TOP_LEVEL_PINS_REVIEW_PACKET":bad["review"]["failures"]=1
            elif form in ("SELECTED_FAILURES_PACKET","TOP_LEVEL_PINS_FAILURES_PACKET"):bad["failures"]=1
            else:bad["failed"]=1
            with self.assertRaises(R.QueueError):R.source_peer_binding(bad,row,fields)

    def test_02_order_duplicate_and_unknown_source_rejected(self):
        for change in (
            lambda p:p["targets"].reverse(),
            lambda p:p["targets"].pop(),
            lambda p:p["targets"][1].update(source=dict(p["targets"][0]["source"])),
            lambda p:p["targets"][0]["source"].update(git_blob="c"*40)):
            q=fixture();change(q)
            with self.assertRaises(P.PolicyError):P.validate_selection(q)

    def test_03_query_or_dependency_change_rejected(self):
        for change in (
            lambda p:p["targets"][0].update(events=[1,0,1,1]),
            lambda p:p["targets"][1].update(queue_dependencies=[P.FIXED[0][0]]),
            lambda p:p["targets"][2].update(queue_dependencies=[P.FIXED[1][0]]),
            lambda p:p.update(trace_scope="PROVIDER")):
            q=fixture();change(q)
            with self.assertRaises(P.PolicyError):P.validate_selection(q)

    def test_04_budget_limits_and_provider_replay_rejected(self):
        for key,value in (("per_stage_wall_seconds",601),("per_stage_memory_bytes",17179869184),
                          ("cpu_count",2),("provider_replays",1),("provider_builds",1),
                          ("automatic_source_retry",True),("queue_seconds",3901)):
            q=fixture();q["limits"][key]=value
            with self.assertRaises(P.PolicyError):P.validate_selection(q)

    def test_05_disabled_or_pending_provider_cannot_run(self):
        self.assertEqual(len(P.require_selected(fixture())),5)
        for change in (
            lambda p:p.update(status="DISABLED"),
            lambda p:p.update(execution_authorized=False),
            lambda p:p.update(missing_inputs=["clock9187_object"]),
            lambda p:p["initial_local_providers"][-1].update(status="ACTUAL_PASS_RAW_CUSTODY_PENDING"),
            lambda p:p["initial_local_providers"][-1].update(object=None),
            lambda p:p["initial_local_providers"][-1]["evidence"].update(publication_manifest=None)):
            q=fixture();change(q)
            with self.assertRaises((P.PolicyError,TypeError)):P.require_selected(q)

    def test_06_durable_entry_precedes_any_accepted_terminal(self):
        states=P.initial_state(fixture());s=P.FIXED[0][0]
        with self.assertRaises(P.PolicyError):P.record_terminal(states,s,PIN,True,4)
        with self.assertRaises(P.PolicyError):P.record_entered(states,s,None)
        P.record_entered(states,s,PIN)
        self.assertEqual(states[s]["status"],"ENTERED")
        self.assertEqual(states[s]["consumption"],PIN)

    def test_07_failure_of_first_leaf_does_not_block_independent_leaves(self):
        states=P.initial_state(fixture());s=P.FIXED[0][0]
        P.record_entered(states,s,PIN);P.record_terminal(states,s,PIN,False,1)
        for row in P.FIXED[1:]:
            self.assertEqual(P.decide(row[0],states,3000),("ENTER_ONCE",[]))

    def test_08_original_dependency_skip_regression_retained(self):
        # Preserve the earlier queue's dependency failure path as an isolated policy fixture.
        real=P.FIXED
        synthetic=list(real)
        dep=real[1][0];last=real[2][0]
        synthetic[2]=(real[2][0],real[2][1],real[2][2],(dep,))
        with unittest.mock.patch.object(P,"FIXED",tuple(synthetic)):
            states=P.initial_state(fixture())
            P.record_entered(states,dep,PIN);P.record_terminal(states,dep,PIN,False,2)
            accepted(states,real[0][0])
            status,blocked=P.decide(last,states,2000)
            self.assertEqual((status,blocked),("SKIPPED_DEPENDENCY",[dep]))
            P.record_skip(states,last,status,blocked)
            self.assertIsNone(states[last]["consumption"])
            self.assertEqual(states[last]["native_processes"],0)
        self.assertEqual(P.FIXED,real)

    def test_09_original_dependency_success_and_real_zero_dependencies(self):
        real=P.FIXED
        synthetic=list(real);dep=real[1][0];last=real[2][0]
        synthetic[2]=(real[2][0],real[2][1],real[2][2],(dep,))
        with unittest.mock.patch.object(P,"FIXED",tuple(synthetic)):
            states=P.initial_state(fixture());accepted(states,dep)
            self.assertEqual(P.decide(last,states,2000),("ENTER_ONCE",[]))
        self.assertEqual(P.FIXED,real)
        self.assertEqual([r["queue_dependencies"] for r in REAL["targets"]],[[],[],[],[],[]])
        # Every actual target remains independently eligible after any other target fails.
        for failed in (r[0] for r in real):
            states=P.initial_state(fixture())
            P.record_entered(states,failed,PIN);P.record_terminal(states,failed,PIN,False,1)
            for source,_,_,deps in real:
                self.assertEqual(deps,())
                if source!=failed:
                    self.assertEqual(P.decide(source,states,3000),("ENTER_ONCE",[]))

    def test_10_no_retry_after_entry_failure_success_or_skip(self):
        for status in ("failed","accepted","skipped"):
            states=P.initial_state(fixture());s=P.FIXED[0][0]
            if status=="skipped":P.record_skip(states,s,"SKIPPED_QUEUE_BUDGET",[])
            else:
                P.record_entered(states,s,PIN)
                P.record_terminal(states,s,PIN,status=="accepted",4 if status=="accepted" else 0)
            with self.assertRaises(P.PolicyError):P.decide(s,states,3900)
            with self.assertRaises(P.PolicyError):P.record_entered(states,s,PIN)

    def test_11_queue_finalization_reserve_is_preserved(self):
        states=P.initial_state(fixture());s=P.FIXED[0][0]
        self.assertEqual(P.decide(s,states,900),("ENTER_ONCE",[]))
        self.assertEqual(P.decide(s,states,899.999),("SKIPPED_QUEUE_BUDGET",[]))
        self.assertEqual(P.decide(s,states,3900,True),("SKIPPED_QUEUE_ABORT",[]))

    def test_12_acceptance_requires_exactly_four_native_processes(self):
        for n in (0,1,2,3,5):
            states=P.initial_state(fixture());s=P.FIXED[0][0];P.record_entered(states,s,PIN)
            with self.assertRaises(P.PolicyError):P.record_terminal(states,s,PIN,True,n)
        states=P.initial_state(fixture());s=P.FIXED[0][0];accepted(states,s)
        self.assertEqual(states[s]["native_processes"],4)

    def test_13_all_original_gates_and_integrity_bind_promotion(self):
        report,done,source,module=complete_fixture()
        self.assertTrue(P.verify_completed_gate_rows(report,done,source,module))
        for change in (
            lambda r,d:r["stages"].reverse(),
            lambda r,d:r["stages"][2].update(status="FAIL"),
            lambda r,d:r["stages"][1].update(returncode=1),
            lambda r,d:r.update(final_input_integrity_errors=["changed"]),
            lambda r,d:r.update(local_final_integrity_errors=["changed"]),
            lambda r,d:r.update(accepted_provider_replays_started=1),
            lambda r,d:d.update(started_stages=3),
            lambda r,d:d.update(accepted=False)):
            r,d=copy.deepcopy(report),copy.deepcopy(done);change(r,d)
            with self.assertRaises(P.PolicyError):P.verify_completed_gate_rows(r,d,source,module)

    def test_14_code_is_parseable_and_donor_identity_is_exact(self):
        for path in (args.policy,args.runner,args.authority,args.finalizer,args.controller):
            compile(Path(path).read_bytes(),path,"exec")
        self.assertEqual(R.pin(Path(args.donor).read_bytes()),R.DONOR_PIN)
        nodes=ast.parse(Path(args.donor).read_text()).body
        classes=[n for n in nodes if isinstance(n,ast.ClassDef) and n.name=="LocalRun"]
        self.assertEqual(len(classes),1)
        methods={n.name for n in classes[0].body if isinstance(n,ast.FunctionDef)}
        self.assertTrue({"execute","finalize","check_lease","save","__init__"}<=methods)

    def test_15_exact_loader_rejects_changed_code_before_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/"pure_fixture.py"
            raw=b"VALUE = 7\n";path.write_bytes(raw)
            good=R.pin(raw)
            self.assertEqual(R.import_exact("pure_good",path,good).VALUE,7)
            path.write_bytes(b"raise RuntimeError('must not execute')\n")
            with self.assertRaisesRegex(R.QueueError,"identity differs"):
                R.import_exact("pure_bad",path,good)

    def test_16_finalizer_preserves_every_old_integrity_operation(self):
        old=Path(args.original_finalizer).read_text()
        new=Path(args.finalizer).read_text()
        a=old[old.index("def finalize_three"):]
        b=new[new.index("def finalize_three"):]
        self.assertEqual(a.replace('len(self.report["restored_accepted_objects"]) == 85',
            'len(self.report["restored_accepted_objects"]) == self.ready["provider_count"]'),b)
        self.assertEqual(a.count('len(self.report["restored_accepted_objects"]) == 85'),1)
        self.assertIn("return len(admitted) == 1",b)

    def test_17_three_actual_original_queued_results_validate_without_execution(self):
        donor=imported("queue3_original_donor_validation_only",args.donor)
        with unittest.mock.patch.object(R,"D",donor),unittest.mock.patch.object(R,"POLICY",P):
            for module in ("P196.Direct196Overflow.COneOnePairedNine",
                           "P196.Direct196Overflow.COneAOneFiveParentFinite",
                           "P196.Direct196Overflow.COneAOneG42G47EighthLower"):
                descriptor,plan,base,raw=queued_original_fixture(module)
                result=R.verify_queue_provider(descriptor,plan,base,raw,module)
                self.assertEqual(result["source_git_blob"],descriptor["source"]["git_blob"])
                self.assertEqual(result["object_git_blob"],descriptor["object"]["git_blob"])
                self.assertFalse(result["provider_compilation_or_replay"])

    def test_18_queued_provider_rejects_pending_custody_changed_bytes_and_wrong_authority(self):
        donor=imported("queue3_original_donor_negative_only",args.donor)
        with unittest.mock.patch.object(R,"D",donor),unittest.mock.patch.object(R,"POLICY",P):
            for module in ("P196.Direct196Overflow.COneOnePairedNine",
                           "P196.Direct196Overflow.COneAOneFiveParentFinite",
                           "P196.Direct196Overflow.COneAOneG42G47EighthLower"):
                descriptor,plan,base,raw=queued_original_fixture(module)
                broken=copy.deepcopy(descriptor);broken["status"]="RAW_CUSTODY_PENDING"
                with self.assertRaises(R.QueueError):R.verify_queue_provider(broken,plan,base,raw,module)
                for role in ("report","accepted_object","source_consumption"):
                    changed=dict(raw);changed[role]=raw[role]+b"\n"
                    with self.assertRaises(R.QueueError):R.verify_queue_provider(descriptor,plan,base,changed,module)
                changed_plan=copy.deepcopy(plan)
                changed_plan["providers"][module]["object"]["git_blob"]="c"*40
                with self.assertRaises(R.QueueError):R.verify_queue_provider(descriptor,changed_plan,base,raw,module)
                changed_base=copy.deepcopy(base);changed_base["runtime_records"]=[]
                with self.assertRaises(R.QueueError):R.verify_queue_provider(descriptor,plan,changed_base,raw,module)

if __name__=="__main__":
    unittest.main(argv=[sys.argv[0]],verbosity=2)
