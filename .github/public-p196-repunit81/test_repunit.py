#!/usr/bin/env python3
"""Forty bounded runner cases; no original repunit program executes here."""
from pathlib import Path
import argparse, base64, copy, hashlib, importlib.util, os, sys, tempfile, unittest
from unittest import mock
CORE_PIN = {"bytes":20856,"sha256":"42edf3b8e333841f20110166e18756480b054706d5e5a9565ebdb73f59a5ef76","git_blob":"098d0ee4ab0357585d45385692f9789773a890b9"}
HERE=Path(__file__).resolve().parent
raw=(HERE/"repunit_core.py").read_bytes()
observed={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
          "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
if observed!=CORE_PIN: raise ValueError("EXACT_TESTED_CORE")
spec=importlib.util.spec_from_file_location("repunit81_tested_core",HERE/"repunit_core.py")
K=importlib.util.module_from_spec(spec); spec.loader.exec_module(K); C=K.C
PLAN=K.strict((HERE/"PLAN.json").read_bytes()); PAYLOAD=K.strict((HERE/"PAYLOAD.json").read_bytes())
CFG=K.strict((HERE/"configuration.json").read_bytes())
def synthetic_root():
    return {"schema":"p196.repunit81.Root-input.v1","mode":"EXECUTE_81_LITERAL_PROGRAMS",
            "repository":CFG["repository"],"branch":K.BRANCH,"workflow":CFG["workflow_name"],"workflow_path":K.WORKFLOW,
            "run_number":1,"attempt":1,"ci_parent":"1"*40,"ci_tree":"2"*40,"ci_files":100,
            "source":CFG["source"],"configuration":K.CONFIG_PIN,"controls":K.pin(b"fixture-only"),
            "programs":81,"historical_receipts":9,"protected_files":90,"process":CFG["process"],
            "batch_wall_seconds":11700,"maximum_parallel_batches":2,"program_edits":0,
            "original_Actions_requests":0,"retries":0,"withdrawn_18_state_claim":"REMAINS_WITHDRAWN",
            "native_acceptance":False,"format_grant":False,"main_grant":False}
def synthetic_summaries():
    # Pure fixtures cannot authorize a production run or source selection.
    state={"root_pin":K.pin(b"fixture-root-not-a-grant"),"manifest_pin":K.pin(b"fixture-controls"),
           "config":CFG,"plan":PLAN,"payload":PAYLOAD}
    actual={"GITHUB_REPOSITORY":CFG["repository"],"GITHUB_REF":"refs/heads/"+K.BRANCH,"GITHUB_SHA":"3"*40,
            "GITHUB_RUN_ID":"1","GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1",
            "GITHUB_WORKFLOW_REF":CFG["repository"]+"/"+K.WORKFLOW+"@refs/heads/"+K.BRANCH}
    source=[{"path":r["path"],"mode":"100644","identity":r["identity"]} for r in PAYLOAD["files"]]
    bypath={r["path"]:r for r in PAYLOAD["files"]}; values=[]
    for batch in range(9):
        observer_path="/fixture/"+K.PACKAGE+"/observe_completion.cjs"; rows=[]
        for e in PLAN["programs"][batch*9:batch*9+9]:
            receipt=e["historical_receipt"]; stdout=bypath[receipt["path"]]["body"].encode() if receipt else b"fixture\n"
            streams={"stdout":{"path":"stdout.log",**K.pin(stdout)},"stderr":{"path":"stderr.log",**K.pin(b"")}}
            rows.append({"index":e["index"],"path":e["canonical_path"],"status":"PASS",
                "source_before":e["identity"],"source_after":e["identity"],"logical_argv":e["argv"],
                "effective_argv":K.argv(e,"/usr/bin/python3","/usr/bin/node",observer_path),
                "process":{"status":"PASSED","complete_streams":True,"returncode":0,"overflow":False,
                    "cleanup":{"killed":[],"remaining":{}},"interrupted_signal":None,
                    "receipt":K.pin(b"fixture-process"),"streams":streams},
                "comparison":None if not receipt else {"status":"EXACT_COMPLETE_JSON_VALUE_EQUAL",
                    "stdout":K.pin(stdout),"original":receipt["identity"]},
                "observer":CFG["observer"] if e["entrypoint"]==K.OBSERVER_ENTRY else None})
        values.append({"schema":"p196.repunit81.batch-result.v1","status":"PASSED_NINE_LITERAL_PROGRAMS",
            "batch":batch,"Root":state["root_pin"],"controls":state["manifest_pin"],"source":CFG["source"],
            "binding":{**actual,"GITHUB_JOB":"repunit81-b%02d"%batch},"indices":list(range(batch*9,batch*9+9)),
            "programs":rows,"before":source,"after":source,"observer_path":observer_path,
            "interpreters":{"python":{"path":"/usr/bin/python3"},"node":{"path":"/usr/bin/node"}},
            "tests":{"status":"PASS","tests":40,"failures":0,"errors":0,"skipped":0},
            "retries":0,"program_edits":0,"native_acceptance":False,"withdrawn_18_state_claim":"REMAINS_WITHDRAWN",
            "evidence":{"bytes":1000,"files":1,"index":K.pin(b"fixture-index")}})
    return state,actual,values
class Cases(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.root=Path(self.tmp.name).resolve()
        (self.root/"home").mkdir(); (self.root/"tmp").mkdir()
        self.env=K.environment(self.root/"home",self.root/"tmp"); self.python=Path(sys.executable).resolve()
    def tearDown(self):
        cleanup=C.cleanup_owned(); self.assertEqual(cleanup["remaining"],{}); self.tmp.cleanup()
    def one(self,code,seconds=5,cap=16777216,bounded=False):
        return K.phase([str(self.python),"-I","-B","-c",code],self.root,self.env,self.root,"phase",seconds,cap,bounded=bounded)
    def plan_refusal(self,edit):
        p=copy.deepcopy(PLAN); data=copy.deepcopy(PAYLOAD); edit(p,data)
        with self.assertRaises((ValueError,KeyError,TypeError)): K.validate_plan(p,data,CFG)
    def aggregate_refusal(self,edit):
        state,actual,values=synthetic_summaries(); values=copy.deepcopy(values); edit(state,actual,values)
        with self.assertRaises((ValueError,KeyError,TypeError)): K.summaries(values,state,actual)
    def test01_duplicate_json(self):
        with self.assertRaises(ValueError): K.strict(b'{"x":1,"x":2}')
    def test02_nonfinite_json(self):
        for raw in (b'NaN',b'Infinity',b'1e9999'):
            with self.assertRaises(ValueError): K.strict(raw)
    def test03_bool_integer_distinct(self):
        with self.assertRaises(ValueError): K.compare(b'{"x":true}',b'{"x":1}')
    def test04_array_order_preserved(self):
        with self.assertRaises(ValueError): K.compare(b'{"x":[1,2]}',b'{"x":[2,1]}')
    def test05_complete_receipt_key_order(self):
        self.assertEqual(K.compare(b'{"x":1,"y":[2,3]}',b'{ "y": [2,3], "x": 1 }\n')["status"],"EXACT_COMPLETE_JSON_VALUE_EQUAL")
    def test06_path_traversal(self):
        for value in ("../x","/x","a//b","a/./b","a\\b","a\nb"):
            with self.assertRaises(ValueError): K.beneath(self.root,value)
    def test07_symlink_source_refusal(self):
        (self.root/"real").write_bytes(b"x"); (self.root/"link").symlink_to("real")
        with self.assertRaises(ValueError): K.beneath(self.root,"link")
    def test08_source_executable_mode(self):
        path=self.root/"x"; path.write_bytes(b"x"); path.chmod(0o755)
        with self.assertRaises(ValueError): K.snapshot(self.root,[{"path":"x","identity":K.pin(b"x")}])
    def test09_wrong_whole_file(self):
        path=self.root/"x"; path.write_bytes(b"changed")
        with self.assertRaises(ValueError): C.match(path,K.pin(b"original"))
    def test10_changed_payload_body(self):
        self.plan_refusal(lambda p,d:d["files"][0].__setitem__("body",d["files"][0]["body"]+" "))
    def test11_missing_program(self):
        self.plan_refusal(lambda p,d:p["programs"].pop())
    def test12_duplicate_program(self):
        self.plan_refusal(lambda p,d:p["programs"].__setitem__(1,copy.deepcopy(p["programs"][0])))
    def test13_extra_program_argument(self):
        self.plan_refusal(lambda p,d:p["programs"][0]["argv"].append("--extra"))
    def test14_python_asserts_disabled(self):
        def edit(p,d):
            row=next(r for r in p["programs"] if r["runtime"]=="CPython"); row["argv"].insert(1,"-O")
        self.plan_refusal(edit)
    def test15_wrong_batch_domain(self):
        self.plan_refusal(lambda p,d:p["programs"][9].__setitem__("batch",0))
    def test16_missing_original_receipt(self):
        def edit(p,d):
            row=next(r for r in p["programs"] if r["historical_receipt"]); row["historical_receipt"]=None
        self.plan_refusal(edit)
    def test17_stale_source_commit(self):
        self.plan_refusal(lambda p,d:p["source"].__setitem__("commit","0"*40))
    def test18_silent_iife_not_direct(self):
        def edit(p,d):
            row=next(r for r in p["programs"] if r["entrypoint"]==K.OBSERVER_ENTRY)
            row["entrypoint"]="DIRECT_LITERAL_FILE"; row["argv"]=["node","--unhandled-rejections=strict",row["canonical_path"]]
        self.plan_refusal(edit)
    def test19_exact_effective_commands(self):
        for row in PLAN["programs"]:
            command=K.argv(row,"/usr/bin/python3","/usr/bin/node","/selected/observe_completion.cjs")
            self.assertEqual(command[-1],row["canonical_path"]); self.assertNotIn("-O",command)
            if row["runtime"]=="Node.js":
                self.assertEqual(command[1:3],["--disable-wasm-trap-handler","--unhandled-rejections=strict"])
    def test20_wrong_root_branch(self):
        root=synthetic_root(); root["branch"]="organization/synthetic-migration-fixtures-01"
        with self.assertRaises(ValueError): K.validate_root(root,CFG,K.pin(b"fixture-only"))
    def test21_boolean_attempt_refusal(self):
        root=synthetic_root(); root["attempt"]=True
        with self.assertRaises(ValueError): K.validate_root(root,CFG,K.pin(b"fixture-only"))
    def test22_actual_run_metadata_refusal(self):
        root=synthetic_root()
        with mock.patch.dict(os.environ,{"GITHUB_REPOSITORY":CFG["repository"],"GITHUB_REF":"refs/heads/"+K.BRANCH,
             "GITHUB_WORKFLOW":CFG["workflow_name"],"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"repunit81-b00",
             "GITHUB_RUN_NUMBER":"2","GITHUB_RUN_ATTEMPT":"1"},clear=True):
            with self.assertRaises(ValueError): K.binding(root,"repunit81-b00")
    def test23_environment_has_no_inherited_secrets(self):
        with mock.patch.dict(os.environ,{"NODE_OPTIONS":"--bad","PYTHONOPTIMIZE":"1","GITHUB_TOKEN":"fixture"},clear=False):
            env=K.environment(self.root/"home",self.root/"tmp")
        for name in ("NODE_OPTIONS","PYTHONPATH","PYTHONHOME","PYTHONOPTIMIZE","GITHUB_TOKEN"): self.assertNotIn(name,env)
    def test24_real_complete_two_stream_capture(self):
        result=self.one("import sys; print('out'); print('err',file=sys.stderr)"); C.successful(result)
        self.assertEqual((self.root/"phase/stdout.log").read_bytes(),b"out\n")
        self.assertEqual((self.root/"phase/stderr.log").read_bytes(),b"err\n")
        self.assertEqual(result["streams"]["stdout"]["bytes"],4)
    def test25_real_nonzero_preserved(self):
        result=self.one("import sys; print('before failure'); sys.exit(7)")
        self.assertEqual(result["returncode"],7)
        with self.assertRaises(ValueError): C.successful(result)
        self.assertEqual((self.root/"phase/stdout.log").read_bytes(),b"before failure\n")
    def test26_real_timeout_refused(self):
        result=self.one("import time; time.sleep(5)",seconds=0.15)
        self.assertEqual(result["status"],"FAILED_OR_INCOMPLETE"); self.assertIn("TimeoutError",result["error"]["type"])
        self.assertEqual(result["cleanup"]["remaining"],{})
    def test27_real_output_overrun_refused(self):
        result=self.one("import sys; sys.stdout.write('x'*4096)",cap=1024)
        self.assertTrue(result["overflow"])
        with self.assertRaises(ValueError): C.successful(result)
        self.assertEqual((self.root/"phase/stdout.log").stat().st_size,4096)
    def test28_real_descendant_cleanup(self):
        result=self.one("import subprocess,sys; subprocess.Popen([sys.executable,'-c','import time; time.sleep(30)']); print('parent done')",seconds=5)
        self.assertEqual(result["status"],"FAILED_OR_INCOMPLETE"); self.assertEqual(result["cleanup"]["remaining"],{})
    def test29_real_exact_resource_wrapper(self):
        code=("import resource,json; print(json.dumps([list(resource.getrlimit(k)) for k in "
              "[resource.RLIMIT_AS,resource.RLIMIT_CPU,resource.RLIMIT_STACK,resource.RLIMIT_NOFILE,resource.RLIMIT_FSIZE,resource.RLIMIT_CORE]]))")
        result=self.one(code,bounded=True); C.successful(result)
        self.assertEqual(K.strict((self.root/"phase/stdout.log").read_bytes()),
                         [[8589934592]*2,[1200]*2,[67108864]*2,[128]*2,[2147483648]*2,[0,0]])
    def test30_real_no_implicit_process_retry(self):
        code="from pathlib import Path; p=Path('counter'); p.write_text(str(int(p.read_text())+1) if p.exists() else '1'); raise SystemExit(9)"
        result=self.one(code); self.assertEqual(result["returncode"],9); self.assertEqual((self.root/"counter").read_text(),"1")
    def test31_real_source_after_corruption_refused(self):
        (self.root/"x").write_bytes(b"original"); rows=[{"path":"x","identity":K.pin(b"original")}]
        self.assertEqual(K.snapshot(self.root,rows)[0]["identity"],rows[0]["identity"])
        (self.root/"x").write_bytes(b"changed")
        with self.assertRaises(ValueError): K.snapshot(self.root,rows)
    def test32_real_complete_census_bound(self):
        (self.root/"a").write_bytes(b"x"*200)
        with self.assertRaises(ValueError): K.census(self.root,100)
        self.assertEqual(K.census(self.root,1000)["bytes"],200)
    def test33_summary_whole_roundtrip(self):
        value={"a":[1,True,None],"b":"complete"}; self.assertTrue(K.equal(K.decode(K.encode(value)),value))
    def test34_noncanonical_base64_refusal(self):
        encoded=K.encode({"complete":True})
        for bad in (encoded+"\n","!"+encoded,encoded+"="):
            with self.assertRaises((ValueError,base64.binascii.Error)): K.decode(bad)
    def test35_complete_81_synthetic_join(self):
        state,actual,values=synthetic_summaries(); result=K.summaries(values,state,actual)
        self.assertEqual(result["programs"],81); self.assertEqual(result["historical_receipts"],9)
        self.assertEqual(result["program_streams"],162)
    def test36_missing_batch_refusal(self):
        self.aggregate_refusal(lambda s,a,v:v.pop())
    def test37_duplicate_execution_index_refusal(self):
        self.aggregate_refusal(lambda s,a,v:v[0]["programs"].__setitem__(1,copy.deepcopy(v[0]["programs"][0])))
    def test38_different_runtime_refusal(self):
        self.aggregate_refusal(lambda s,a,v:v[0]["binding"].__setitem__("GITHUB_RUN_ID","2"))
    def test39_wrong_receipt_output_refusal(self):
        def edit(s,a,v):
            row=next(r for batch in v for r in batch["programs"] if r["comparison"]); row["comparison"]["original"]=K.pin(b"wrong")
        self.aggregate_refusal(edit)
    def test40_afterimage_and_aggregate_overrun_refusal(self):
        self.aggregate_refusal(lambda s,a,v:v[0]["after"][0]["identity"].__setitem__("bytes",0))
        self.aggregate_refusal(lambda s,a,v:v[0]["evidence"].__setitem__("bytes",1073741825))

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False); parser.add_argument("--report",required=True); args=parser.parse_args()
    C.enable_reaping(); suite=unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    if suite.countTestCases()!=40: raise ValueError("EXACT_FORTY_RUNNER_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    report={"schema":"p196.repunit81.runner-cases.v1","status":"PASS" if result.wasSuccessful() and not result.skipped else "FAIL",
            "tests":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
            "test_methods":sorted(name for name in Cases.__dict__ if name.startswith("test")),
            "original_programs_executed":0,"fixture_scope":"Bounded runner, source, process, and aggregation cases only"}
    target=Path(args.report); C.need(target.is_absolute() and not target.exists(),"NEW_COMPLETE_TEST_REPORT")
    C.atomic(target,report,initial=True)
    return 0 if report["status"]=="PASS" and result.testsRun==40 else 1
if __name__=="__main__":
    raise SystemExit(main())
