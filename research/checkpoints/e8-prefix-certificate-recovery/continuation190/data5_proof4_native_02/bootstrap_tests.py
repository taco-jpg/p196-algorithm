#!/usr/bin/env python3
"""Offline behavioral tests; no controller CLI, Lean, network or ref operation."""
from pathlib import Path
from contextlib import ExitStack
from unittest import mock
import ast,base64,hashlib,io,json,os,socket,sys,tempfile,unittest,urllib.error,urllib.request
HERE=Path(__file__).resolve().parent
TEMPLATE=(HERE/"bootstrap_template.py").read_text()
CONTROLLER=(HERE/"controller07_reference.py").read_text()
SECRET="OFFLINE_TOKEN_MUST_NOT_APPEAR"
NAMES=("plan.json","controller.py","gate.py")
def source_pin(b):
    return {"git_blob_sha":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
class FakeTime:
    def __init__(self): self.epoch=1000.0;self.mono=10.0;self.sleeps=[];self.interrupt=False
    def time(self): return self.epoch
    def monotonic(self): return self.mono
    def sleep(self,n):
        self.sleeps.append(n)
        if self.interrupt: raise KeyboardInterrupt(SECRET)
        self.epoch+=n;self.mono+=n
class FakeResponse:
    def __init__(self,raw,harness): self.raw=raw;self.harness=harness
    def __enter__(self): return self
    def __exit__(self,*args): return False
    def read(self,n): self.harness.read_sizes.append(n);return self.raw[:n]
class Harness:
    def __init__(self,test,actions=None,env_delta=None,pins_delta=None,existing=False):
        self.test=test
        self.temp=tempfile.TemporaryDirectory(prefix="mock-",dir=HERE);test.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name)/"root"
        if existing: self.root.mkdir();(self.root/"sentinel").write_text("untouched")
        self.bodies={name:("fixture:"+name+"\n").encode() for name in NAMES}
        self.pins={name:source_pin(self.bodies[name]) for name in NAMES}
        if pins_delta: pins_delta(self.pins)
        self.ns={"__name__":"offline_bootstrap_under_test"}
        exec(compile(TEMPLATE,"<bootstrap-template>","exec"),self.ns)
        self.ns["CONTROL_PINS_JSON"]=json.dumps(self.pins,separators=(",",":"))
        self.clock=FakeTime();self.ns["_real_time"]=self.clock
        self.actions=list(actions or []);self.calls=[];self.read_sizes=[]
        self.env={"P196_ROOT":str(self.root),"GITHUB_RUN_ID":"42","GITHUB_RUN_ATTEMPT":"1","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_SHA":"a"*40,"P196_PLAN_SHA256":self.pins["plan.json"]["sha256"],"GH_TOKEN":SECRET}
        self.env.update(env_delta or {})
    def response(self,req):
        name=next(name for name,p in self.pins.items() if req.full_url.endswith("/"+p["git_blob_sha"]))
        return {"sha":self.pins[name]["git_blob_sha"],"encoding":"base64","content":base64.b64encode(self.bodies[name]).decode()}
    def urlopen(self,req,timeout):
        self.test.assertEqual(req.get_method(),"GET");self.test.assertIsNone(req.data);self.test.assertEqual(timeout,120)
        self.test.assertIn(req.full_url,["https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+p["git_blob_sha"] for p in self.pins.values()])
        self.test.assertTrue((self.root/"BOOTSTRAP_START.json").exists());self.calls.append(req)
        action=self.actions.pop(0) if self.actions else None
        if callable(action): action=action(self,req)
        if isinstance(action,BaseException): raise action
        if action is None: action=json.dumps(self.response(req)).encode()
        if isinstance(action,dict): action=json.dumps(action).encode()
        return FakeResponse(action,self)
    def run(self):
        with ExitStack() as stack:
            stack.enter_context(mock.patch.dict(os.environ,self.env))
            stack.enter_context(mock.patch("urllib.request.urlopen",self.urlopen))
            stack.enter_context(mock.patch("socket.create_connection",side_effect=AssertionError("REAL_NETWORK_FORBIDDEN")))
            return self.ns["bootstrap"]()
    def failure(self): return json.loads((self.root/"BOOTSTRAP_FAILURE.json").read_text())
    def safe_records(self): return "\n".join(p.read_text() for p in list(self.root.glob("*.json"))+list(self.root.glob("*.jsonl")))
    def assert_safe_failure(self):
        with self.test.assertRaises(RuntimeError) as caught: self.run()
        self.test.assertNotIn(SECRET,str(caught.exception));self.test.assertNotIn(SECRET,self.safe_records())
        self.test.assertFalse((self.root/"BOOTSTRAP.json").exists());return self.failure()
def http_error(h,req,status=403,headers=None,body=None):
    return urllib.error.HTTPError(req.full_url,status,"unsafe:"+SECRET,headers or {},io.BytesIO(body if body is not None else json.dumps({"message":"Resource not accessible "+SECRET}).encode()))
def primary(delay,extra=None,body=None):
    def action(h,req):
        headers={"X-RateLimit-Remaining":"0","X-RateLimit-Reset":str(int(h.clock.epoch+delay-1))};headers.update(extra or {})
        raw=body if body is not None else json.dumps({"message":"API rate limit exceeded for "+SECRET}).encode()
        return http_error(h,req,403,headers,raw)
    return action
class BootstrapTests(unittest.TestCase):
    def test_01_three_fixed_GETs_durable_start_and_exact_controls(self):
        h=Harness(self);r=h.run()
        self.assertEqual(len(h.calls),3);self.assertEqual(r,{"controls":list(NAMES),"requested_wait_seconds":0.0})
        self.assertEqual(h.read_sizes,[1048577]*3);self.assertEqual(h.clock.sleeps,[])
        for name in NAMES:self.assertEqual((h.root/"controls"/name).read_bytes(),h.bodies[name])
        start=json.loads((h.root/"BOOTSTRAP_START.json").read_text())
        self.assertEqual(start["controls"],h.pins);self.assertEqual(start["maximum_success_response_bytes"],1048576)
        self.assertEqual(start["maximum_total_requested_wait_seconds"],3600)
        self.assertNotIn(SECRET,h.safe_records());self.assertFalse((h.root/"BOOTSTRAP_FAILURE.json").exists())
    def test_02_primary_wait_chunks_and_same_GET_identity(self):
        h=Harness(self,[primary(125),None,None,None]);r=h.run()
        self.assertEqual(h.clock.sleeps,[60,60,5]);self.assertEqual(r["requested_wait_seconds"],125)
        self.assertEqual(h.calls[0].full_url,h.calls[1].full_url);self.assertEqual(h.calls[0].headers,h.calls[1].headers)
        self.assertNotIn(SECRET,h.safe_records())
    def test_03_aggregate_across_three_controls_declines_before_partial_wait(self):
        h=Harness(self,[primary(1800),None,primary(1700),None,primary(200)]);f=h.assert_safe_failure()
        self.assertEqual(sum(h.clock.sleeps),3500);self.assertEqual(len(h.calls),5)
        self.assertEqual(f["verified_controls"],list(NAMES[:2]));self.assertEqual(f["requested_wait_seconds"],3500)
        self.assertEqual(f["safe_http"]["quota_retry_status"],"RESET_OR_TOTAL_WAIT_BOUND")
        self.assertTrue(all(0<s<=60 for s in h.clock.sleeps))
    def test_04_exact_aggregate_3600_allows_success_without_more_wait(self):
        h=Harness(self,[primary(1800),None,primary(1800),None,None]);r=h.run()
        self.assertEqual(r["requested_wait_seconds"],3600);self.assertEqual(sum(h.clock.sleeps),3600);self.assertEqual(len(h.calls),5)
    def test_05_zero_remaining_budget_rejects_next_quota_wait(self):
        h=Harness(self,[primary(3600),None,primary(1)]);f=h.assert_safe_failure()
        self.assertEqual(sum(h.clock.sleeps),3600);self.assertEqual(f["verified_controls"],["plan.json"]);self.assertEqual(len(h.calls),3)
    def test_06_per_control_two_retry_bound_unchanged(self):
        h=Harness(self,[primary(1),primary(1),primary(1)]);f=h.assert_safe_failure()
        self.assertEqual(len(h.calls),3);self.assertEqual(h.clock.sleeps,[1,1]);self.assertEqual(f["safe_http"]["quota_retry_status"],"RETRY_COUNT_BOUND")
    def test_07_unclassified_403_does_not_infer_quota(self):
        h=Harness(self,[lambda h,r:http_error(h,r,403,{},b"")]);f=h.assert_safe_failure()
        self.assertEqual(len(h.calls),1);self.assertEqual(h.clock.sleeps,[]);self.assertEqual(f["safe_http"]["http_status"],403)
        self.assertNotIn("quota_retry_status",f["safe_http"])
    def test_08_permission_and_secondary_rejections_never_retry(self):
        for message in ["Resource not accessible by integration "+SECRET,"You have exceeded a secondary rate limit "+SECRET]:
            with self.subTest(message_kind=message.split()[0]):
                h=Harness(self,[primary(10,body=json.dumps({"message":message}).encode())]);f=h.assert_safe_failure()
                self.assertEqual(len(h.calls),1);self.assertEqual(h.clock.sleeps,[]);self.assertNotIn("quota_retry_status",f["safe_http"])
    def test_09_ambiguous_transport_never_retried_or_exposed(self):
        for error in [urllib.error.URLError("https://example.invalid/"+SECRET),TimeoutError(SECRET),OSError(SECRET)]:
            with self.subTest(error_type=type(error).__name__):
                h=Harness(self,[error]);f=h.assert_safe_failure()
                self.assertEqual(len(h.calls),1);self.assertEqual(h.clock.sleeps,[]);self.assertIsNone(f["safe_http"])
    def test_10_non403_malformed_or_oversized_error_body_not_retried(self):
        actions=[lambda h,r:http_error(h,r,429,{"Retry-After":"1"}),primary(10,body=b"not-json:"+SECRET.encode()),primary(10,body=b" "*4097+SECRET.encode())]
        for i,action in enumerate(actions):
            with self.subTest(case=i):
                h=Harness(self,[action]);h.assert_safe_failure();self.assertEqual(len(h.calls),1);self.assertEqual(h.clock.sleeps,[])
    def test_11_malformed_retry_after_declined_without_sleep(self):
        h=Harness(self,[primary(10,{"Retry-After":"1.5"})]);f=h.assert_safe_failure()
        self.assertEqual(h.clock.sleeps,[]);self.assertEqual(f["safe_http"]["quota_retry_status"],"MALFORMED_RETRY_AFTER")
    def test_12_success_response_cap_exactly_one_MiB(self):
        h=Harness(self,[b" "*1048577+SECRET.encode()]);f=h.assert_safe_failure()
        self.assertEqual(h.read_sizes,[1048577]);self.assertEqual(len(h.calls),1);self.assertEqual(f["exception_type"],"ValueError")
        self.assertEqual(f["verified_controls"],[])
    def test_13_blob_reply_identity_and_encoding_must_match(self):
        for field,value in [("sha","0"*40),("encoding","utf-8")]:
            with self.subTest(field=field):
                def wrong(h,r):
                    d=h.response(r);d[field]=value;return d
                h=Harness(self,[wrong]);f=h.assert_safe_failure()
                self.assertEqual(f["phase"],"CONTROL_DECODE_AND_IDENTITY");self.assertEqual(list((h.root/"controls").iterdir()),[])
    def test_14_decoded_byte_length_and_hashes_must_match(self):
        def wrong(h,r):
            d=h.response(r);d["content"]=base64.b64encode(b"wrong:"+SECRET.encode()).decode();return d
        h=Harness(self,[wrong]);f=h.assert_safe_failure()
        self.assertEqual(f["verified_controls"],[]);self.assertEqual(list((h.root/"controls").iterdir()),[])
    def test_15_environment_and_pin_table_fail_before_any_GET(self):
        cases=[{"env_delta":{"GITHUB_RUN_ATTEMPT":"2"}},{"env_delta":{"GITHUB_REPOSITORY":"other/repository"}},{"env_delta":{"GITHUB_SHA":"not-a-commit"}},{"env_delta":{"GITHUB_RUN_ID":SECRET}},{"env_delta":{"P196_PLAN_SHA256":"0"*64}},{"pins_delta":lambda p:p["plan.json"].update(git_blob_sha="bad")},{"pins_delta":lambda p:p.update(extra=p["plan.json"])},{"pins_delta":lambda p:p["plan.json"].update(bytes=1048577)}]
        for i,kwargs in enumerate(cases):
            with self.subTest(case=i):
                h=Harness(self,**kwargs);f=h.assert_safe_failure()
                self.assertEqual(h.calls,[]);self.assertEqual(h.clock.sleeps,[]);self.assertEqual(f["phase"],"ENVIRONMENT_AND_PINS")
    def test_16_existing_root_never_overwritten(self):
        h=Harness(self,existing=True)
        with self.assertRaises(RuntimeError):h.run()
        self.assertEqual((h.root/"sentinel").read_text(),"untouched")
        self.assertEqual(sorted(p.name for p in h.root.iterdir()),["sentinel"]);self.assertEqual(h.calls,[])
    def test_17_interruption_preserves_requested_wait_no_retry(self):
        h=Harness(self,[primary(300)]);h.clock.interrupt=True;f=h.assert_safe_failure()
        self.assertEqual(h.clock.sleeps,[60]);self.assertEqual(len(h.calls),1)
        self.assertEqual(f["exception_type"],"KeyboardInterrupt");self.assertEqual(f["requested_wait_seconds"],60)
        records=[json.loads(x) for x in (h.root/"API_QUOTA_WAIT.jsonl").read_text().splitlines()]
        self.assertEqual([r["state"] for r in records],["WAIT_PLANNED","SLEEP_REQUESTED"])
    def test_18_start_record_failure_prevents_GET(self):
        h=Harness(self);original=h.ns["durable_json"]
        def write(path,value):
            if path.name=="BOOTSTRAP_START.json":raise OSError(SECRET)
            return original(path,value)
        h.ns["durable_json"]=write;f=h.assert_safe_failure()
        self.assertEqual(h.calls,[]);self.assertEqual(f["phase"],"START_RECORD")
    def test_19_failure_record_io_error_does_not_leak(self):
        h=Harness(self)
        def failed_write(path,value):raise OSError(SECRET)
        h.ns["durable_json"]=failed_write
        with self.assertRaises(RuntimeError) as caught:h.run()
        self.assertIn("could not be written",str(caught.exception));self.assertNotIn(SECRET,str(caught.exception));self.assertEqual(h.calls,[])
    def test_20_exact_original_07_functions_reused_without_execution(self):
        old=ast.parse(CONTROLLER);new=ast.parse(TEMPLATE)
        od={n.name:ast.get_source_segment(CONTROLLER,n) for n in old.body if isinstance(n,ast.FunctionDef)}
        nd={n.name:ast.get_source_segment(TEMPLATE,n) for n in new.body if isinstance(n,ast.FunctionDef)}
        for name in ["digest","quota_record","api"]:self.assertEqual(od[name],nd[name])
        bootstrap=next(n for n in new.body if isinstance(n,ast.FunctionDef) and n.name=="bootstrap")
        calls=[n for n in ast.walk(bootstrap) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="api"]
        self.assertEqual(len(calls),1);self.assertEqual(len(calls[0].args),1);self.assertEqual(calls[0].keywords,[])
        self.assertEqual(TEMPLATE.count("@@CONTROL_PINS_JSON@@"),1)
    def test_21_sleep_adapter_enforces_global_and_chunk_guards(self):
        h=Harness(self);clock=h.ns["StartupTime"](h.clock)
        for value in [0,-1,61,float("inf"),float("nan"),True,"1"]:
            with self.subTest(value_type=type(value).__name__):
                with self.assertRaises(RuntimeError):clock.sleep(value)
        self.assertEqual(h.clock.sleeps,[])
        for unused in range(60):clock.sleep(60)
        with self.assertRaises(RuntimeError):clock.sleep(0.01)
        self.assertEqual(sum(h.clock.sleeps),3600);self.assertEqual(clock.requested,3600)
    def test_22_verified_prefix_retained_after_later_failure(self):
        h=Harness(self,[None,lambda h,r:http_error(h,r,403,{},b"")]);f=h.assert_safe_failure()
        self.assertEqual(f["verified_controls"],["plan.json"])
        self.assertEqual((h.root/"controls"/"plan.json").read_bytes(),h.bodies["plan.json"])
        self.assertFalse((h.root/"controls"/"controller.py").exists());self.assertEqual(len(h.calls),2)
    def test_23_failure_whitelist_drops_arbitrary_text(self):
        h=Harness(self)
        bad=RuntimeError("GitHub request failed: "+json.dumps({"http_status":403,"rate_limit_remaining":SECRET,"rate_limit_reset":"1001","retry_after":None,"quota_retry_status":SECRET,"body":SECRET,"url":SECRET}))
        result=h.ns["safe_http_details"](bad)
        self.assertEqual(result,{"http_status":403,"rate_limit_remaining":None,"rate_limit_reset":"1001","retry_after":None})
        self.assertNotIn(SECRET,json.dumps(result))
if __name__=="__main__":
    output=io.StringIO()
    result=unittest.TextTestRunner(stream=output,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(BootstrapTests))
    record={"schema":"p196.bootstrap-quota.offline-mocked-tests.v1","template_sha256":hashlib.sha256(TEMPLATE.encode()).hexdigest(),"controller07_sha256":hashlib.sha256(CONTROLLER.encode()).hexdigest(),"tests_run":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),"success":result.wasSuccessful(),"python":sys.version,"full_test_output":output.getvalue(),"actual_network_requests":0,"actual_sleeps":0,"controller_cli_execution":0,"native_proof_actions":0,"original_requests":0,"ref_actions":0,"scope":"Exact bootstrap function only; urllib and socket are mocked, time is private fake time, all files are isolated temporary test files. Original Controller07 is AST-parsed only."}
    (HERE/"tests_result01.json").write_text(json.dumps(record,indent=2)+"\n")
    sys.stdout.write(output.getvalue())
    sys.exit(0 if result.wasSuccessful() else 1)
