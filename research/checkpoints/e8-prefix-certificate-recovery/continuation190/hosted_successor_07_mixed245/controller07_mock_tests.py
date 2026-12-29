#!/usr/bin/env python3
"""Offline mocked transport checks. Never execute the controller's CLI or proof functions."""
import ast
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from unittest import mock

HERE=Path(__file__).resolve().parent
OLD=(HERE/"controller06.py").read_text()
CURRENT=(HERE/"controller07.py").read_text()
FAKE_TOKEN="ghp_TEST_ONLY_NEVER_PRINT_0042"

class Clock:
    def __init__(self):
        self.wall=1000.0
        self.mono=0.0
        self.sleeps=[]
    def time(self): return self.wall
    def monotonic(self): return self.mono
    def sleep(self,seconds):
        if not 0<seconds<=60: raise AssertionError("Sleep escaped the60-second bound")
        self.sleeps.append(seconds)
        self.wall+=seconds
        self.mono+=seconds

class Response:
    def __init__(self,data): self.raw=data if isinstance(data,bytes) else json.dumps(data).encode()
    def __enter__(self): return self
    def __exit__(self,*args): return False
    def read(self,limit=-1): return self.raw if limit<0 else self.raw[:limit]

def failure(code=403,remaining="0",reset="1002",message="API rate limit exceeded for test account.",retry_after=None,raw=None):
    headers={}
    if remaining is not None: headers["X-RateLimit-Remaining"]=remaining
    if reset is not None: headers["X-RateLimit-Reset"]=reset
    if retry_after is not None: headers["Retry-After"]=retry_after
    body=json.dumps({"message":message}).encode() if raw is None else raw
    def raise_error(req):
        raise urllib.error.HTTPError(req.full_url,code,"Rejected",headers,io.BytesIO(body))
    return raise_error

class Transport:
    def __init__(self,answers):
        self.answers=list(answers);self.calls=[]
    def __call__(self,req,timeout):
        if timeout!=120: raise AssertionError("Original request timeout changed")
        self.calls.append({"method":req.get_method(),"url":req.full_url,"body":req.data,"headers":dict(req.header_items())})
        if not self.answers: raise AssertionError("Unexpected additional request")
        item=self.answers.pop(0)
        if isinstance(item,BaseException): raise item
        if callable(item): return item(req)
        return Response(item)

def environment(root):
    tree=ast.parse(CURRENT)
    functions={"digest","save","quota_record","api","publish","common_paths"}
    assignments={"REPO","API","MAX_BLOB","IMMUTABLE_METADATA","VERIFIED_PUTS",
                 "PRIMARY_QUOTA_MAX_WAIT","PRIMARY_QUOTA_MAX_RETRIES","PRIMARY_QUOTA_SLEEP_CHUNK",
                 "PRIMARY_QUOTA_ERROR_CAP","PRIMARY_QUOTA_RECORD_LOCK"}
    selected=[]
    for node in tree.body:
        if isinstance(node,(ast.Import,ast.ImportFrom)): selected.append(node)
        elif isinstance(node,ast.FunctionDef) and node.name in functions: selected.append(node)
        elif isinstance(node,ast.Assign) and all(isinstance(x,ast.Name) and x.id in assignments for x in node.targets):
            selected.append(node)
    ns={"__builtins__":__builtins__}
    exec(compile(ast.Module(body=selected,type_ignores=[]),"<selected-controller07-definitions>","exec"),ns)
    ns["ROOT"]=Path(root);ns["TOKEN"]=FAKE_TOKEN;ns["time"]=Clock()
    return ns

class Controller07Tests(unittest.TestCase):
    def setup_case(self):
        temp=tempfile.TemporaryDirectory(prefix="p196-controller07-mock-")
        self.addCleanup(temp.cleanup)
        ns=environment(temp.name)
        return ns
    def records(self,ns):
        p=ns["ROOT"]/"API_QUOTA_WAIT.jsonl"
        return [] if not p.exists() else [json.loads(x) for x in p.read_text().splitlines()]
    def call(self,ns,transport,path="/git/blobs",data=None,method=None):
        with mock.patch("urllib.request.urlopen",transport):
            return ns["api"](path,data,method)
    def assert_rejected_once(self,answer,**kwargs):
        ns=self.setup_case();tr=Transport([answer])
        with self.assertRaises(Exception) as caught: self.call(ns,tr,**kwargs)
        self.assertEqual(len(tr.calls),1)
        self.assertEqual(ns["time"].sleeps,[])
        self.assertNotIn(FAKE_TOKEN,str(caught.exception))
        return ns,caught.exception

    def test_01_success_get_preserves_response_and_no_wait(self):
        ns=self.setup_case();tr=Transport([{"ok":True}])
        self.assertEqual(self.call(ns,tr),{"ok":True})
        self.assertEqual(tr.calls[0]["method"],"GET")
        self.assertEqual(self.records(ns),[])

    def test_02_immutable_get_cache_is_unchanged(self):
        ns=self.setup_case();tr=Transport([{"sha":"a"*40}])
        path="/git/trees/"+"a"*40
        with mock.patch("urllib.request.urlopen",tr):
            first=ns["api"](path);second=ns["api"](path)
        self.assertEqual(first,second);self.assertEqual(len(tr.calls),1)

    def test_03_post_success_is_not_cached(self):
        ns=self.setup_case();tr=Transport([{"id":1},{"id":2}])
        with mock.patch("urllib.request.urlopen",tr):
            self.assertEqual(ns["api"]("/git/blobs",{"x":1}),{"id":1})
            self.assertEqual(ns["api"]("/git/blobs",{"x":1}),{"id":2})
        self.assertEqual([x["method"] for x in tr.calls],["POST","POST"])

    def test_04_primary_403_waits_until_after_reset_in_chunks(self):
        ns=self.setup_case();tr=Transport([failure(reset="1124"),{"ok":True}])
        self.assertEqual(self.call(ns,tr),{"ok":True})
        self.assertEqual(ns["time"].sleeps,[60,60,5.0])
        self.assertEqual(len(tr.calls),2)
        records=self.records(ns)
        self.assertEqual(records[0]["state"],"WAIT_PLANNED")
        self.assertEqual(records[-1]["state"],"RETRYING")
        self.assertGreater(records[-1]["resumed_epoch"],1124)
        self.assertEqual([x["seconds"] for x in records if x["state"]=="SLEEP_REQUESTED"],[60,60,5])
        self.assertEqual([x["seconds"] for x in records if x["state"]=="SLEEP_COMPLETED"],[60,60,5])

    def test_05_explicit_rejected_post_retries_identical_body(self):
        ns=self.setup_case();tr=Transport([failure(),{"id":7}])
        data={"body":"opaque payload kept out of records"}
        self.assertEqual(self.call(ns,tr,"/issues/505/comments",data),{"id":7})
        self.assertEqual([x["method"] for x in tr.calls],["POST","POST"])
        self.assertEqual(tr.calls[0]["body"],tr.calls[1]["body"])
        self.assertEqual(json.loads(tr.calls[0]["body"]),data)

    def test_06_patch_uses_identical_bounded_handling(self):
        ns=self.setup_case();tr=Transport([failure(),{"id":12}])
        data={"body":"update"}
        self.assertEqual(self.call(ns,tr,"/issues/comments/12",data,"PATCH"),{"id":12})
        self.assertEqual([x["method"] for x in tr.calls],["PATCH","PATCH"])
        self.assertEqual(tr.calls[0]["body"],tr.calls[1]["body"])
        self.assertEqual(self.records(ns)[0]["method"],"PATCH")

    def test_07_permission_403_even_with_zero_header_is_not_retried(self):
        ns,_=self.assert_rejected_once(failure(message="Resource not accessible by integration"))
        self.assertEqual(self.records(ns),[])

    def test_08_secondary_limit_is_not_retried(self):
        ns,_=self.assert_rejected_once(failure(message="You have exceeded a secondary rate limit.",retry_after="60"))
        self.assertEqual(self.records(ns),[])

    def test_09_nonzero_or_missing_quota_headers_are_not_retried(self):
        for remaining,reset in [("1","1002"),(None,"1002"),("0",None)]:
            with self.subTest(remaining=remaining,reset=reset):
                self.assert_rejected_once(failure(remaining=remaining,reset=reset))

    def test_10_malformed_headers_do_not_leak_or_retry(self):
        for reset in ["tomorrow","-1","1.5",FAKE_TOKEN,"1234567890123"]:
            with self.subTest(reset=reset):
                self.assert_rejected_once(failure(reset=reset))
        self.assert_rejected_once(failure(remaining=FAKE_TOKEN))

    def test_11_nonquota_statuses_are_not_retried(self):
        for code in [401,404,409,422,429,500,503]:
            with self.subTest(code=code):
                self.assert_rejected_once(failure(code=code))

    def test_12_unparseable_or_oversized_error_body_is_not_retried(self):
        for raw in [b"",b"{",json.dumps(["API rate limit exceeded"]).encode(),b"x"*4097]:
            with self.subTest(length=len(raw)):
                self.assert_rejected_once(failure(raw=raw))

    def test_13_stale_reset_is_not_retried(self):
        ns,_=self.assert_rejected_once(failure(reset="998"))
        self.assertEqual(self.records(ns)[-1]["reason"],"RESET_OR_TOTAL_WAIT_BOUND")
        self.assert_rejected_once(failure(reset="998",retry_after="60"))

    def test_14_reset_above_total_budget_is_not_retried(self):
        ns,_=self.assert_rejected_once(failure(reset="4600"))
        self.assertEqual(self.records(ns)[-1]["reason"],"RESET_OR_TOTAL_WAIT_BOUND")

    def test_15_retry_count_stops_after_two_explicit_retries(self):
        ns=self.setup_case();tr=Transport([failure(reset="1002"),failure(reset="1005"),failure(reset="1008")])
        with self.assertRaisesRegex(RuntimeError,"RETRY_COUNT_BOUND"): self.call(ns,tr)
        self.assertEqual(len(tr.calls),3)
        self.assertEqual(ns["time"].sleeps,[3,3])
        self.assertEqual(self.records(ns)[-1]["state"],"DECLINED")

    def test_16_cumulative_wait_budget_is_enforced(self):
        ns=self.setup_case();tr=Transport([failure(reset="3999"),failure(reset="4999")])
        with self.assertRaisesRegex(RuntimeError,"RESET_OR_TOTAL_WAIT_BOUND"): self.call(ns,tr)
        self.assertEqual(len(tr.calls),2)
        self.assertEqual(sum(ns["time"].sleeps),3000)
        self.assertLessEqual(max(ns["time"].sleeps),60)

    def test_17_retry_after_is_respected_only_inside_primary_guard(self):
        ns=self.setup_case();tr=Transport([failure(retry_after="65"),{"ok":1}])
        self.call(ns,tr)
        self.assertEqual(ns["time"].sleeps,[60,5])
        self.assertEqual(self.records(ns)[0]["retry_after_seconds"],65)
        self.assert_rejected_once(failure(retry_after="tomorrow"))
        self.assert_rejected_once(failure(retry_after="3601"))

    def test_18_ambiguous_transport_write_is_never_retried(self):
        for error in [urllib.error.URLError("connection lost after request"),TimeoutError("timeout after request")]:
            for method,path,data in [(None,"/git/commits",{"message":"pending"}),("PATCH","/issues/comments/12",{"body":"pending"})]:
                with self.subTest(error=type(error).__name__,method=method):
                    self.assert_rejected_once(error,path=path,data=data,method=method)

    def test_19_wait_record_never_contains_token_body_or_raw_path(self):
        ns=self.setup_case()
        private_path="/git/blobs?private_marker=do_not_record_this"
        tr=Transport([failure(message="API rate limit exceeded for "+FAKE_TOKEN),{"ok":True}])
        self.call(ns,tr,private_path,{"secret_payload":"do_not_record_payload"})
        raw=(ns["ROOT"]/"API_QUOTA_WAIT.jsonl").read_text()
        for secret in [FAKE_TOKEN,private_path,"do_not_record_this","do_not_record_payload","Authorization","Bearer"]:
            self.assertNotIn(secret,raw)
        self.assertEqual(self.records(ns)[0]["path_sha256"],hashlib.sha256(private_path.encode()).hexdigest())

    def test_20_wait_intent_is_durable_before_interruption(self):
        ns=self.setup_case();tr=Transport([failure(reset="1100")])
        def interrupted(seconds):
            self.assertEqual(self.records(ns)[-1]["state"],"SLEEP_REQUESTED")
            raise InterruptedError("simulated shutdown")
        ns["time"].sleep=interrupted
        with self.assertRaises(InterruptedError): self.call(ns,tr)
        self.assertEqual(len(tr.calls),1)
        self.assertEqual(self.records(ns)[-1]["state"],"SLEEP_REQUESTED")

    def test_21_jsonl_records_are_complete_under_concurrent_writers(self):
        ns=self.setup_case()
        threads=[threading.Thread(target=ns["quota_record"],args=({"state":"MOCK_RECORD","index":i},)) for i in range(20)]
        for thread in threads: thread.start()
        for thread in threads: thread.join()
        rows=self.records(ns)
        self.assertEqual(sorted(x["index"] for x in rows),list(range(20)))
        self.assertTrue(all(x["schema"]=="p196.root190.primary-quota-wait.v1" for x in rows))

    def test_22_success_response_cap_and_invalid_json_still_fail(self):
        ns=self.setup_case();ns["MAX_BLOB"]=8;tr=Transport([b"x"*17])
        with self.assertRaisesRegex(ValueError,"fixed cap"): self.call(ns,tr)
        self.assertEqual(len(tr.calls),1)
        ns=self.setup_case();tr=Transport([b"{"])
        with self.assertRaises(ValueError): self.call(ns,tr)
        self.assertEqual(len(tr.calls),1)

    def test_23_patch_scope_does_not_extend_to_refs(self):
        ns=self.setup_case();tr=Transport([])
        with self.assertRaises(AssertionError): self.call(ns,tr,"/git/refs/heads/main",{"sha":"a"*40},"PATCH")
        self.assertEqual(tr.calls,[])

    def test_24_common_paths_retains_quota_record(self):
        ns=self.setup_case();ns["quota_record"]({"state":"MOCK_RECORD"})
        self.assertIn(ns["ROOT"]/"API_QUOTA_WAIT.jsonl",ns["common_paths"]())

    def test_25_publisher_existing_comment_routes_through_api(self):
        ns=self.setup_case()
        state={"parent":"a"*40,"tree":"b"*40,"sequence":0,"comment_id":12,"snapshots":[]}
        ns["save"](ns["ROOT"]/"PUBLICATION_STATE.json",state)
        def pin(data): return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
        ns.update(PLAN_RAW=b"{}",pin=pin,put_blob=pin,predicted_additive=lambda tree,entries:"e"*40,GROUP="mock_group")
        tr=Transport([{"sha":"e"*40},{"sha":"c"*40},{"tree":{"sha":"e"*40},"parents":[{"sha":"a"*40}]},failure(),{"id":12}])
        with mock.patch.dict(os.environ,{"GITHUB_RUN_ID":"123","GITHUB_SHA":"a"*40}),mock.patch("urllib.request.urlopen",tr),mock.patch("builtins.print"):
            result=ns["publish"]("mock",[],{"results":[]})
        self.assertEqual(result["comment_id"],12)
        self.assertEqual([x["method"] for x in tr.calls],["POST","POST","GET","PATCH","PATCH"])
        self.assertEqual(tr.calls[-1]["body"],tr.calls[-2]["body"])
        self.assertEqual(self.records(ns)[-1]["method"],"PATCH")

    def test_26_all_other_functions_remain_ast_identical(self):
        before={x.name:ast.dump(x,include_attributes=False) for x in ast.parse(OLD).body if isinstance(x,ast.FunctionDef)}
        after={x.name:ast.dump(x,include_attributes=False) for x in ast.parse(CURRENT).body if isinstance(x,ast.FunctionDef)}
        changed={name for name in before if before[name]!=after.get(name)}
        self.assertEqual(changed,{"api","publish","common_paths"})
        self.assertEqual(set(after)-set(before),{"quota_record"})
        self.assertEqual(environment(self.setup_case()["ROOT"])["PRIMARY_QUOTA_MAX_WAIT"],3600)

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Controller07Tests)
    stream=io.StringIO()
    result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    report={"schema":"p196.controller07.offline-mocked-tests.v1",
            "controller06_sha256":hashlib.sha256(OLD.encode()).hexdigest(),
            "controller07_sha256":hashlib.sha256(CURRENT.encode()).hexdigest(),
            "tests_run":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
            "success":result.wasSuccessful(),"full_test_output":stream.getvalue(),
            "network_requests":0,"original_requests":0,"native_proof_actions":0,"ref_actions":0,
            "scope":"Extracted definitions only; all urllib calls and sleeps are mocked. No controller CLI or proof function is executed."}
    (HERE/"controller07_mock_results.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="full_test_output"},sort_keys=True))
    if not result.wasSuccessful(): print(stream.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
