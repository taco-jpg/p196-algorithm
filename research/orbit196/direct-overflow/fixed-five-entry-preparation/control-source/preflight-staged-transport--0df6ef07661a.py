#!/usr/bin/env python3
"""Ten pure staged-input transport regressions. No network, native tool, or provider execution."""
import argparse
import ast
import base64
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import types
import unittest
import urllib.request

parser=argparse.ArgumentParser()
parser.add_argument("--controller",required=True)
parser.add_argument("--transport",required=True)
parser.add_argument("--plan",required=True)
parser.add_argument("--report",required=True)
args=parser.parse_args()
spec=importlib.util.spec_from_file_location("fixed_queue_transport_under_test",args.controller)
HOST=importlib.util.module_from_spec(spec)
spec.loader.exec_module(HOST)
PLAN=json.loads(Path(args.plan).read_text())
TRANSPORT_RAW=Path(args.transport).read_bytes()
STAGE="a"*40
RELATIVE=HOST.PACKET+"/files/inputs/fixture.bin"

def metadata(raw,path=RELATIVE,encoding="base64"):
    p=HOST.identity(raw)
    return {"type":"file","path":path,"sha":p["git_blob"],"size":len(raw),
            "encoding":encoding,"content":base64.b64encode(raw).decode() if encoding=="base64" else ""}

def invoke(raw,doc=None,pin=None,path=RELATIVE,stage=STAGE):
    calls=[];records=[]
    if doc is None:doc=metadata(raw,path)
    payload=json.dumps(doc).encode()
    class Response:
        def __init__(self,request):self.request=request
        def __enter__(self):return self
        def __exit__(self,*ignored):return False
        def read(self,n):
            prefix="https://api.github.com/repos/"+HOST.REPOSITORY+"/"
            calls.append((self.request.full_url[len(prefix):],n-1))
            return payload[:n]
    class Opener:
        def open(self,request,timeout):return Response(request)
    transport={"OPENER":Opener(),"os":types.SimpleNamespace(environ={"GITHUB_TOKEN":"pure-test-token"}),
               "TRANSPORT":records}
    result=HOST.staged_input_binding(transport,path,stage,
                                    HOST.identity(raw) if pin is None else pin,raw)
    return result,calls,records

class StagedTransportRegressions(unittest.TestCase):
    def test_01_exact_original_controls_and_real_large_input_sizes(self):
        self.assertEqual(HOST.identity(TRANSPORT_RAW),HOST.TRANSPORT_PIN)
        self.assertEqual(HOST.identity(Path(__file__).read_bytes()),PLAN["preflight"]["transport_pin"])
        self.assertEqual(PLAN["preflight"]["counts"],[14,8,22])
        self.assertEqual(PLAN["preflight"]["transport_count"],10)
        self.assertEqual(PLAN["preflight"]["queue3_context_count"],14)
        self.assertTrue(PLAN["preflight"]["queue3_context_required_before_artifact_acquisition"])
        self.assertEqual(PLAN["preflight"]["queue_pin"]["git_blob"],"a3d5d083a1e3b97c373f2822300d3bbd7b9cff0c")
        rows={r["path"]:r for r in PLAN["fresh"]["files"]}
        self.assertEqual(len(rows),462)
        # Exercise the exact new input-list ceiling without any transport or file operation.
        ceiling=json.loads(json.dumps(PLAN))
        while len(ceiling["fresh"]["files"])<512:
            index=len(ceiling["fresh"]["files"])
            ceiling["fresh"]["files"].append({"path":"inputs/pure_count_fixture/"+str(index)+".json",
                "pin":HOST.identity(b""),"mode":0o644})
        gate={"pin3":lambda value:value,
              "components":lambda value:Path(value).parts}
        HOST.validate_plan(ceiling,gate)
        ceiling["fresh"]["files"].append({"path":"inputs/pure_count_fixture/overflow.json",
            "pin":HOST.identity(b""),"mode":0o644})
        with self.assertRaises(RuntimeError):
            HOST.validate_plan(ceiling,gate)
        self.assertEqual(rows["inputs/current/active_selection.json"]["pin"]["bytes"],872364)
        self.assertEqual(rows["inputs/authority_rebind/CANONICAL1104.json"]["pin"]["bytes"],2021803)
        self.assertEqual(rows["inputs/local_verified/6f47/BSavedSevenPathEighthObstructions.olean"]["pin"]["bytes"],1070064)
        for r in rows.values():
            self.assertEqual(r["mode"],0o644)
            self.assertLessEqual(r["pin"]["bytes"],16777216)
        self.assertEqual(PLAN["staged_input_transport"]["maximum_large_metadata_bytes"],65536)
        self.assertEqual(PLAN["staged_input_transport"]["accept"],"application/vnd.github.object+json")
        self.assertTrue(PLAN["staged_input_transport"]["reuse_original_authenticated_opener"])
        self.assertFalse(PLAN["staged_input_transport"]["fallback_body_fetch"])
        self.assertFalse(PLAN["staged_input_transport"]["automatic_retry"])

    def test_02_measured_sub_megabyte_input_needs_larger_json_bound(self):
        raw=b"j"*872364
        doc=metadata(raw)
        self.assertGreater(len(json.dumps(doc).encode()),1048576)
        result,calls,records=invoke(raw,doc)
        self.assertEqual(calls,[("contents/"+RELATIVE+"?ref="+STAGE,2*len(raw)+16384)])
        self.assertEqual(result["encoding"],"base64")
        self.assertEqual(result["pin"],HOST.identity(raw))
        self.assertEqual(records,[result])

    def test_03_large_json_uses_only_exact_empty_metadata_and_cached_bytes(self):
        raw=b"x"*2021803
        result,calls,records=invoke(raw,metadata(raw,encoding="none"))
        self.assertEqual(calls,[("contents/"+RELATIVE+"?ref="+STAGE,65536)])
        self.assertEqual(result["encoding"],"none")
        self.assertEqual(result["fallback_body_requests"],0)
        self.assertEqual(len(records),1)

    def test_04_large_binary_requires_no_utf8_decode_or_second_blob_fetch(self):
        raw=(bytes(range(256))*4180)[:1070064]
        self.assertEqual(len(raw),1070064)
        with self.assertRaises(UnicodeDecodeError):raw.decode("utf-8")
        result,calls,_=invoke(raw,metadata(raw,encoding="none"))
        self.assertEqual(result["pin"],HOST.identity(raw))
        self.assertEqual(result["response_bound"],65536)
        self.assertEqual(len(calls),1)

    def test_05_commit_path_size_blob_and_file_kind_are_all_bound(self):
        raw=b"metadata fixture"
        for change in (
            lambda d:d.update(path=RELATIVE+".other"),
            lambda d:d.update(size=len(raw)+1),
            lambda d:d.update(size=True),
            lambda d:d.update(sha="0"*40),
            lambda d:d.update(type="symlink"),
            lambda d:d.update(type="dir")):
            doc=metadata(raw);change(doc)
            with self.assertRaisesRegex(RuntimeError,"metadata differs"):
                invoke(raw,doc)

    def test_06_changed_cached_bytes_fail_before_any_api_request(self):
        calls=[]
        def forbidden(*a):calls.append(a);raise AssertionError("Must not request")
        expected=HOST.identity(b"original")
        with self.assertRaisesRegex(RuntimeError,"Cached staged input identity differs"):
            HOST.staged_input_binding({"api":forbidden,"TRANSPORT":[]},RELATIVE,STAGE,expected,b"changed")
        self.assertEqual(calls,[])

    def test_07_none_encoding_cannot_hide_small_or_nonempty_content(self):
        with self.assertRaisesRegex(RuntimeError,"empty large-file"):
            invoke(b"small",metadata(b"small",encoding="none"))
        raw=b"n"*1048577
        doc=metadata(raw,encoding="none");doc["content"]="unexpected"
        with self.assertRaisesRegex(RuntimeError,"empty large-file"):invoke(raw,doc)
        doc=metadata(raw,encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError,"empty large-file"):invoke(raw,doc)

    def test_08_inline_bytes_must_decode_and_equal_the_exact_verified_cache(self):
        raw=b"same length"
        doc=metadata(raw);doc["content"]=base64.b64encode(b"other bytes").decode()
        with self.assertRaisesRegex(RuntimeError,"Inline staged input differs"):invoke(raw,doc)
        doc=metadata(raw);doc["content"]="%%%="
        with self.assertRaises(ValueError):invoke(raw,doc)
        raw=b"b"*1048577
        with self.assertRaisesRegex(RuntimeError,"Response exceeds exact bounded staged metadata"):invoke(raw,metadata(raw))

    def test_09_unsafe_commit_path_or_pin_is_rejected_before_transport(self):
        calls=[]
        def forbidden(*a):calls.append(a);raise AssertionError("Must not request")
        raw=b"fixture";pin=HOST.identity(raw)
        for path,stage,p in (
            (RELATIVE,"main",pin),(RELATIVE,"a"*39,pin),
            (HOST.PACKET+"/files/../escape",STAGE,pin),
            (HOST.PACKET+"/files/a?ref=main",STAGE,pin),
            (HOST.PACKET+"/files/a\\b",STAGE,pin),
            ("/absolute",STAGE,pin),(RELATIVE,STAGE,None),
            (RELATIVE,STAGE,dict(pin,bytes=True)),
            (RELATIVE,STAGE,dict(pin,bytes=16777217))):
            with self.assertRaises(RuntimeError):
                HOST.staged_input_binding({"api":forbidden,"TRANSPORT":[]},path,stage,p,raw)
        self.assertEqual(calls,[])

    def test_10_original_api_bound_is_exercised_without_network_or_retry(self):
        raw=b"q"*872364
        payload=json.dumps(metadata(raw),separators=(",",":")).encode()
        reads=[];requests=[]
        class Response:
            def __enter__(self):return self
            def __exit__(self,*ignored):return False
            def read(self,n):reads.append(n);return payload[:n]
        class Opener:
            def open(self,request,timeout):
                requests.append((request.full_url,timeout,request.get_header("Accept"),request.get_header("Authorization")))
                return Response()
        tree=ast.parse(TRANSPORT_RAW.decode())
        nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ("api","need")]
        self.assertEqual(sorted(n.name for n in nodes),["api","need"])
        G={"__builtins__":__builtins__,"urllib":urllib,"json":json,"REPOSITORY":HOST.REPOSITORY,
           "os":types.SimpleNamespace(environ={"GITHUB_TOKEN":"pure-test-token"}),"OPENER":Opener()}
        exec(compile(ast.Module(body=nodes,type_ignores=[]),"literal_original_transport_api","exec"),G)
        with self.assertRaisesRegex(RuntimeError,"Response exceeds exact bounded transport"):
            G["api"]("contents/"+RELATIVE+"?ref="+STAGE,1048576)
        records=[]
        result=HOST.staged_input_binding({"OPENER":G["OPENER"],"os":G["os"],"TRANSPORT":records},
                                        RELATIVE,STAGE,HOST.identity(raw),raw)
        self.assertEqual(reads,[1048577,2*len(raw)+16385])
        self.assertEqual(len(requests),2)
        self.assertEqual(requests[0][2],"application/vnd.github+json")
        self.assertEqual(requests[1][2],"application/vnd.github.object+json")
        self.assertEqual(requests[1][3],"Bearer pure-test-token")
        self.assertEqual(requests[-1][0],"https://api.github.com/repos/"+HOST.REPOSITORY+
                         "/contents/"+RELATIVE+"?ref="+STAGE)
        self.assertEqual(result["requests"],1)
        self.assertEqual(result["retries"],0)
        self.assertEqual(len(records),1)

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(StagedTransportRegressions)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    successful=result.wasSuccessful() and result.testsRun==10
    report={"schema":"p196.fixed-five-staged-input-transport-tests.v1",
            "status":"PASS" if successful else "FAIL","expected_tests":10,
            "tests_run":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
            "controller":HOST.identity(Path(args.controller).read_bytes()),
            "transport":HOST.identity(TRANSPORT_RAW),"plan":HOST.identity(Path(args.plan).read_bytes()),
            "network_requests":0,"artifact_requests":0,"native_calls":0,"provider_calls":0}
    with Path(args.report).open("x",encoding="utf-8") as stream:
        json.dump(report,stream,indent=2,sort_keys=True);stream.write("\n")
        stream.flush();os.fsync(stream.fileno())
    raise SystemExit(0 if successful else 1)
