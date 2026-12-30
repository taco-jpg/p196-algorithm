#!/usr/bin/env python3
"""Twelve owned source-seal/controller cases. No Git checkout, HTTP, Lean or official checker."""
import argparse, base64, datetime as dt, hashlib, importlib.util, io, json, os, sys, tempfile, unittest
from pathlib import Path
from unittest import mock
import urllib.error
spec=importlib.util.spec_from_file_location("owned_seal_source",Path(__file__).with_name("seal_source.py"))
s=importlib.util.module_from_spec(spec); spec.loader.exec_module(s)
class Headers(dict):
    def get_content_type(self): return "application/json"
class Response:
    def __init__(self,raw,code=200,url="owned"):
        self.io=io.BytesIO(raw); self.code=self.status=code; self.url=url; self.closed=False
        self.headers=Headers({"Content-Length":str(len(raw)),"Content-Encoding":"identity"})
    def geturl(self): return self.url
    def read(self,n): return self.io.read(n)
    def close(self): self.closed=True; self.io.close()
    def __enter__(self): return self
    def __exit__(self,*_args): self.close()
class Opener:
    def __init__(self,responses): self.responses=list(responses); self.calls=[]
    def open(self,request,timeout):
        self.calls.append((request,timeout))
        value=self.responses.pop(0)
        if isinstance(value,BaseException): raise value
        return value
def context():
    now=dt.datetime(2026,12,24,12,tzinfo=dt.timezone.utc)
    value={"main_before":{"commit":"1"*40,"tree":"2"*40},
      "provider":{"actor":"owned","actor_id":"3","repository_id":"4","owner_id":"5"},
      "not_before_utc":(now-dt.timedelta(minutes=1)).isoformat(),
      "expires_at_utc":(now+dt.timedelta(hours=1)).isoformat()}
    env={"GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_REF":"refs/heads/main","GITHUB_EVENT_NAME":"push",
      "GITHUB_RUN_ATTEMPT":"1","GITHUB_ACTOR":"owned","GITHUB_ACTOR_ID":"3",
      "GITHUB_REPOSITORY_ID":"4","GITHUB_REPOSITORY_OWNER_ID":"5","GITHUB_SHA":"3"*40,"GITHUB_RUN_ID":"123"}
    event={"created":False,"deleted":False,"forced":False,"before":"1"*40,"after":"3"*40,
      "ref":"refs/heads/main","repository":{"full_name":"taco-jpg/p196-algorithm","id":4},"sender":{"id":3}}
    return value,event,env,now
def test_result():
    return {"schema":"p196.full-source-seal.owned-tests.v1","tests_run":12,"passed":12,
       "errors":[],"failures":[],"skipped":[],"complete":True,"native_commands":0}
def phase_files(root,controls,evidence,log=b"owned failure\n",passed=False):
    observed={"event_head":"3"*40,"run_id":"123","candidate":s.CANDIDATE}
    argv=[sys.executable,"-B",str(controls/"final_full_gate.py"),"seal","--root",str(root),
      "--commit",s.CANDIDATE["commit"],"--tree",s.CANDIDATE["tree"],"--output",str(evidence/"final-binding.json")]
    phase={"schema_version":1,"phase":s.PHASE,"argv":argv,"argv_exact":True,"cwd":str(root),
      "timeout_seconds":900,"status":"passed" if passed else "failed","returncode":0 if passed else 1,
      "runner_exit_code":0 if passed else 1,"interruption_signal":None,
      "source":{"status":"git-head-identity",**s.CANDIDATE},
      "run":{"P196_CANDIDATE_COMMIT":s.CANDIDATE["commit"],"P196_CANDIDATE_TREE":s.CANDIDATE["tree"],
             "GITHUB_SHA":"3"*40,"GITHUB_RUN_ID":"123","GITHUB_RUN_ATTEMPT":"1"},
      "log":{"path":s.PHASE+".log","bytes":len(log),"sha256":hashlib.sha256(log).hexdigest(),
             "stream_bytes":len(log),"stream_sha256":hashlib.sha256(log).hexdigest(),
             "finalization":"completed","file_fsync_succeeded":True}}
    files={"bootstrap.json":s.encode({"complete":True,"controls":[{}]*15}),
       "tests.json":s.encode(test_result()),"context.json":b"{}\n",
       s.PHASE+".json":s.encode(phase),s.PHASE+".log":log}
    return files,{"observed":observed,"evidence_path":str(evidence)},phase
class Owned(unittest.TestCase):
    def test01_strict_json(self):
        self.assertEqual(s.parsed(s.encoded({"a":1})),{"a":1})
        for body in (b'{"a":1,"a":2}',b'{"a":NaN}'):
            with self.assertRaises(s.Stop): s.parsed(body)
    def test02_event_identity(self):
        value,event,env,now=context()
        self.assertEqual(s.event_context(value,event,env,now)["candidate"],s.CANDIDATE)
        for key,bad in (("created",True),("forced",True),("deleted",True),("before","4"*40)):
            changed=dict(event); changed[key]=bad
            with self.assertRaises(s.Stop): s.event_context(value,changed,env,now)
        for key,bad in (("GITHUB_RUN_ATTEMPT","2"),("GITHUB_SHA",s.CANDIDATE["commit"]),("GITHUB_REF","refs/heads/other")):
            changed=dict(env); changed[key]=bad
            with self.assertRaises(s.Stop): s.event_context(value,event,changed,now)
    def test03_time_window(self):
        value,event,env,now=context()
        for bad in ((now-dt.timedelta(seconds=1)).isoformat(),(now+dt.timedelta(hours=3)).isoformat(),"2026-12-24T13:00:00"):
            changed=dict(value); changed["expires_at_utc"]=bad
            with self.assertRaises((s.Stop,TypeError)): s.event_context(changed,event,env,now)
    def test04_safe_local_inputs(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); p=root/"a"; p.write_bytes(b"abc")
            self.assertEqual(s.safe_file(p,3),b"abc")
            with self.assertRaises(s.Stop): s.safe_file(p,2)
            link=root/"link"; link.symlink_to(p)
            with self.assertRaises((s.Stop,OSError)): s.safe_file(link,3)
            fifo=root/"fifo"; os.mkfifo(fifo)
            with self.assertRaises(s.Stop): s.safe_file(fifo,3)
            os.link(p,root/"hard")
            with self.assertRaises(s.Stop): s.safe_file(p,3)
    def test05_exact_git_blob_reader(self):
        raw=b"owned source\n"; pin=s.pin(raw)
        obj={"sha":pin["git_blob"],"size":len(raw),"encoding":"base64","content":base64.b64encode(raw).decode()}
        response=Response(s.encoded(obj),url=s.API+pin["git_blob"]); opener=Opener([response])
        receipt={"requests":[]}; reader=s.Reader("owned-token",receipt); reader.opener=opener
        self.assertEqual(reader.get(pin),raw); self.assertEqual(reader.get(pin),raw)
        self.assertEqual(len(opener.calls),1); self.assertTrue(response.closed)
        changed=dict(pin); changed["sha256"]="0"*64
        with self.assertRaises(s.Stop): reader.get(changed)
    def test06_no_redirect_or_retry(self):
        fp=io.BytesIO(b"owned"); error=urllib.error.HTTPError(s.API+"a"*40,302,"owned",{},fp)
        reader=s.Reader("owned-token",{"requests":[]}); reader.opener=Opener([error])
        pin=s.pin(b"owned")
        with self.assertRaises(s.Stop): reader.get(pin)
        self.assertEqual(len(reader.opener.calls),1); self.assertTrue(fp.closed)
        self.assertIsNone(s.NoRedirect().redirect_request(None,None,302,"owned",{}, "https://other.invalid"))
    def test07_original_endpoints_disabled(self):
        client=s.Publisher("x"*24,opener=Opener([]))
        for category in ("metadata_gets","archive_gets","signed_delivery_gets"):
            with self.assertRaises(s.Stop): client.once("GET",s.RUN_URL,category)
        self.assertEqual(client.counts["requests"],0)
        self.assertEqual(client.counts["archive_gets"],0)
        self.assertEqual(client.counts["signed_delivery_gets"],0)
    def test08_publication_custody(self):
        body=b"b3duZWQ="; expected=s.pin(body)
        good=Response(s.encoded({"sha":expected["git_blob"]}),201,s.BLOB_URL)
        client=s.Publisher("x"*24,opener=Opener([good]))
        self.assertEqual(client.post(body,expected),expected["git_blob"])
        self.assertTrue(good.closed); self.assertEqual(client.counts["blob_posts"],1)
        bad=Response(s.encoded({"sha":"0"*40}),201,s.BLOB_URL)
        client=s.Publisher("x"*24,opener=Opener([bad]))
        with self.assertRaises(s.Stop): client.post(body,expected)
        self.assertTrue(bad.closed); self.assertEqual(client.counts["requests"],1)
        client=s.Publisher("x"*24,opener=Opener([urllib.error.URLError("owned transport")]))
        with self.assertRaises(urllib.error.URLError): client.post(body,expected)
        self.assertEqual(client.counts["requests"],1); self.assertEqual(len(client.opener.calls),1)
    def test09_carrier_order_and_whole_identity(self):
        files={"context.json":b"abc","final-binding.json":b"x"*524289}
        rows=s.carrier_plan(files); self.assertEqual(len(rows),3)
        assembled={}
        for row in rows: assembled.setdefault(row["path"],bytearray()).extend(base64.b64decode(s.carrier_bytes(files,row),validate=True))
        self.assertEqual({k:bytes(v) for k,v in assembled.items()},files)
        wrong=dict(files); wrong["context.json"]=b"abd"
        with self.assertRaises(s.Stop): s.carrier_bytes(wrong,rows[0])
        self.assertEqual(rows[-1]["raw_identity"]["bytes"],1)
    def test10_bounded_snapshot(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); files={"context.json":b"{}\n","tests.json":s.encode(test_result())}
            result=s.copy_snapshot(files,root/"snapshot")
            self.assertTrue(result["complete"])
            self.assertEqual(s.safe_file(root/"snapshot"/"context.json",10),b"{}\n")
            with self.assertRaises(s.Stop): s.copy_snapshot(files,root/"snapshot")
            with self.assertRaises(s.Stop): s.copy_snapshot({"../bad":b"x"},root/"next")
            extra=root/"evidence"; extra.mkdir(); (extra/"unexpected").write_bytes(b"x")
            with self.assertRaises(s.Stop): s.collect_files(extra)
    def test11_failed_phase_and_stream_mutation(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); files,context,phase=phase_files(root,root/"controls",root/"evidence")
            result=s.observe_seal(files,root/"controls",context,sys.executable,root)
            self.assertFalse(result["seal_succeeded"]); self.assertIsNone(result["binding"])
            files[s.PHASE+".log"]+=b"x"
            with self.assertRaises(s.Stop): s.observe_seal(files,root/"controls",context,sys.executable,root)
    def test12_owned_decoder_success_and_privacy(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); controls=root/"controls"; controls.mkdir()
            codec=b"import json\ndef decode(raw): return json.loads(raw)\n"
            (controls/"binding_codec.py").write_bytes(codec)
            selected={"binding_codec.py":s.pin(codec)}
            counts={"tracked_files":1,"native_inputs":8185,"mathematical_inputs":8181,"registry_fragments":685,
                    "active_modules":7492,"registered_projects":685,"registered_endpoints":13362}
            binding={"candidate_commit":s.CANDIDATE["commit"],"candidate_tree":s.CANDIDATE["tree"],"main_updated":False,
                     "control_files":{"binding_codec.py":{"bytes":len(codec),"sha256":s.pin(codec)["sha256"]}},
                     "source":{"counts":counts,"registry_sha256":"1"*64}}
            wire=s.encode(binding); log=s.encode({"binding":{"bytes":len(wire),"sha256":s.pin(wire)["sha256"]},
                                                "source":counts,"native_verification":"not-run"})
            files,context,phase=phase_files(root,controls,root/"evidence",log,True); files["final-binding.json"]=wire
            with mock.patch.object(s,"CONTROLS",selected):
                result=s.observe_seal(files,controls,context,sys.executable,root)
                self.assertTrue(result["seal_succeeded"]); self.assertEqual(result["binding"],s.pin(wire))
                phase["source"]["commit"]="0"*40; files[s.PHASE+".json"]=s.encode(phase)
                with self.assertRaises(s.Stop): s.observe_seal(files,controls,context,sys.executable,root)
            token="private-owned-token"
            for raw in (token.encode(),base64.b64encode(token.encode())):
                with self.assertRaises(s.Stop): s.private_output(raw,token)
            wrong=test_result(); wrong["passed"]=11
            with self.assertRaises(s.Stop): s.expected_tests(wrong)
def main():
    ap=argparse.ArgumentParser(); ap.add_argument("--output",required=True); args=ap.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Owned)
    stream=io.StringIO(); result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    raw_output=stream.getvalue(); sys.stderr.write(raw_output)
    value={"schema":"p196.full-source-seal.owned-tests.v1","complete":result.testsRun==12,
      "tests_run":result.testsRun,"passed":result.testsRun-len(result.errors)-len(result.failures)-len(result.skipped),
      "errors":[{"test":str(t),"traceback":v} for t,v in result.errors],
      "failures":[{"test":str(t),"traceback":v} for t,v in result.failures],
      "skipped":[{"test":str(t),"reason":v} for t,v in result.skipped],
      "method_names":unittest.defaultTestLoader.getTestCaseNames(Owned),
      "native_commands":0,"network_requests":0,"qualification":"Owned standard-library cases only; no actual source seal or native execution."}
    body=s.encode(value); s.need(len(body)<=s.MAX_RECORD,"TEST_REPORT_BOUND"); s.write(Path(args.output),body)
    return 0 if result.wasSuccessful() and value["passed"]==12 and value["complete"] else 1
if __name__=="__main__": raise SystemExit(main())
