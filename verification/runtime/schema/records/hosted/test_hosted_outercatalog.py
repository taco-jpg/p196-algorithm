#!/usr/bin/env python3
"""Nineteen owned hosted-adapter cases. No real network or Lean/checker execution."""
import argparse, copy, hashlib, importlib.util, io, json, os, signal, tempfile, time, unittest
from pathlib import Path
from email.message import Message
from unittest import mock
A=None
F=None
D=None
BUNDLE=None

def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m);return m

def fixture_controls():
    policy=copy.deepcopy(A.POLICY)
    p=lambda n:{"bytes":1,"sha256":str(n)*64,"git_blob":str(n)*40}
    before={"commit":"a"*40,"tree":"b"*40}
    inputs={"schema":A.SCHEMA+".inputs","policy":A.pin((json.dumps(policy,indent=2)+"\n").encode()),
            "driver":policy["driver"],"handoff":policy["handoff"],"plan":policy["local_plan"]}
    selected={"schema":A.SCHEMA+".selection","enabled":True,"execution":None,"source":p(1),
              "input":p(2),"source_review":p(3),"grant":p(4),"ownership":p(5),"main_before":before}
    approval={"schema":A.SCHEMA+".root-source-approval","decision":"PASS_SOURCE_ONLY","source":p(1),
              "input":p(2),"owner_agent_id":879,"independent_review":p(6),"native_acceptance":None}
    now=A.utc("2026-01-01T00:00:00Z")
    grant={"schema":A.SCHEMA+".grant","enabled":True,"execution_kind":"github-actions-hosted",
        "source":p(1),"input":p(2),"source_review":p(3),"policy":inputs["policy"],"owner_agent_id":879,
        "local_executor945_authority":None,"runtime_artifact":policy["runtime_artifact"],
        "runtime_gets":policy["runtime_gets"],"proof_commands":policy["proof_commands"],
        "limits":policy["limits"],"permissions":policy["permissions"],"repository_writes":0,
        "activation_limit":1,"run_attempt":1,"historical_object_credit":False,"native_acceptance":None,
        "ownership_at_issue":{"agent_id":879,"receipt":p(5),
                              "fences":{"assembly":1,"transport":2,"organization":3}},
        "issued_at":"2026-01-01T00:00:00Z","not_before":"2026-01-01T00:00:00Z",
        "expires_at":"2026-01-01T06:00:00Z","nonce":"c"*32,"main_before":before}
    env={"GITHUB_SHA":"d"*40,"GITHUB_REPOSITORY":policy["repository"],
         "GITHUB_REPOSITORY_ID":str(policy["repository_id"]),"GITHUB_ACTOR_ID":str(policy["actor_id"]),
         "GITHUB_RUN_ATTEMPT":"1","GITHUB_REF":"refs/heads/main","GITHUB_EVENT_NAME":"push",
         "GITHUB_WORKFLOW_SHA":"d"*40,"GITHUB_RUN_ID":"123456",
         "GITHUB_WORKFLOW_REF":policy["repository"]+"/"+policy["workflow_path"]+"@refs/heads/main"}
    event={"before":before["commit"],"after":env["GITHUB_SHA"],"created":False,"deleted":False,"forced":False,
           "ref":"refs/heads/main","repository":{"id":policy["repository_id"],"full_name":policy["repository"]},
           "sender":{"id":policy["actor_id"]}}
    return policy,inputs,selected,approval,grant,event,env,now

class Response:
    def __init__(self,raw,code=200,url="",location=None):
        self.stream=io.BytesIO(raw);self.code=code;self.url=url;self.closed=False
        self.headers=Message();self.headers["Content-Length"]=str(len(raw))
        self.headers["Content-Encoding"]="identity"
        if location is not None:self.headers["Location"]=location
    def read(self,n):return self.stream.read(n)
    def geturl(self):return self.url
    def close(self):self.closed=True;self.stream.close()

class Opener:
    def __init__(self,items):self.items=list(items);self.requests=[];self.responses=[]
    def open(self,request,timeout):
        self.requests.append(request)
        if not self.items:raise AssertionError("unexpected request")
        item=self.items.pop(0)
        if isinstance(item,BaseException):raise item
        self.responses.append(item);return item

def runtime_metadata():
    run={"id":F.TARGET["run_id"],"run_attempt":1,"status":"completed","conclusion":"success",
         "head_sha":"e"*40,"head_branch":"owned-tools-history",
         "repository":{"id":F.REPOSITORY_ID},"head_repository":{"id":F.REPOSITORY_ID}}
    artifact={"id":F.TARGET["artifact_id"],"name":F.TARGET["artifact_name"],
        "size_in_bytes":F.TARGET["archive"]["bytes"],"expired":False,
        "digest":"sha256:"+F.TARGET["archive"]["sha256"],"url":F.ARTIFACT_URL,
        "archive_download_url":F.ZIP_URL,"workflow_run":{"id":F.TARGET["run_id"],
            "head_sha":run["head_sha"],"head_branch":run["head_branch"],
            "repository_id":F.REPOSITORY_ID,"head_repository_id":F.REPOSITORY_ID}}
    return run,artifact


def census_infos(R):
    result=[]
    for row in R.ZIP_CENSUS:
        item=R.zipfile.ZipInfo(row[0]);item.orig_filename=row[1]
        item.create_system=row[4];item.create_version=row[5];item.extract_version=row[6]
        item.flag_bits=row[7];item.compress_type=row[8];item.file_size=row[9]
        item.compress_size=row[10];item.CRC=row[11];item.header_offset=row[12]
        item.external_attr=row[13];item.internal_attr=row[14]
        item.extra=b"";item.comment=b"";result.append(item)
    return result

def owned_zip_selection(R,root,corrupt=False,bad_ancillary=False):
    import stat,types,zipfile
    payload={row[0]:("owned synthetic "+row[0]).encode() for row in R.ZIP_CENSUS}
    wire=io.BytesIO()
    with zipfile.ZipFile(wire,"w",compression=zipfile.ZIP_STORED) as archive:
        for row in R.ZIP_CENSUS:archive.writestr(row[0],payload[row[0]])
    raw=wire.getvalue()
    if corrupt:
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            item=archive.getinfo("export_receipt.json")
            at=item.header_offset+30+len(item.filename.encode())+len(item.extra)
        changed=bytearray(raw);changed[at]^=1;raw=bytes(changed)
    real=zipfile.ZipFile(io.BytesIO(raw));infos=real.infolist()
    expected=[R.zip_census_row(item) for item in infos]
    if bad_ancillary:infos[0].CRC^=1
    opened=[]
    class SelectedOnly:
        comment=b""
        def __enter__(self):return self
        def __exit__(self,*args):real.close()
        def infolist(self):return infos
        def open(self,item,mode):
            if item.filename not in R.SELECTED_RUNTIME_MEMBERS:
                raise AssertionError("ancillary member was opened")
            opened.append(item.filename);return real.open(item,mode)
    fake=mock.Mock()
    fake.lstat.return_value=types.SimpleNamespace(st_mode=stat.S_IFREG|0o600,
        st_nlink=1,st_uid=os.getuid(),st_size=563141676)
    original_sha=R.sha
    def selected_sha(path):
        return "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8" if path is fake else original_sha(path)
    with mock.patch.dict(os.environ,{"P196_RUNTIME_ZIP":"owned-synthetic-runtime.zip"},clear=False),\
         mock.patch.object(R,"Path",return_value=fake),mock.patch.object(R,"sha",side_effect=selected_sha),\
         mock.patch.object(R.zipfile,"ZipFile",return_value=SelectedOnly()),\
         mock.patch.object(R,"ZIP_CENSUS",expected):
        if corrupt or bad_ancillary:
            error=zipfile.BadZipFile if corrupt else AssertionError
            with unittest.TestCase().assertRaises(error):R.verified_zip_members()
            if bad_ancillary:assert opened==[]
            else:assert opened==["export_receipt.json"]
            return
        observed=R.verified_zip_members()
    assert opened==list(R.SELECTED_RUNTIME_MEMBERS)
    assert sorted(p.name for p in R.DOWNLOAD.iterdir())==sorted(R.SELECTED_RUNTIME_MEMBERS)
    for row in observed:
        assert (R.DOWNLOAD/row["name"]).read_bytes()==payload[row["name"]]
        assert row["complete_crc_checked"] is True
        assert row["sha256"]==hashlib.sha256(payload[row["name"]]).hexdigest()

class HostedTests(unittest.TestCase):
    def call(self,values=None):
        return A.validate_controls(*(values or fixture_controls()))

    def test_01_fresh_hosted_positive_and_local945_denied(self):
        self.assertEqual(self.call()["kind"],"github-actions-hosted")
        for mutate in (lambda g:g.update(execution_kind="local-owned-processes"),
                       lambda g:g.update(owner_agent_id=945),
                       lambda g:g.update(local_executor945_authority={"enabled":True}),
                       lambda g:g.update(enabled=False)):
            v=fixture_controls();mutate(v[4])
            with self.assertRaises(A.Refusal):self.call(v)

    def test_02_event_identity_before_creation_and_attempt(self):
        for key,value in (("GITHUB_ACTOR_ID","0"),("GITHUB_RUN_ATTEMPT","2"),
                          ("GITHUB_REF","refs/heads/other"),("GITHUB_WORKFLOW_SHA","f"*40),
                          ("GITHUB_SHA","a"*40)):
            v=fixture_controls();v[6][key]=value
            with self.assertRaises(A.Refusal):self.call(v)
        for key,value in (("created",True),("forced",True),("deleted",True),("before","f"*40)):
            v=fixture_controls();v[5][key]=value
            with self.assertRaises(A.Refusal):self.call(v)

    def test_03_current_pins_limits_ownership_and_deadline(self):
        for change in (lambda v:v[4]["limits"].update(wall_seconds=1201),
                       lambda v:v[4]["proof_commands"].update(total=50),
                       lambda v:v[4].update(expires_at="2026-01-01T05:00:00Z"),
                       lambda v:v[4].update(expires_at="2026-01-01T09:00:00Z"),
                       lambda v:v[4]["ownership_at_issue"]["fences"].update(transport=0),
                       lambda v:v[3].update(decision="PENDING"),
                       lambda v:v[2].update(source_review=None)):
            values=fixture_controls();change(values)
            with self.assertRaises(A.Refusal):self.call(values)
        p=A.POLICY["limits"]
        self.assertLess(p["aggregate_wall_seconds"],62055)
        self.assertLess(p["aggregate_wall_seconds"]+p["finalization_seconds"],p["execution_step_minutes"]*60)
        self.assertLess(sum(p[k] for k in ("bootstrap_step_minutes","execution_step_minutes",
            "seal_step_minutes","upload_step_minutes")),p["job_timeout_minutes"])
        class Blocked:
            deadline=time.monotonic()+0.02
            def execute(self):time.sleep(0.5);raise AssertionError("phase alarm did not interrupt")
        handler=signal.getsignal(signal.SIGALRM);timer=signal.getitimer(signal.ITIMER_REAL)
        with self.assertRaisesRegex(A.Refusal,"RUNTIME_FETCH_DEADLINE"):
            A.run_fetch(Blocked(),time.monotonic()+1)
        self.assertEqual(signal.getsignal(signal.SIGALRM),handler)
        self.assertEqual(signal.getitimer(signal.ITIMER_REAL),timer)

    def test_04_exact_prior_cases_do_not_become_native_acceptance(self):
        raw=(BUNDLE/"prior-fixture-evidence.json").read_bytes()
        self.assertEqual(A.verify_prior_cases(raw)["status"],"PASS_UNCHANGED_LIBRARY_ONLY")
        v=json.loads(raw);record=next(x for x in v["records"] if x["path"]=="phases/owned-fixtures.result.json")
        outcome=json.loads(record["complete_utf8"]);outcome["exit_code"]=1
        record["complete_utf8"]=json.dumps(outcome)+"\n";record["identity"]=A.pin(record["complete_utf8"].encode())
        with self.assertRaises(A.Refusal):A.verify_prior_cases(json.dumps(v).encode())

    def test_05_fixed_runtime_metadata_and_no_zip_before_authentication(self):
        run,artifact=runtime_metadata()
        self.assertEqual(F.verify_run(run)["id"],F.TARGET["run_id"])
        F.verify_artifact(artifact,F.verify_run(run))
        for value,key in ((run,"id"),(artifact,"id")):
            bad=copy.deepcopy(value);bad[key]+=1
            with self.assertRaises(F.Stop):
                F.verify_run(bad) if value is run else F.verify_artifact(bad,F.verify_run(run))
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/"evidence").mkdir()
            bad=dict(run,id=1)
            opener=Opener([Response(json.dumps(bad).encode(),url=F.RUN_URL)])
            reader=F.RuntimeFetch("owned-synthetic-token-000000",{"fixture":True},D,root,root/"evidence",
                                  time.monotonic()+10,opener=opener)
            with self.assertRaises(F.Stop):reader.execute()
            self.assertEqual(reader.counts["metadata_gets"],1)
            self.assertEqual(reader.counts["archive_gets"],0)
            self.assertTrue(all(r.closed for r in opener.responses))

    def test_06_complete_streamed_archive_hash_and_overflow(self):
        payload=b"owned runtime archive bytes"
        target=copy.deepcopy(F.TARGET);target["archive"]={"bytes":len(payload),"sha256":hashlib.sha256(payload).hexdigest()}
        with mock.patch.object(F,"TARGET",target):
            for data,success in ((payload,True),(payload+b"x",False),(payload[:-1]+b"x",False)):
                with tempfile.TemporaryDirectory() as directory:
                    root=Path(directory);(root/"evidence").mkdir()
                    reader=F.RuntimeFetch("owned-synthetic-token-000000",{},D,root,root/"evidence",time.monotonic()+10,
                                          opener=Opener([]))
                    response=Response(data)
                    if success:
                        path=reader.stream_archive(response,{})
                        self.assertEqual(path.read_bytes(),payload)
                        self.assertEqual(reader.archive_identity,A.pin(payload))
                    else:
                        with self.assertRaises(F.Stop):reader.stream_archive(response,{})
                    self.assertFalse(reader.complete)

    def test_07_redirect_auth_strip_close_counts_and_unknown(self):
        payload=b"owned runtime";target=copy.deepcopy(F.TARGET)
        target["archive"]={"bytes":len(payload),"sha256":hashlib.sha256(payload).hexdigest()}
        signed="https://owned-test.blob.core.windows.net/runtime?fixture=1"
        with mock.patch.object(F,"TARGET",target),tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/"evidence").mkdir();run,artifact=runtime_metadata()
            opener=Opener([Response(json.dumps(run).encode(),url=F.RUN_URL),
                Response(json.dumps(artifact).encode(),url=F.ARTIFACT_URL),
                Response(b"",302,F.ZIP_URL,signed),Response(payload,200,signed)])
            reader=F.RuntimeFetch("owned-synthetic-token-000000",{},D,root,root/"evidence",time.monotonic()+10,opener=opener)
            self.assertEqual(reader.execute().read_bytes(),payload)
            self.assertEqual([r.get_header("Authorization") is not None for r in opener.requests],[True,True,True,False])
            self.assertTrue(reader.complete and all(r.closed for r in opener.responses))
            self.assertEqual(reader.counts["requests"],4)
            self.assertNotIn("owned-synthetic-token",json.dumps(reader.receipt()))
            self.assertNotIn("fixture=1",json.dumps(reader.receipt()))
            with self.assertRaises(F.Stop):reader.once(F.ZIP_URL,"archive_gets")
        for url in ("http://owned-test.blob.core.windows.net/a","https://u:p@owned-test.blob.core.windows.net/a",
                    "https://example.org/a","https://owned-test.blob.core.windows.net/a#frag"):
            with self.assertRaises(F.Stop):F.delivery_url(url)
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/"evidence").mkdir()
            reader=F.RuntimeFetch("owned-synthetic-token-000000",{},D,root,root/"evidence",time.monotonic()+10,
                                  opener=Opener([OSError("synthetic")]))
            with self.assertRaises(OSError):reader.execute()
            self.assertEqual(reader.counts["metadata_gets"],1)
            self.assertEqual(reader.http[0]["outcome"],"SENT_RESPONSE_UNKNOWN")

    def test_08_zip_before_extraction_manifest_bounds_no_version_process(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);bad=root/"bad.zip";bad.write_bytes(b"not the pinned archive")
            with mock.patch.dict(os.environ,{"RUNNER_TEMP":str(root),"P196_RUNTIME_DOWNLOAD":str(root/"members"),
                                             "P196_RUNTIME_ZIP":str(bad)},clear=False):
                R=load(BUNDLE/"restore_runtime.py","owned_runtime_restore")
                with mock.patch.object(R.zipfile,"ZipFile",side_effect=AssertionError("must not extract")) as extraction:
                    with self.assertRaises(AssertionError):R.verified_zip_members()
                    self.assertFalse(extraction.called)
                for name in ("../a","/runtime/a","runtime/../a","runtime/P196/a","runtime/.git/a"):
                    with self.assertRaises(AssertionError):R.safe_relative(name)
                receipt={"file_records":32769,"bundle_bytes":1}
                with self.assertRaises(AssertionError):R.bounded_manifest(receipt,{"files":[]},bad)
                self.assertFalse(hasattr(R,"subprocess"))

    def test_09_complete_output_manifest_checks_stream_joins(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);work=root/"p196-hosted-outercatalog-output";work.mkdir(mode=0o700)
            stream=work/"one.stdout";stream.write_bytes(b"complete")
            terminal={"status":"FAILED_NO_ACCEPTANCE","phases":[{"streams":{"stdout":{
                "path":str(stream),"identity":A.pin(b"complete")}}}]}
            (work/"RESULT.json").write_text(json.dumps(terminal))
            with mock.patch.dict(os.environ,{"RUNNER_TEMP":str(root)},clear=False),\
                 mock.patch.object(A.resource,"setrlimit"),mock.patch.object(A.signal,"setitimer"),\
                 mock.patch.object(A.signal,"signal"),mock.patch("sys.stdout",new_callable=io.StringIO):
                self.assertEqual(A.seal(str(BUNDLE)),0)
            manifest=json.loads((work/"OUTPUT-INVENTORY.json").read_bytes())
            self.assertEqual(manifest["authenticated_recorded_streams"][0]["identity"],A.pin(b"complete"))
            self.assertEqual(manifest["result_status"],"FAILED_NO_ACCEPTANCE")
            (work/"OUTPUT-INVENTORY.json").unlink();stream.write_bytes(b"changed")
            with mock.patch.dict(os.environ,{"RUNNER_TEMP":str(root)},clear=False),\
                 mock.patch.object(A.resource,"setrlimit"),mock.patch.object(A.signal,"setitimer"),\
                 mock.patch.object(A.signal,"signal"):
                with self.assertRaises(A.Refusal):A.seal(str(BUNDLE))

    def test_10_invalid_event_stops_before_hosted_claim_or_network(self):
        selected=json.loads((BUNDLE/"selection.json").read_bytes())
        head="7"*40
        event={"before":selected["main_before"]["commit"],"after":head,"created":False,"deleted":False,
               "forced":False,"ref":"refs/heads/main","repository":{"id":A.POLICY["repository_id"],
               "full_name":A.POLICY["repository"]},"sender":{"id":A.POLICY["actor_id"]}}
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);event_path=root/"event.json";event_path.write_text(json.dumps(event))
            env={"RUNNER_TEMP":str(root),"GITHUB_EVENT_PATH":str(event_path),"GITHUB_SHA":head,
                "GITHUB_ACTOR_ID":"0","GITHUB_REPOSITORY":A.POLICY["repository"],
                "GITHUB_REPOSITORY_ID":str(A.POLICY["repository_id"]),"GITHUB_RUN_ATTEMPT":"1",
                "GITHUB_REF":"refs/heads/main","GITHUB_EVENT_NAME":"push","GITHUB_WORKFLOW_SHA":head,
                "GITHUB_WORKFLOW_REF":A.POLICY["repository"]+"/"+A.POLICY["workflow_path"]+"@refs/heads/main",
                "GITHUB_RUN_ID":"123456","P196_SELECTION_SHA256":A.pin((BUNDLE/"selection.json").read_bytes())["sha256"]}
            with mock.patch.dict(os.environ,env,clear=True):
                with self.assertRaises(A.Refusal):A.execute(str(BUNDLE))
            self.assertFalse((root/"p196-hosted-outercatalog-output").exists())
            self.assertFalse((root/"p196-hosted-outercatalog-download").exists())

    def runtime_module(self,root):
        with mock.patch.dict(os.environ,{"RUNNER_TEMP":str(root),
             "P196_RUNTIME_DOWNLOAD":str(root/"members"),
             "P196_RUNTIME_ZIP":str(root/"runtime.zip")},clear=False):
            return load(BUNDLE/"restore_runtime.py","owned_exact_census_restore")

    def test_11_exact_eighteen_census_selects_same_three(self):
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory));infos=census_infos(R)
            selected=R.verified_runtime_census(infos)
            self.assertEqual(len(infos),18)
            self.assertEqual([x.filename for x in selected],
                ["export_receipt.json","runtime.tar.gz","runtime_manifest.json"])
            self.assertEqual(R.ZIP_CENSUS_BASIS["git_blob"],"3885944ff2f1d5d7b33ceadada67783b89c1e707")
            self.assertEqual(sum(x.file_size for x in infos if x.filename!="runtime.tar.gz"),2025229)

    def test_12_census_cardinality_order_duplicate_and_path_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory))
            for mutate in (lambda x:x.pop(),lambda x:x.append(copy.copy(x[0])),
                lambda x:x.reverse(),lambda x:x.__setitem__(1,copy.copy(x[0])),
                lambda x:setattr(x[0],"filename","../catalog-check.log"),
                lambda x:setattr(x[0],"orig_filename","catalog-check.log\0other"),
                lambda x:setattr(x[0],"filename","catalog-check.log/")):
                infos=census_infos(R);mutate(infos)
                with self.assertRaises(AssertionError):R.verified_runtime_census(infos)

    def test_13_every_declared_central_metadata_field_is_bound(self):
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory))
            for field in ("create_system","create_version","extract_version","flag_bits",
                "compress_type","file_size","compress_size","CRC","header_offset",
                "external_attr","internal_attr"):
                infos=census_infos(R);setattr(infos[0],field,getattr(infos[0],field)^1)
                with self.assertRaises(AssertionError):R.verified_runtime_census(infos)
            for field in ("extra","comment"):
                infos=census_infos(R);setattr(infos[0],field,b"changed")
                with self.assertRaises(AssertionError):R.verified_runtime_census(infos)
            infos=census_infos(R);infos[0].external_attr=(0o120777<<16)
            with self.assertRaises(AssertionError):R.verified_runtime_census(infos)

    def test_14_owned_zip_only_three_members_are_opened_and_copied(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);owned_zip_selection(self.runtime_module(root),root)

    def test_15_selected_crc_failure_remains_a_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);owned_zip_selection(self.runtime_module(root),root,corrupt=True)

    def test_16_ancillary_census_rejection_precedes_any_member_open(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);owned_zip_selection(self.runtime_module(root),root,bad_ancillary=True)

    def test_17_complete_authenticated_manifest_all_5145_rows(self):
        raw=(BUNDLE/"runtime-export-manifest.json").read_bytes()
        self.assertEqual(A.pin(raw),{"bytes":1755326,
            "sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9",
            "git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431"})
        manifest=json.loads(raw)
        self.assertEqual(len(manifest["files"]),5145)
        self.assertEqual({kind:sum(row["type"]==kind for row in manifest["files"])
                          for kind in ("file","directory","symlink")},
                         {"file":4672,"directory":461,"symlink":12})
        receipt={"file_records":5145,"bundle_bytes":561113965}
        bundle=mock.Mock();bundle.stat.return_value=mock.Mock(st_size=561113965)
        original=copy.deepcopy(manifest)
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory))
            self.assertEqual(R.bounded_manifest(receipt,manifest,bundle),1832847521)
        self.assertEqual(manifest,original)
        self.assertEqual((BUNDLE/"runtime-export-manifest.json").read_bytes(),raw)
        links=[row for row in manifest["files"] if row["type"]=="symlink"]
        self.assertTrue(all("mode" not in row for row in links))
        self.assertTrue(any(row["source_target"]!=row["target"] for row in links))

    def test_18_regular_modes_still_required_and_bounded(self):
        rows=[
            {"path":"runtime/owned","source":"/owned","type":"directory","mode":0o755},
            {"path":"runtime/owned/file","source":"/owned/file","type":"file",
             "mode":0o644,"bytes":1,"sha256":"a"*64}]
        receipt={"file_records":1,"bundle_bytes":1}
        bundle=mock.Mock();bundle.stat.return_value=mock.Mock(st_size=1)
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory))
            for row in rows:
                missing=copy.deepcopy(row);del missing["mode"]
                with self.assertRaises(KeyError):
                    R.bounded_manifest(receipt,{"files":[missing]},bundle)
                for value in (True,None,"644",-1,0o1000):
                    bad=copy.deepcopy(row);bad["mode"]=value
                    with self.assertRaises(AssertionError):
                        R.bounded_manifest(receipt,{"files":[bad]},bundle)
                self.assertEqual(R.bounded_manifest(receipt,{"files":[row]},bundle),
                                 1 if row["type"]=="file" else 0)

    def test_19_symlink_shape_and_target_are_strict_without_mode_fabrication(self):
        row={"path":"runtime/toolchain/lib/owned.so","source":"/owned/source.so",
             "source_target":"source-chain.so","target":"owned-real.so","type":"symlink"}
        receipt={"file_records":1,"bundle_bytes":1}
        bundle=mock.Mock();bundle.stat.return_value=mock.Mock(st_size=1)
        with tempfile.TemporaryDirectory() as directory:
            R=self.runtime_module(Path(directory))
            before=copy.deepcopy(row)
            self.assertEqual(R.bounded_manifest(receipt,{"files":[row]},bundle),0)
            self.assertEqual(row,before);self.assertNotIn("mode",row)
            for target in ("","/outside","../outside",".","a//b","a/../b",
                           "bad\0target","x"*4097,".git/config","P196/Proof"):
                bad=copy.deepcopy(row);bad["target"]=target
                with self.assertRaises(AssertionError):
                    R.bounded_manifest(receipt,{"files":[bad]},bundle)
            for mutation in (lambda r:r.update(mode=0o777),
                lambda r:r.pop("source_target"),lambda r:r.update(source=None),
                lambda r:r.update(source_target=""),lambda r:r.update(target=7)):
                bad=copy.deepcopy(row);mutation(bad)
                with self.assertRaises(AssertionError):
                    R.bounded_manifest(receipt,{"files":[bad]},bundle)


def main():
    global A,F,D,BUNDLE
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--bundle",required=True);parser.add_argument("--out",required=True)
    args=parser.parse_args();BUNDLE=Path(args.bundle).resolve(strict=True)
    inputs=json.loads((BUNDLE/"inputs.json").read_bytes())
    A=load(BUNDLE/"hosted_outercatalog.py","owned_hosted_adapter")
    for name in ("hosted_outercatalog.py","fetch_runtime.py","restore_runtime.py","test_hosted_outercatalog.py"):
        if A.pin((BUNDLE/name).read_bytes())!=inputs["files"][name]:raise RuntimeError("owned input pin")
    D=load(BUNDLE/"outercatalog_driver.py","owned_reviewed_library");A.D=D
    F=load(BUNDLE/"fetch_runtime.py","owned_runtime_reader")
    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(HostedTests))
    out={"schema":A.SCHEMA+".owned-tests","status":"PASS" if result.wasSuccessful() and result.testsRun==19 and not result.skipped else "FAIL",
         "tests":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),"skips":len(result.skipped),
         "adapter_tests":inputs["files"]["test_hosted_outercatalog.py"],"native_execution":False,
         "real_network_requests":0,"synthetic_grants_are_owned_test_fixtures_only":True}
    D.write_new(Path(args.out),D.encoded(out));print(D.encoded(out).decode(),end="",flush=True)
    return 0 if out["status"]=="PASS" else 1
if __name__=="__main__":raise SystemExit(main())
