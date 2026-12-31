#!/usr/bin/env python3
"""48 owned offline fixtures retaining all forty predecessor cases and eight reconciliation joins."""
import argparse, base64, copy, io, json, math, os, stat, struct, sys, tempfile, unittest, urllib.request, zipfile
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).resolve().parent))
import recover_public_inspection as P
HERE=Path(__file__).resolve().parent
CONFIG=P.parsed(P.regular(HERE/"configuration.json",32768))
NAMES=("configuration.json","recover_public_inspection.py","test_public_inspection.py")
def files():return {n:P.identity(P.regular(HERE/n,131072)) for n in NAMES}
def control():
    return {"schema":P.SCHEMA+".Root-INPUT.v1","status":"ROOT_AUTHORIZED_SINGLE_DATA_ONLY_ACQUISITION",
      "original":CONFIG["original"],"files":files(),"current_owner":None,"production_INPUT":None,"native_acceptance":False,
      "activation":{"ref":CONFIG["activation_ref"],"workflow_path":CONFIG["workflow_path"],"workflow_name":CONFIG["workflow_name"],
         "job":"custody","parent":CONFIG["activation_parent"],"actor":"fixture-owner","actor_id":"12345"},
      "acquisition":{"artifact_metadata_gets":1,"original_ZIP_gets":1,"signed_storage_gets":1,"original_prior_requests":0,
         "automatic_retry":False,"native_execution":False,"not_before":"2026-12-31T00:00:00Z","expires":"2026-12-31T04:00:00Z"},
      "publication":{"mode":"CREATE_DETACHED_CUSTODY_COMMIT_ONLY","ref_writes":0,"ordered_parents":[CONFIG["custody_parent"]],
         "author":{"name":"fixture-owner","email":"fixture@example.invalid","date":"2026-12-31T00:00:00Z"},
         "message":"Preserve artifact "+str(CONFIG["original"]["artifact_id"])+" DATA fixture"}}
def event(c):
    a=c["activation"];head="3"*40
    env={"GITHUB_EVENT_NAME":"push","GITHUB_RUN_ATTEMPT":"1","GITHUB_REF":a["ref"],"GITHUB_JOB":"custody",
      "GITHUB_REPOSITORY":CONFIG["repository"],"GITHUB_REPOSITORY_ID":str(CONFIG["repository_id"]),
      "GITHUB_REPOSITORY_OWNER_ID":str(CONFIG["repository_owner_id"]),"GITHUB_ACTOR":a["actor"],"GITHUB_ACTOR_ID":a["actor_id"],
      "GITHUB_WORKFLOW":a["workflow_name"],"GITHUB_WORKFLOW_SHA":head,"GITHUB_SHA":head,
      "GITHUB_WORKFLOW_REF":CONFIG["repository"]+"/"+a["workflow_path"]+"@"+a["ref"],"GITHUB_RUN_ID":"1234567"}
    body={"before":a["parent"]["commit"],"after":head,"ref":a["ref"],"forced":False,"deleted":False,"created":False,
          "repository":{"full_name":CONFIG["repository"],"id":CONFIG["repository_id"]},"sender":{"id":int(a["actor_id"])}}
    return env,body
def cases(c,producer):
    return {"schema":P.SCHEMA+".owned-cases.v1","status":"PASS","expected":48,"run":48,"failed":0,"skipped":0,
      "original_endpoint_requests":0,"native_execution":False,"source_files":c["files"],"producer":producer,
      "cases":[{"name":name,"status":"PASS"} for name in unittest.defaultTestLoader.getTestCaseNames(Owned)]}
class Response(io.BytesIO):
    def __init__(self,raw,code=200,headers=None):
        super().__init__(raw);self.code=code;self.headers=headers or {}
class Opener:
    def __init__(self,responses):self.responses=list(responses);self.requests=[]
    def open(self,request,timeout):
        self.requests.append(request);item=self.responses.pop(0)
        if isinstance(item,BaseException):raise item
        return item

def legacy_fixture_config():
    c=copy.deepcopy(CONFIG)
    c["inspection"]=json.loads("{\"kind\":\"repository-unittest-failure\",\"target\":{\"commit\":\"0c056ffb427b5e455e8a03db315694fc68e565f7\",\"tree\":\"e3ddde4fb243ddd815100a1f711a7f479b5a471c\"},\"runner_status\":\"FAILED\",\"commands\":10,\"phase_labels\":[\"001-selected-head\",\"002-selected-tree\",\"003-initial-clean\",\"004-before-tree-inventory\",\"005-repository-unittest-discovery\",\"006-after-private-index\",\"007-after-stage-working-copy\",\"008-after-write-tree\",\"009-after-exact-diff\",\"010-after-tree-inventory\"],\"failed_phase\":\"005-repository-unittest-discovery\",\"failure\":\"PROCESS_NONZERO\",\"exit_code\":1,\"argv_tail\":[\"-B\",\"-m\",\"unittest\",\"discover\",\"-s\",\"tools\",\"-p\",\"test_*.py\",\"-v\"],\"phase_limits\":{\"cpu_seconds\":1200,\"wall_seconds\":1800,\"address_space_bytes\":8589934592,\"stack_bytes\":67108864,\"affinity_count\":1,\"stream_bytes_combined\":67108864},\"stale_rows\":0,\"undeclared_current_files\":null,\"count_qualification\":\"No map inspection was performed by this original command. Stale-row archive entries must be zero. Unittest case/error counts remain unknown until the complete original stdout/stderr is recovered; no case count is inferred from exit status.\"}")
    c["required_regular_members"]=["result.json","after.index","controller-exception.txt"]
    c["selected_reports"]=c["required_regular_members"][:1]+["controller-exception.txt"]+[
        "phases/"+label+"."+suffix for label in c["inspection"]["phase_labels"]
        for suffix in ("started.json","result.json","stdout","stderr")]
    c["exact_member_identities"]={"result.json":CONFIG["exact_member_identities"]["result.json"]}
    return c

def toy_zip(directory,extras=(),compression=zipfile.ZIP_STORED):
    c=legacy_fixture_config();c["inspection"]["stale_rows"]=0;c["inspection"]["commands"]=2
    c["inspection"]["phase_labels"]=["001-first","002-second"]
    names=list(c["required_regular_members"])
    names += ["phases/"+label+"."+suffix for label in c["inspection"]["phase_labels"]
              for suffix in ("started.json","result.json","stdout","stderr")]
    c["selected_reports"]=[name for name in names if name!="after.index"]
    bodies={name:("body:"+name).encode() for name in names}
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,"w",compression=compression) as z:
        for name,raw in bodies.items():z.writestr(name,raw)
        for name,raw in extras:z.writestr(name,raw)
    raw=buffer.getvalue();path=Path(directory)/"toy.zip";P.fresh(path,raw)
    c["original"]["bytes"]=len(raw);c["original"]["sha256"]=P.identity(raw)["sha256"]
    c["original"]["regular_members"]=len(bodies)
    c["exact_member_identities"]={k:P.identity(bodies[k]) for k in c["exact_member_identities"]}
    return c,path,raw,bodies

class GitNetwork:
    def __init__(self,directory):
        self.limits=copy.deepcopy(CONFIG["limits"]);self.limits["post_spacing_milliseconds"]=0
        self.output=Path(directory);self.token="fixture-token-not-a-real-credential";self.blobs={};self.rows=[];self.calls=[]
        self.fault=None;self.commit=None
    def journal(self,row):pass
    def json(self,kind,key,method,url,data=None,expected=200,cap=None):
        self.calls.append((kind,key));value={}
        if kind=="blob_posts":
            raw=base64.b64decode(data["content"],validate=True);pin=P.identity(raw);self.blobs[pin["git_blob"]]=raw
            value={"sha":"0"*40 if self.fault=="bad-ack" else pin["git_blob"]}
        elif kind=="blob_gets":
            raw=self.blobs[key];pin=P.identity(raw)
            if self.fault=="corrupt-readback":raw=b"x"+raw[1:]
            value={"sha":key,"size":pin["bytes"],"encoding":"base64","content":base64.b64encode(raw).decode()}
            if self.fault=="bool-size":value["size"]=True
        elif kind=="tree_posts":
            self.rows=copy.deepcopy(data["tree"]);value={"sha":P.tree_hash(self.rows)}
        elif kind=="tree_gets":
            rows=copy.deepcopy(self.rows)
            if self.fault=="tree-row":rows[0]["sha"]="0"*40
            value={"sha":key,"truncated":self.fault=="truncated-tree","tree":rows}
        elif kind=="commit_posts":
            self.commit={"sha":"4"*40,"tree":{"sha":data["tree"]},"parents":[{"sha":v} for v in data["parents"]],
                         "author":data["author"],"committer":data["committer"],"message":data["message"]}
            value={"sha":self.commit["sha"]}
        elif kind=="commit_gets":
            value=copy.deepcopy(self.commit)
            if self.fault=="commit-parent":value["parents"][0]["sha"]="0"*40
        else:raise AssertionError("Unexpected fixture request kind")
        return value,P.encoded(value)
class Owned(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.d=Path(self.temp.name)
    def tearDown(self):self.temp.cleanup()
    def reject(self,fn,*args):
        with self.assertRaises((P.Refuse,ValueError,KeyError,FileExistsError,zipfile.BadZipFile)):fn(*args)
    def test01_duplicate_json_and_nonfinite_refuse(self):
        self.reject(P.parsed,b'{"a":1,"a":2}');self.reject(P.parsed,b'{"a":NaN}')
        self.assertEqual(P.parsed(b'{"a":[1,2]}'),{"a":[1,2]})
    def test02_complete_current_source_and_control(self):
        c,before=P.source_scope(P.regular(HERE/"configuration.json",32768),files())
        self.assertEqual(c,CONFIG);self.assertEqual(before,files())
        x=control();raw=P.encoded(x);self.assertEqual(P.control_scope(raw,P.identity(raw),CONFIG,P.timestamp("2026-12-31T01:00:00Z")),x)
    def test03_prior_requests_boolean_counts_and_native_refuse(self):
        for key,value in (("original_prior_requests",1),("original_prior_requests",False),("original_ZIP_gets",True),("native_execution",True)):
            x=control();x["acquisition"][key]=value;raw=P.encoded(x)
            self.reject(P.control_scope,raw,P.identity(raw),CONFIG,P.timestamp("2026-12-31T01:00:00Z"))
    def test04_expired_or_oversized_grant_refuses(self):
        x=control();raw=P.encoded(x);self.reject(P.control_scope,raw,P.identity(raw),CONFIG,P.timestamp("2026-12-31T04:00:00Z"))
        x["acquisition"]["expires"]="2027-01-01T00:00:00Z";raw=P.encoded(x)
        self.reject(P.control_scope,raw,P.identity(raw),CONFIG,P.timestamp("2026-12-31T01:00:00Z"))
    def test05_exact_event_and_changed_actor(self):
        x=control();env,body=event(x);self.assertEqual(P.event_scope(x,CONFIG,env,body)["head"],"3"*40)
        env["GITHUB_ACTOR"]="wrong";self.reject(P.event_scope,x,CONFIG,env,body)
    def test06_retry_wrong_ref_and_forced_event_refuse(self):
        x=control()
        for key,value in (("GITHUB_RUN_ATTEMPT","2"),("GITHUB_REF","refs/heads/main"),("GITHUB_EVENT_NAME","workflow_dispatch")):
            env,body=event(x);env[key]=value;self.reject(P.event_scope,x,CONFIG,env,body)
        env,body=event(x);body["forced"]=True;self.reject(P.event_scope,x,CONFIG,env,body)
    def test07_exact_artifact_metadata_and_wrong_digest(self):
        t=CONFIG["original"];v={"id":t["artifact_id"],"name":t["artifact_name"],"expired":False,"size_in_bytes":t["bytes"],
         "digest":"sha256:"+t["sha256"],"workflow_run":{"id":t["run_id"],"head_sha":t["head"],"repository_id":CONFIG["repository_id"]}}
        P.artifact_scope(v,CONFIG);v["digest"]="sha256:"+"0"*64;self.reject(P.artifact_scope,v,CONFIG)
    def test08_signed_storage_origin_and_credentials(self):
        good="https://example.blob.core.windows.net/path?signature=fixture"
        self.assertEqual(P.signed_url(good),good)
        for u in ("http://example.blob.core.windows.net/x","https://user:secret@example.blob.core.windows.net/x",
                  "https://example.invalid/x","https://example.blob.core.windows.net/x#fragment"):
            self.reject(P.signed_url,u)

    def test09_metadata_mock_and_consumption_before_dispatch(self):
        op=Opener([Response(b"{}")]);n=P.Network(CONFIG,"fixture-credential-0123456789",self.d,op)
        v,_=n.json("artifact_metadata","original","GET",P.API+"/actions/artifacts/"+str(CONFIG["original"]["artifact_id"]))
        self.assertEqual(v,{});self.assertEqual(n.counts,{"artifact_metadata":1})
        self.assertIn(b"consumed_before_dispatch",P.regular(self.d/"network-journal.jsonl",10000))
        self.assertEqual(len(op.requests),1)
    def test10_failed_request_is_consumed_without_retry(self):
        op=Opener([OSError("fixture transport refusal")]);n=P.Network(CONFIG,"fixture-credential-0123456789",self.d,op)
        args=("artifact_metadata","original","GET",P.API+"/actions/artifacts/"+str(CONFIG["original"]["artifact_id"]))
        with self.assertRaises(OSError):n.json(*args)
        self.reject(n.json,*args);self.assertEqual(len(op.requests),1)
    def test11_other_endpoints_and_ref_writes_refuse(self):
        op=Opener([]);n=P.Network(CONFIG,"fixture-credential-0123456789",self.d,op)
        self.reject(n.once,"artifact_metadata","original","GET",P.API+"/actions/artifacts/1")
        self.reject(n.once,"ref_posts","new","POST",P.API+"/git/refs",b"{}")
        self.reject(n.once,"artifact_metadata","original","POST",P.API+"/actions/artifacts/"+str(CONFIG["original"]["artifact_id"]),b"{}")
        self.assertEqual(op.requests,[])
    def test12_complete_mock_archive_and_no_storage_authorization(self):
        c,path,raw,_=toy_zip(self.d)
        op=Opener([Response(b"",302,{"Location":"https://example.blob.core.windows.net/fixture?sig=opaque"}),
                   Response(raw)])
        n=P.Network(c,"fixture-credential-0123456789",self.d,op);out,pin=n.archive()
        self.assertEqual(P.regular(out,len(raw)),raw);self.assertEqual(pin,P.identity(raw))
        self.assertEqual(n.counts,{"original_zip":1,"storage":1})
        self.assertFalse(any(k.lower()=="authorization" for k,v in op.requests[1].header_items()))
        journal=P.regular(self.d/"network-journal.jsonl",10000)
        self.assertNotIn(b"sig=opaque",journal);self.assertNotIn(n.token.encode(),journal)
    def test13_wrong_archive_hash_retains_file_without_retry(self):
        c,path,raw,_=toy_zip(self.d);c["original"]["sha256"]="0"*64
        op=Opener([Response(b"",302,{"Location":"https://example.blob.core.windows.net/fixture"}),Response(raw)])
        n=P.Network(c,"fixture-credential-0123456789",self.d,op)
        self.reject(n.archive);self.assertEqual(P.regular(self.d/"original.zip",len(raw)),raw)
        self.assertEqual(n.counts["original_zip"],1);self.reject(n.archive);self.assertEqual(len(op.requests),2)
    def test14_exact_same_job_case_domain_and_boolean_refusal(self):
        x=control();env,ev=event(x);producer=P.event_scope(x,CONFIG,env,ev);v=cases(x,producer)
        P.cases_scope(P.encoded(v),x["files"],producer)
        bad=copy.deepcopy(v);bad["cases"][0]=bad["cases"][1];self.reject(P.cases_scope,P.encoded(bad),x["files"],producer)
        bad=copy.deepcopy(v);bad["producer"]["head"]="9"*40;self.reject(P.cases_scope,P.encoded(bad),x["files"],producer)
        bad=copy.deepcopy(v);bad["failed"]=False;self.reject(P.cases_scope,P.encoded(bad),x["files"],producer)
    def test15_complete_real_zip_census_and_all_reports(self):
        c,path,raw,bodies=toy_zip(self.d);inv,selected=P.census(path,c,self.d)
        self.assertEqual(inv["regular_members"],len(bodies));self.assertEqual(len(inv["members"]),len(bodies))
        self.assertEqual(set(selected),{name for name in bodies if P.selected_member(name,c)})
        for row in inv["members"]:self.assertEqual(row["identity"],P.identity(bodies[row["path"]]))
        for name,row in selected.items():self.assertEqual(Path(row["path"]).read_bytes(),bodies[name])

    def test16_explicit_directory_entries_are_read_and_hashed(self):
        extras=[(p,b"") for p in CONFIG["allowed_directory_members"]];c,path,_,_=toy_zip(self.d,extras)
        inv,_=P.census(path,c,self.d);self.assertEqual(inv["directory_members"],len(extras))
        dirs=[r for r in inv["members"] if r["directory"]];self.assertEqual(len(dirs),len(extras))
        self.assertTrue(all(r["identity"]==P.identity(b"") and r["CRC32"]==0 for r in dirs))

    def test17_duplicate_member_refuses(self):
        c,path,_,_=toy_zip(self.d,[(CONFIG["required_regular_members"][0],b"duplicate")])
        self.reject(P.census,path,c,self.d)
    def test18_unsafe_names_links_and_unsupported_encoding_refuse(self):
        c,path,_,_=toy_zip(self.d)
        with zipfile.ZipFile(path) as z:info=copy.copy(z.infolist()[0])
        for name in ("../escape","/absolute","bad\\name","a//b"):
            x=copy.copy(info);x.filename=name;self.reject(P.member_scope,x,c)
        x=copy.copy(info);x.external_attr=(stat.S_IFLNK|0o777)<<16;self.reject(P.member_scope,x,c)
        x=copy.copy(info);x.flag_bits|=1;self.reject(P.member_scope,x,c)
        x=copy.copy(info);x.compress_type=zipfile.ZIP_BZIP2;self.reject(P.member_scope,x,c)
    def test19_corrupt_actual_member_crc_refuses(self):
        c,path,raw,_=toy_zip(self.d)
        with zipfile.ZipFile(io.BytesIO(raw)) as z:i=z.infolist()[0]
        a=bytearray(raw);name_len,extra_len=struct.unpack_from("<HH",a,i.header_offset+26)
        offset=i.header_offset+30+name_len+extra_len;a[offset]^=1
        bad=self.d/"corrupt.zip";P.fresh(bad,bytes(a));self.reject(P.census,bad,c,self.d)
    def test20_wrong_selected_original_member_identity_refuses(self):
        c,path,_,_=toy_zip(self.d);name=next(iter(c["exact_member_identities"]))
        c["exact_member_identities"][name]["sha256"]="0"*64;self.reject(P.census,path,c,self.d)
    def test21_missing_members_and_clear_or_report_bounds_refuse(self):
        c,path,_,_=toy_zip(self.d);c["required_regular_members"].append("missing.json")
        self.reject(P.census,path,c,self.d)
        c=copy.deepcopy(CONFIG);c["limits"]["total_clear_bytes"]=1;self.reject(P.census,path,c,self.d)
        c=copy.deepcopy(CONFIG);c["limits"]["member_bytes"]=1;self.reject(P.census,path,c,self.d)
    def report_fixture(self):
        c=legacy_fixture_config()
        root=self.d/("report-%d"%len(list(self.d.iterdir())));root.mkdir()
        selected={};wire={}
        def put(name,raw):
            target=root/("source-%03d.bin"%len(wire));P.fresh(target,raw);wire[name]=raw
            if name!="after.index":selected[name]={"path":str(target),"identity":P.identity(raw)}
        commands=[]
        for label in c["inspection"]["phase_labels"]:
            failed=label==c["inspection"]["failed_phase"]
            stdout=("original "+label+"\n").encode()
            if label in ("004-before-tree-inventory","010-after-tree-inventory"):stdout=b"100644 blob fixture\tpath\0"
            if label=="008-after-write-tree":stdout=(c["inspection"]["target"]["tree"]+"\n").encode()
            if label=="009-after-exact-diff":stdout=b""
            stderr=b"FAILED (failures=1)\n" if failed else b""
            put("phases/"+label+".stdout",stdout);put("phases/"+label+".stderr",stderr)
            argv=["/fixture/python3"]+c["inspection"]["argv_tail"] if failed else ["/fixture/git","fixture-read"]
            shared={"label":label,"argv":argv,"cwd":"/fixture/public-source","limits":c["inspection"]["phase_limits"]}
            phase={**shared,"status":"FAILED" if failed else "PASS","exit_code":1 if failed else 0,
                   "failure":"PROCESS_NONZERO" if failed else None,"stream_complete":True,
                   "cleanup":{"complete":True,"survivors":[]},"streams":{
                       name:{"identity":P.identity(wire["phases/"+label+"."+name])} for name in ("stdout","stderr")}}
            put("phases/"+label+".started.json",P.encoded({**shared,"status":"STARTED","exit_code":None}))
            put("phases/"+label+".result.json",P.encoded(phase))
            commands.append(dict(phase,scope="ordinary-public-repository-maintenance"))
        failed=next(p for p in commands if p["label"]==c["inspection"]["failed_phase"])
        runner={"schema":"p196.public.repository-maintenance.v1","mode":"inspect","status":"FAILED",
            "target":c["inspection"]["target"],"checked_tree":c["inspection"]["target"]["tree"],
            "changed_paths":[],"before_generated":[],"after_generated":[],
            "direct_native_commands":0,"private_operations":0,"remote_writes":0,"native_acceptance":None,"main_publication":False,
            "configuration":c["original_source"]["configuration"],"runtime":c["original_source"]["runtime"],
            "driver":c["original_source"]["driver"],"commands":commands,
            "before_inventory":P.identity(wire["phases/004-before-tree-inventory.stdout"]),
            "after_inventory":P.identity(wire["phases/010-after-tree-inventory.stdout"]),
            "failures":[{"phase":failed["label"],"exit_code":1,"failure":"PROCESS_NONZERO",
                         "cleanup":failed["cleanup"],"stream_complete":True},
                        {"phase":"controller","error_type":"Refusal","error":"REQUIRED_PHASE_"+failed["label"]}]}
        put("result.json",P.encoded(runner));put("after.index",b"\x00binary index\xff")
        put("controller-exception.txt",("Refusal: REQUIRED_PHASE_"+failed["label"]+"\n").encode())
        inventory={"stale_row_members":0,"members":[{"path":name,"identity":P.identity(raw),"directory":False} for name,raw in wire.items()]}
        return c,inventory,selected,root
    def rewrite_selected(self,selected,name,value,inventory=None):
        raw=P.encoded(value);Path(selected[name]["path"]).write_bytes(raw);selected[name]["identity"]=P.identity(raw)
        if inventory is not None:
            row=next(r for r in inventory["members"] if r["path"]==name);row["identity"]=P.identity(raw)

    def test22_complete_public_report_rows_and_phase_joins(self):
        c,inv,s,out=self.report_fixture();r,decoded=P.report_scope(s,inv,c,out)
        self.assertEqual(r["original_runner_status"],"FAILED");self.assertEqual(r["original_unittest_exit_code"],1)
        self.assertEqual(r["phase_count"],10);self.assertEqual(r["preserved_original_diagnostics"],42)
        self.assertEqual(r["before_inventory"],r["after_inventory"]);self.assertEqual(decoded,{})
        self.assertIsNone(r["original_unittest_case_counts"]);self.assertFalse(r["native_acceptance"])
    def test23_changed_runner_body_identity_refuses(self):
        c,inv,s,out=self.report_fixture();name="result.json"
        v=P.parsed(Path(s[name]["path"]).read_bytes());v["configuration"]["sha256"]="0"*64
        self.rewrite_selected(s,name,v,inv)
        with self.assertRaisesRegex(P.Refuse,"EXACT_PUBLIC_RUNNER_CONTROLS"):P.report_scope(s,inv,c,out)
    def test24_native_claim_or_missing_public_phase_refuses(self):
        for key,value,guard in (("direct_native_commands",1,"NO_ORIGINAL_NATIVE_PRIVATE_OR_REMOTE_OPERATION"),
                                ("commands",[],"ALL_ORIGINAL_PUBLIC_PHASES"),("status","PASS_SELECTED_PUBLIC_COMMANDS","ORIGINAL_FAILED_PUBLIC_RUNNER_SCOPE")):
            c,inv,s,out=self.report_fixture();name="result.json"
            v=P.parsed(Path(s[name]["path"]).read_bytes());v[key]=value
            self.rewrite_selected(s,name,v,inv)
            with self.assertRaisesRegex(P.Refuse,guard):P.report_scope(s,inv,c,out)
    def test25_complete_binary_blob_post_and_readback(self):
        n=GitNetwork(self.d);p=P.Publisher(n);raw=b"\0binary\xffpayload"
        pin=p.blob(raw);self.assertEqual(pin,P.identity(raw))
        self.assertEqual([k for k,v in n.calls],["blob_posts","blob_gets"])
    def test26_wrong_ack_or_corrupt_or_boolean_readback_refuses(self):
        for fault in ("bad-ack","corrupt-readback","bool-size"):
            n=GitNetwork(self.d);n.fault=fault;p=P.Publisher(n);self.reject(p.blob,b"example")
    def test27_exact_duplicate_blob_and_duplicate_path(self):
        n=GitNetwork(self.d);p=P.Publisher(n)
        p.add("a.bin",b"same");p.add("b.bin",b"same")
        self.assertEqual(len(n.calls),2);self.assertEqual(len(p.files),2)
        self.reject(p.add,"a.bin",b"different")
    def test28_complete_ordered_archive_chunk_inverse(self):
        n=GitNetwork(self.d);n.limits["chunk_bytes"]=4;n.limits["archive_parts"]=3
        raw=b"abcdefghijkl";path=self.d/"archive.zip";P.fresh(path,raw);p=P.Publisher(n)
        rows=p.archive_parts(path,P.identity(raw))
        self.assertEqual([r["offset"] for r in rows],[0,4,8])
        self.assertEqual(b"".join(n.blobs[r["identity"]["git_blob"]] for r in rows),raw)
    def test29_wrong_whole_archive_inverse_refuses(self):
        n=GitNetwork(self.d);n.limits["chunk_bytes"]=4;n.limits["archive_parts"]=3
        raw=b"abcdefghijkl";path=self.d/"archive.zip";P.fresh(path,raw);pin=P.identity(raw);pin["sha256"]="0"*64
        self.reject(P.Publisher(n).archive_parts,path,pin)
    def test30_complete_detached_tree_commit_without_ref(self):
        n=GitNetwork(self.d);p=P.Publisher(n);p.add("archive-part-0000.bin",b"payload")
        result=p.commit_tree(control());self.assertEqual(result["ref_updates"],0)
        self.assertEqual(result["ordered_parents"],[CONFIG["custody_parent"]["commit"]])
        self.assertFalse(any("ref" in k for k,v in n.calls))
    def test31_false_tree_or_wrong_commit_parent_refuses(self):
        for i,fault in enumerate(("tree-row","truncated-tree","commit-parent")):
            root=self.d/str(i);root.mkdir();n=GitNetwork(root);n.fault=fault;p=P.Publisher(n);p.add("a.bin",b"data")
            self.reject(p.commit_tree,control())
    def test32_error_redaction_and_regular_source_immutability(self):
        self.assertEqual(P.safe_error(ValueError("https://secret.invalid/?token=private")),"FAILED_ValueError")
        self.assertEqual(P.safe_error(P.Refuse("EXACT_MEMBER_DOMAIN")),"EXACT_MEMBER_DOMAIN")
        path=self.d/"file";P.fresh(path,b"unchanged")
        self.reject(P.fresh,path,b"overwritten");self.assertEqual(P.regular(path,9),b"unchanged")
        link=self.d/"link";link.symlink_to(path)
        with self.assertRaises(OSError):P.regular(link,9)
        _,actual=P.source_scope(P.regular(HERE/"configuration.json",32768),files());self.assertEqual(actual,files())
    def test33_complete_single_gzip_identity_and_crc(self):
        raw=b'{"whole":[1,2,3],"value":"fixture"}\n';compressor=P.zlib.compressobj(wbits=31)
        wire=compressor.compress(raw)+compressor.flush();source=self.d/"source.gz";P.fresh(source,wire)
        row=P.single_gzip(source,self.d/"decoded.json",P.identity(raw),CONFIG)
        self.assertEqual(row["identity"],P.identity(raw));self.assertTrue(row["single_gzip_CRC_checked"])
        self.assertEqual(Path(row["path"]).read_bytes(),raw)
    def test34_concatenated_trailing_truncated_or_bad_gzip_refuses(self):
        raw=b"whole fixture";compressor=P.zlib.compressobj(wbits=31);wire=compressor.compress(raw)+compressor.flush()
        for i,body in enumerate((wire+wire,wire+b"extra",wire[:-1],wire[:-4]+bytes([wire[-4]^1])+wire[-3:])):
            source=self.d/("bad-%d.gz"%i);P.fresh(source,body)
            with self.assertRaises((P.Refuse,P.zlib.error)):
                P.single_gzip(source,self.d/("bad-%d.out"%i),P.identity(raw),CONFIG)
    def test35_decoded_wrong_hash_size_and_resource_cap_refuse(self):
        raw=b"exact fixture";compressor=P.zlib.compressobj(wbits=31);wire=compressor.compress(raw)+compressor.flush()
        source=self.d/"source.gz";P.fresh(source,wire)
        for i,field in enumerate(("sha256","git_blob","bytes")):
            pin=P.identity(raw);pin[field]=pin[field]-1 if field=="bytes" else "0"*len(pin[field])
            self.reject(P.single_gzip,source,self.d/("wrong-%d.out"%i),pin,CONFIG)
        config=copy.deepcopy(CONFIG);config["limits"]["decoded_member_bytes"]=1
        self.reject(P.single_gzip,source,self.d/"bounded.out",P.identity(raw),config)
    def test36_utf8_parts_preserve_multibyte_boundaries_and_whole_inverse(self):
        n=GitNetwork(self.d);n.limits["text_part_bytes"]=8
        raw=("ab\U0001f642cd\u00e9ef"*5).encode("utf-8");source=self.d/"text.json";P.fresh(source,raw)
        descriptor=P.Publisher(n).text_parts(source,P.identity(raw),"fixture")
        got=b""
        for part in descriptor["parts"]:
            body=n.blobs[part["identity"]["git_blob"]];body.decode("utf-8",errors="strict")
            self.assertLessEqual(len(body),8);self.assertEqual(part["offset"],len(got));got+=body
        self.assertEqual(got,raw);self.assertTrue(descriptor["complete_inverse"])
        other=self.d/"other.json";P.fresh(other,b'{"second":true}\n')
        selected={"first.json":{"path":str(source),"identity":P.identity(raw)},
                  "second.json":{"path":str(other),"identity":P.identity(other.read_bytes())}}
        bundle=self.d/"bundle";whole,members=P.diagnostic_bundle(selected,{},bundle,CONFIG)
        self.assertEqual(bundle.read_bytes(),raw+other.read_bytes());self.assertEqual(whole,P.identity(bundle.read_bytes()))
        for member in members:
            first,last=member["byte_span"]
            self.assertEqual(P.identity(bundle.read_bytes()[first:last]),member["identity"])
    def test37_invalid_utf8_and_wrong_whole_text_identity_refuse(self):
        for i,raw in enumerate((b"bad\xffbytes",b"short\xf0\x9f")):
            root=self.d/str(i);root.mkdir();source=root/"text";P.fresh(source,raw)
            with self.assertRaises(UnicodeDecodeError):
                P.Publisher(GitNetwork(root)).text_parts(source,P.identity(raw),"invalid")
        root=self.d/"wrong";root.mkdir();source=root/"text";P.fresh(source,b"valid")
        pin=P.identity(b"valid");pin["sha256"]="0"*64
        self.reject(P.Publisher(GitNetwork(root)).text_parts,source,pin,"wrong")
    def test38_original_phase_body_cannot_be_substituted(self):
        c,inv,s,out=self.report_fixture();name="phases/"+c["inspection"]["failed_phase"]+".result.json"
        v=P.parsed(Path(s[name]["path"]).read_bytes());v["exit_code"]=0
        self.rewrite_selected(s,name,v,inv)
        with self.assertRaisesRegex(P.Refuse,"COMPLETE_PHASE_BODY_JOIN"):P.report_scope(s,inv,c,out)
    def test39_original_stream_identity_and_cleanup_cannot_be_promoted(self):
        c,inv,s,out=self.report_fixture()
        for row in inv["members"]:
            if row["path"]=="phases/001-selected-head.stdout":row["identity"]["sha256"]="0"*64
        with self.assertRaisesRegex(P.Refuse,"EVERY_ORIGINAL_DIAGNOSTIC_WHOLE_BODY"):P.report_scope(s,inv,c,out)
        c,inv,s,out=self.report_fixture();name="result.json";value=P.parsed(Path(s[name]["path"]).read_bytes())
        value["commands"][0]["cleanup"]["complete"]=False
        phase_name="phases/"+value["commands"][0]["label"]+".result.json"
        self.rewrite_selected(s,phase_name,{k:v for k,v in value["commands"][0].items() if k!="scope"},inv)
        self.rewrite_selected(s,name,value,inv)
        with self.assertRaisesRegex(P.Refuse,"ORIGINAL_PHASE_BOUNDS_AND_COMPLETE_CLEANUP"):P.report_scope(s,inv,c,out)
    def test40_unexpected_member_or_false_original_phase_count_refuses(self):
        c,path,_,_=toy_zip(self.d,[("arbitrary-unreviewed.json",b"payload")])
        self.reject(P.census,path,c,self.d)
        root=self.d/"count";root.mkdir();c,path,_,_=toy_zip(root);c["inspection"]["commands"]+=1
        with self.assertRaisesRegex(P.Refuse,"EXACT_PUBLIC_PHASE_MEMBER_COUNT"):P.census(path,c,root)
    def reconciliation_fixture(self):
        c=copy.deepcopy(CONFIG);root=self.d/("reconciliation-%d"%len(list(self.d.iterdir())));root.mkdir()
        wire={};selected={}
        def put(name,raw):
            target=root/("member-%04d.bin"%len(wire));P.fresh(target,raw);wire[name]=raw
            if P.selected_member(name,c):selected[name]={"path":str(target),"identity":P.identity(raw)}
        controls="/fixture/controls/.github/public-p196-reconcile";out="/fixture/evidence/p196-public-reconcile-evidence"
        commands=[]
        for label in c["inspection"]["phase_labels"]:
            failed=label==c["inspection"]["failed_phase"];stdout=("original "+label+"\n").encode();stderr=b""
            if label in ("004-before-tree-inventory","011-after-tree-inventory"):stdout=b"100644 blob fixture\tpath\0"
            if label=="009-after-write-tree":stdout=(c["inspection"]["target"]["tree"]+"\n").encode()
            if label=="010-after-exact-diff":stdout=b""
            if label=="005-owned-manifest-binding-cases":
                stderr=("".join(n+" (test_public_manifest_rebinding.Owned."+n+") ... ok\n"
                                for n in c["inspection"]["original_case_names"])+"\nRan 44 tests in 0.100s\n\nOK\n").encode()
            if failed:stderr=b"original derive failure retained\n"
            put("phases/"+label+".stdout",stdout);put("phases/"+label+".stderr",stderr)
            command=next((v for v in c["inspection"]["original_selected_commands"] if label[4:]==v["stage"]),None)
            argv=["/fixture/python3"]+[a.replace("<public-controls>",controls).replace("<external-evidence>",out)
                                       for a in command["argv"][1:]] if command else ["/fixture/git","fixture-read"]
            shared={"label":label,"argv":argv,"cwd":"/fixture/public-source","limits":c["inspection"]["phase_limits"]}
            phase={**shared,"status":"FAILED" if failed else "PASS","exit_code":1 if failed else 0,
                   "failure":"PROCESS_NONZERO" if failed else None,"stream_complete":True,
                   "cleanup":{"complete":True,"survivors":[]},"streams":{
                       n:{"identity":P.identity(wire["phases/"+label+"."+n])} for n in ("stdout","stderr")}}
            put("phases/"+label+".started.json",P.encoded({**shared,"status":"STARTED","exit_code":None}))
            put("phases/"+label+".result.json",P.encoded(phase))
            commands.append(dict(phase,scope="ordinary-public-repository-maintenance"))
        generated={"catalog_authority":"research_catalog.OUTPUTS","catalog":["docs/catalog.json"],
                   "reference_authority":"reference_audit_support.OUTPUTS","references":["docs/references.json"],
                   "checkpoint_authority":"unchanged audit_checkpoints.py write branch",
                   "checkpoints":["docs/audit/checkpoint_audit.json","docs/audit/frozen_source_map.tsv"]}
        paths=sorted(generated["catalog"]+generated["references"]+generated["checkpoints"])+["docs/history/physical_migration.json"]
        snapshots={}
        for label in ("before","after"):
            rows=[]
            for name in paths:
                body=("complete original "+name+"\n").encode();path=label+"/"+name;put(path,body)
                rows.append({"path":name,"present":True,"identity":P.identity(body),"evidence_path":path})
            snapshots[label]=rows
        manifest=snapshots["before"][-1]["identity"]
        plan=P.encoded({"schema":"fixture","target":c["inspection"]["target"]})
        c["original_source"]["binding_plan"]=P.identity(plan);c["exact_member_identities"]["derive/selected-plan.json"]=P.identity(plan)
        put("derive/selected-plan.json",plan)
        put("derive/before-map.json",wire["before/docs/history/physical_migration.json"])
        put("derive/payloads/0000/current.bytes",b"complete retained payload\n")
        put("derive/payloads/0000/proof.json",b'{"complete":"proof"}\n')
        error="Fixture exact derivation refusal";put("derive/exception.txt",("ValueError: "+error+"\n").encode())
        records=[{"file":name[len("derive/"):],"identity":P.identity(raw),"mode":"100644"}
                 for name,raw in wire.items() if name.startswith("derive/")]
        derive={"schema":"p196.public-manifest-binding-cli.v1.result","status":"FAILED","operation":"derive",
                "map_written":False,"native_acceptance":False,"remote_writes":0,"private_operations":0,
                "target":c["inspection"]["target"],"plan":P.identity(plan),"entry_manifest":manifest,
                "observed_failure_manifest":manifest,"error_type":"ValueError","error":error,
                "complete_evidence_bytes_before_result":sum(v["identity"]["bytes"] for v in records),
                "evidence_records":records}
        put("derive/result.json",P.encoded(derive))
        failed=next(p for p in commands if p["label"]==c["inspection"]["failed_phase"])
        runner={"schema":"p196.public.repository-maintenance.v1","mode":"final-maintenance","status":"FAILED",
                "target":c["inspection"]["target"],"checked_tree":c["inspection"]["target"]["tree"],"changed_paths":[],
                "direct_native_commands":0,"private_operations":0,"remote_writes":0,"native_acceptance":None,
                "main_publication":False,"configuration":c["original_source"]["configuration"],
                "runtime":c["original_source"]["runtime"],"driver":c["original_source"]["driver"],
                "commands":commands,"generated_sources":generated,
                "before_generated":snapshots["before"],"after_generated":snapshots["after"],
                "complete_copied_body_bytes":sum(r["identity"]["bytes"] for rows in snapshots.values() for r in rows),
                "before_inventory":P.identity(wire["phases/004-before-tree-inventory.stdout"]),
                "after_inventory":P.identity(wire["phases/011-after-tree-inventory.stdout"]),
                "failures":[{"phase":failed["label"],"exit_code":1,"failure":"PROCESS_NONZERO",
                             "cleanup":failed["cleanup"],"stream_complete":True},
                            {"phase":"controller","error_type":"Refusal","error":"REQUIRED_PHASE_"+failed["label"]}]}
        put("result.json",P.encoded(runner));put("after.index",b"\x00binary index\xff")
        put("controller-exception.txt",("Refusal: REQUIRED_PHASE_"+failed["label"]+"\n").encode())
        c["original"]["regular_members"]=len(wire);c["exact_member_identities"]["result.json"]=P.identity(wire["result.json"])
        inv={"regular_members":len(wire),"stale_row_members":0,"members":[
            {"path":name,"identity":P.identity(raw),"directory":False} for name,raw in wire.items()]}
        return c,inv,selected,root,wire

    def reconciliation_stream_change(self,selected,inventory,label,stream,raw):
        name="phases/"+label+"."+stream;Path(selected[name]["path"]).write_bytes(raw)
        pin=P.identity(raw);selected[name]["identity"]=pin
        next(r for r in inventory["members"] if r["path"]==name)["identity"]=pin
        runner=P.parsed(Path(selected["result.json"]["path"]).read_bytes())
        phase=next(p for p in runner["commands"] if p["label"]==label);phase["streams"][stream]["identity"]=pin
        self.rewrite_selected(selected,"phases/"+label+".result.json",{k:v for k,v in phase.items() if k!="scope"},inventory)
        self.rewrite_selected(selected,"result.json",runner,inventory)

    def test41_complete_reconciliation_reports_and_all_original_domains(self):
        c,inv,s,out,wire=self.reconciliation_fixture();report,decoded=P.report_scope(s,inv,c,out)
        self.assertEqual(report["original_runner_status"],"FAILED");self.assertEqual(report["phase_count"],11)
        self.assertEqual(report["original_owned_case_count"],44);self.assertEqual(report["original_derivation_exit_code"],1)
        self.assertEqual(report["complete_original_regular_members"],len(wire));self.assertEqual(decoded,{})
        self.assertEqual(report["original_configured_commands"],39)
        self.assertFalse(report["later_configured_commands_executed"]);self.assertFalse(report["native_acceptance"])
        self.assertNotIn("before/docs/history/physical_migration.json",s)
        self.assertNotIn("derive/payloads/0000/current.bytes",s)
        self.assertEqual(report["before_inventory"],report["after_inventory"])

    def test42_failed_derive_scope_cannot_be_promoted(self):
        for name,key,value in (("result.json","status","PASS_SELECTED_PUBLIC_COMMANDS"),
                               ("result.json","mode","inspect"),("result.json","native_acceptance",True),
                               ("derive/result.json","map_written",True),("derive/result.json","native_acceptance",True),
                               ("derive/result.json","status","PASS")):
            c,inv,s,out,_=self.reconciliation_fixture()
            v=P.parsed(Path(s[name]["path"]).read_bytes());v[key]=value;self.rewrite_selected(s,name,v,inv)
            self.reject(P.report_scope,s,inv,c,out)

    def test43_complete_derive_inventory_rejects_omission_or_substitution(self):
        for kind in ("omit","duplicate","identity","bytes","plan"):
            c,inv,s,out,_=self.reconciliation_fixture();name="derive/result.json"
            v=P.parsed(Path(s[name]["path"]).read_bytes())
            if kind=="omit":v["evidence_records"].pop()
            elif kind=="duplicate":v["evidence_records"].append(copy.deepcopy(v["evidence_records"][0]))
            elif kind=="identity":v["evidence_records"][0]["identity"]["sha256"]="0"*64
            elif kind=="bytes":v["complete_evidence_bytes_before_result"]+=1
            else:v["plan"]["sha256"]="0"*64
            self.rewrite_selected(s,name,v,inv);self.reject(P.report_scope,s,inv,c,out)

    def test44_exact_original_command_and_forty_four_cases(self):
        c,inv,s,out,_=self.reconciliation_fixture();name="result.json"
        v=P.parsed(Path(s[name]["path"]).read_bytes());p=v["commands"][4];p["argv"][-1]+="; changed=True"
        self.rewrite_selected(s,"phases/"+p["label"]+".result.json",{k:v for k,v in p.items() if k!="scope"},inv)
        start=P.parsed(Path(s["phases/"+p["label"]+".started.json"]["path"]).read_bytes());start["argv"]=p["argv"]
        self.rewrite_selected(s,"phases/"+p["label"]+".started.json",start,inv);self.rewrite_selected(s,name,v,inv)
        with self.assertRaisesRegex(P.Refuse,"EXACT_FIRST_TWO_ORIGINAL_COMMANDS"):P.report_scope(s,inv,c,out)
        for replacement in (b"Ran 43 tests",b"Ran 45 tests"):
            c,inv,s,out,wire=self.reconciliation_fixture();label="005-owned-manifest-binding-cases"
            raw=wire["phases/"+label+".stderr"].replace(b"Ran 44 tests",replacement)
            self.reconciliation_stream_change(s,inv,label,"stderr",raw)
            with self.assertRaisesRegex(P.Refuse,"ALL_FORTY_FOUR_ORIGINAL_OWNED_CASES"):P.report_scope(s,inv,c,out)

    def test45_snapshot_bodies_and_original_manifest_remain_exact(self):
        for key in ("snapshot","copied","manifest","unlisted"):
            c,inv,s,out,_=self.reconciliation_fixture()
            if key=="manifest":
                name="derive/result.json";v=P.parsed(Path(s[name]["path"]).read_bytes())
                v["observed_failure_manifest"]["git_blob"]="0"*40
            else:
                name="result.json";v=P.parsed(Path(s[name]["path"]).read_bytes())
                if key=="snapshot":v["after_generated"][0]["identity"]["sha256"]="0"*64
                elif key=="copied":v["complete_copied_body_bytes"]+=1
                else:
                    inv["members"].append({"path":"before/unlisted.json","identity":P.identity(b"unlisted"),"directory":False})
                    inv["regular_members"]+=1;c["original"]["regular_members"]+=1
            self.rewrite_selected(s,name,v,inv);self.reject(P.report_scope,s,inv,c,out)

    def test46_full_1696_member_census_keeps_payloads_archive_only(self):
        c,inv,s,out,wire=self.reconciliation_fixture()
        n=1
        while len(wire)<1696:
            wire["derive/payloads/%04d/proof.json"%n]=b'{"retained":true}\n';n+=1
        c["original"]["regular_members"]=1696
        buffer=io.BytesIO()
        with zipfile.ZipFile(buffer,"w",compression=zipfile.ZIP_STORED) as z:
            for name,raw in wire.items():z.writestr(name,raw)
        path=self.d/"complete-1696.zip";P.fresh(path,buffer.getvalue());target=self.d/"census";target.mkdir()
        actual,selected=P.census(path,c,target)
        self.assertEqual(actual["regular_members"],1696);self.assertEqual(len(actual["members"]),1696)
        self.assertEqual(set(selected),set(c["selected_reports"]))
        self.assertTrue(actual["all_member_CRC_checked"])
        for r in actual["members"]:self.assertEqual(r["identity"],P.identity(wire[r["path"]]))
        self.assertFalse(any(p.startswith(("before/","after/","derive/payloads/")) for p in selected))

    def test47_exact_eighteen_chunk_inverse_and_resource_contract(self):
        self.assertEqual(CONFIG["original"]["bytes"],72786306);self.assertEqual(CONFIG["original"]["regular_members"],1696)
        self.assertEqual(CONFIG["limits"]["archive_parts"],18)
        self.assertEqual((CONFIG["original"]["bytes"]+4194303)//4194304,18)
        self.assertEqual(CONFIG["original"]["bytes"]%4194304,1483138)
        self.assertEqual(CONFIG["limits"]["member_bytes"],100663296)
        self.assertEqual(CONFIG["limits"]["artifact_metadata"],1);self.assertEqual(CONFIG["limits"]["original_zip"],1)
        self.assertEqual(CONFIG["limits"]["storage"],1);self.assertFalse(CONFIG["requirements"]["automatic_retry"])
        n=GitNetwork(self.d);n.limits["chunk_bytes"]=32
        body=bytes(range(251))*2+b"complete";body=body+b"x"*(32*17+7-len(body))
        path=self.d/"archive.bin";P.fresh(path,body);parts=P.Publisher(n).archive_parts(path,P.identity(body))
        self.assertEqual(len(parts),18);self.assertEqual(b"".join(n.blobs[p["identity"]["git_blob"]] for p in parts),body)
        self.assertEqual(parts[-1]["offset"],32*17)

    def test48_nonselected_payload_crc_and_unlisted_paths_refuse(self):
        c,inv,s,out,wire=self.reconciliation_fixture();buffer=io.BytesIO()
        with zipfile.ZipFile(buffer,"w",compression=zipfile.ZIP_STORED) as z:
            for name,raw in wire.items():z.writestr(name,raw)
        raw=buffer.getvalue()
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            info=z.getinfo("derive/payloads/0000/current.bytes")
        damaged=bytearray(raw);n,e=struct.unpack_from("<HH",damaged,info.header_offset+26)
        damaged[info.header_offset+30+n+e]^=1
        path=self.d/"damaged.zip";P.fresh(path,bytes(damaged));target=self.d/"bad-census";target.mkdir()
        with self.assertRaises(zipfile.BadZipFile):P.census(path,c,target)
        for name in ("unlisted/payload.bytes","derive/payloads/0000/code.py","phases/999-unexecuted.stdout"):
            x=copy.copy(info);x.filename=name;self.reject(P.member_scope,x,c)

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--evidence",required=True,type=Path);args=parser.parse_args()
    if os.path.lexists(args.evidence):raise ValueError("FRESH_CASE_DIRECTORY")
    args.evidence.mkdir(mode=0o700,parents=True)
    before=files();names=unittest.defaultTestLoader.getTestCaseNames(Owned)
    if len(names)!=48 or [int(n[4:6]) for n in names]!=list(range(1,49)):raise ValueError("EXACT_48_OWNED_CASES")
    with patch.object(urllib.request.OpenerDirector,"open",side_effect=AssertionError("REAL_NETWORK_FORBIDDEN")):
        result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Owned))
    failed={t.id().split(".")[-1] for t,_ in result.failures+result.errors}
    skipped={t.id().split(".")[-1] for t,_ in result.skipped}
    same=files()==before
    ok=result.testsRun==48 and result.wasSuccessful() and not skipped and same
    producer={"run_id":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
              "head":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_JOB")}
    report={"schema":P.SCHEMA+".owned-cases.v1","status":"PASS" if ok else "FAIL","expected":48,"run":result.testsRun,
            "failed":len(failed),"skipped":len(skipped),"cases":[{"name":n,"status":"PASS" if n not in failed|skipped else "FAIL"} for n in names],
            "source_files":before,"source_files_unchanged":same,"producer":producer,"original_endpoint_requests":0,
            "native_execution":False,"fixtures_use_mock_transport":True,
            "qualification":"Offline original-sized logic is tested with finite toy byte fixtures and mocked HTTP/Git providers. No actual original endpoint or production DATA is accessed."}
    P.fresh(args.evidence/"cases.json",P.encoded(report))
    return 0 if ok else 1
if __name__=="__main__":raise SystemExit(main())
