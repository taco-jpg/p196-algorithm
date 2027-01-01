#!/usr/bin/env python3
"""Twenty-four offline retained-resume cases; no artifact or Git endpoint is invoked."""
from pathlib import Path
import base64,contextlib,copy,hashlib,importlib.util,io,json,os,stat,sys,unittest,warnings,zipfile
from unittest import mock
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("retained_resume_owned",HERE/"resume_retained.py")
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
CFG=A.M.strict((HERE/"configuration.json").read_bytes())
OLD=A.original_config(CFG)
FAILURE="{\"Root_formatting_authority\":null,\"error\":\"Exact repository API request failed\",\"error_type\":\"RuntimeError\",\"journal\":{\"bridge_immutable_Git_reads\":0,\"immutable_blob_create_intents\":1,\"immutable_blob_readbacks\":0,\"native_acceptance\":false,\"original_LOG_requests\":0,\"original_artifact_endpoint_requests\":1,\"original_native_product_ZIP_requests\":0,\"original_requests\":{\"ZIP\":1,\"artifact\":1,\"job\":1,\"run\":1},\"pending_immutable_write\":{\"identity\":{\"bytes\":71074329,\"git_blob\":\"765b7dc89c5938870099f1bb9849c967c5d46f71\",\"sha256\":\"7365f22fd50ae7f18d5e83c2092ec2d4151bc08f0d7d3e65e2ec207c713c30aa\"},\"role\":\"archive/original.zip\",\"state\":\"INTENT_NO_RETRY\"},\"remote_ref_writes\":0,\"signed_download_host\":\"productionresultssa11.blob.core.windows.net\",\"signed_download_requests\":1},\"native_acceptance\":false,\"published\":{},\"ref_updates\":0,\"schema\":\"p196.public-row-format.custody-failure.v1\",\"status\":\"FAILED_OR_INCOMPLETE\"}\n".encode("utf-8")
JOURNAL="{\"bridge_immutable_Git_reads\":0,\"immutable_blob_create_intents\":1,\"immutable_blob_readbacks\":0,\"native_acceptance\":false,\"original_LOG_requests\":0,\"original_artifact_endpoint_requests\":1,\"original_native_product_ZIP_requests\":0,\"original_requests\":{\"ZIP\":1,\"artifact\":1,\"job\":1,\"run\":1},\"pending_immutable_write\":{\"identity\":{\"bytes\":71074329,\"git_blob\":\"765b7dc89c5938870099f1bb9849c967c5d46f71\",\"sha256\":\"7365f22fd50ae7f18d5e83c2092ec2d4151bc08f0d7d3e65e2ec207c713c30aa\"},\"role\":\"archive/original.zip\",\"state\":\"INTENT_NO_RETRY\"},\"remote_ref_writes\":0,\"signed_download_host\":\"productionresultssa11.blob.core.windows.net\",\"signed_download_requests\":1}\n".encode("utf-8")

def zipped(rows,compression=zipfile.ZIP_STORED):
    out=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(out,"w",compression=compression) as archive:
            for name,body in rows:archive.writestr(name,body)
    return out.getvalue()

def wrapper_fixture(rows=None):
    rows=rows or [("receipt.json",b'{"v":1}\n'),("parts/raw.bin",b"\x00\xff\x80raw")]
    raw=zipped(rows)
    members={name:{"identity":A.pin(body),"maximum_bytes":len(body),"crc32":None}
             for name,body in rows if isinstance(name,str) and not name.endswith("/")}
    spec={**A.pin(raw),"regular_files":len(members),"members":members}
    limits=copy.deepcopy(CFG["limits"]);limits["expanded_bytes"]=1048576
    return raw,spec,limits

def repin_wrapper(spec,raw):
    return {**copy.deepcopy(spec),**A.pin(raw)}

def metadata_fixture():
    s=CFG["latest_derivative"]
    run={"id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"event":"push",
         "head_branch":CFG["branch"].removeprefix("refs/heads/"),"name":s["workflow"],"path":s["workflow_path"],
         "status":"completed","conclusion":"success","repository":{"id":CFG["repository_id"],"full_name":CFG["repository"]}}
    job={"id":s["job"],"run_id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"name":s["job_name"],
         "status":"completed","conclusion":"success"}
    artifact={"id":s["artifact"],"name":s["name"],"expired":False,"size_in_bytes":s["bytes"],"digest":"sha256:"+s["sha256"],
              "workflow_run":{"id":s["run"],"head_sha":s["head"],"repository_id":CFG["repository_id"],
                              "head_repository_id":CFG["repository_id"]}}
    return {"run":run,"job":job,"artifact":artifact}

def root_fixture():
    files=A.local_files();parent="a"*40;head="b"*40
    x={"schema":"p196.retained-format-custody.Root-INPUT.v1",
       "status":"ROOT_AUTHORIZED_SINGLE_RETAINED_DERIVATIVE_RESUME","configuration":A.CONFIG_PIN,"files":files,
       "latest_derivative":CFG["latest_derivative"],"historical_failure":CFG["historical_failure"],
       "not_before":"2027-01-01T00:00:00Z","expires":"2027-01-01T01:00:00Z",
       "activation":{"ref":CFG["branch"],"workflow_path":CFG["workflow_path"],"workflow_name":CFG["workflow"],
                     "job":CFG["job"],"actor":"synthetic-fixture","actor_id":"123","parent":{"commit":parent,"tree":"c"*40}},
       "latest_derivative_ZIP_requests":1,"original_inspection_ZIP_requests":0,"original_LOG_requests":0,
       "whole_original_zip_create_requests":0,"automatic_retry":False,"ref_updates":0,
       "native_acceptance":False,"formatting_authority":None}
    env={"GITHUB_EVENT_NAME":"push","GITHUB_RUN_ATTEMPT":"1","GITHUB_REF":CFG["branch"],"GITHUB_JOB":CFG["job"],
         "GITHUB_REPOSITORY":CFG["repository"],"GITHUB_REPOSITORY_ID":str(CFG["repository_id"]),
         "GITHUB_REPOSITORY_OWNER_ID":str(CFG["repository_owner_id"]),"GITHUB_ACTOR":"synthetic-fixture","GITHUB_ACTOR_ID":"123",
         "GITHUB_WORKFLOW":CFG["workflow"],"GITHUB_WORKFLOW_SHA":head,"GITHUB_SHA":head,"GITHUB_RUN_ID":"999999",
         "GITHUB_WORKFLOW_REF":CFG["repository"]+"/"+CFG["workflow_path"]+"@"+CFG["branch"]}
    event={"before":parent,"after":head,"ref":CFG["branch"],"forced":False,"deleted":False,"created":False,
           "repository":{"full_name":CFG["repository"],"id":CFG["repository_id"]},"sender":{"id":123}}
    return x,files,A.G.timestamp("2027-01-01T00:01:00Z"),env,event

@contextlib.contextmanager
def publication_fixture(payloads,reserves=None):
    old_budget=A.BUDGET;old_deliveries=copy.deepcopy(A.DELIVERIES);old_journal=A.M.J
    blobs={};calls=[]
    A.BUDGET=A.publication_plan(payloads,reserves or {},CFG["limits"]);A.DELIVERIES.clear()
    A.M.J={"immutable_blob_create_intents":0,"pending_immutable_write":None}
    def fake_post(role,raw):
        identity=A.pin(raw);blobs[identity["git_blob"]]=raw;calls.append((role,raw))
        A.M.J["immutable_blob_create_intents"]+=1
        return identity
    try:
        with mock.patch.object(A.M,"post_verified",side_effect=fake_post):
            yield blobs,calls
    finally:
        A.BUDGET=old_budget;A.DELIVERIES.clear();A.DELIVERIES.update(old_deliveries);A.M.J=old_journal

def readback(blobs):
    return lambda identity:blobs[identity["git_blob"]]

class ResumeTests(unittest.TestCase):
    def test01_complete_real_wrapper_crc_and_domain(self):
        raw,spec,limits=wrapper_fixture()
        files,inventory,total=A.decode_wrapper(raw,spec,limits)
        self.assertEqual(set(files),set(spec["members"]));self.assertEqual(total,14)
        self.assertEqual(len(inventory),2)
        for row in inventory:self.assertEqual(row["identity"],A.pin(files[row["path"]]))

    def test02_wrong_whole_size_digest_or_git_refused(self):
        raw,spec,limits=wrapper_fixture()
        for key,value in (("bytes",len(raw)+1),("sha256","0"*64),("git_blob","0"*40)):
            bad=copy.deepcopy(spec);bad[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):A.decode_wrapper(raw,bad,limits)

    def test03_missing_extra_and_duplicate_members_refused(self):
        raw,spec,limits=wrapper_fixture()
        rows=[("receipt.json",b'{"v":1}\n'),("parts/raw.bin",b"\x00\xff\x80raw")]
        for changed in (rows[:-1],rows+[("extra",b"x")],rows+[rows[0]]):
            bad=zipped(changed)
            with self.subTest(names=[x[0] for x in changed]),self.assertRaises(ValueError):
                A.decode_wrapper(bad,repin_wrapper(spec,bad),limits)

    def test04_wrapper_links_and_unsafe_paths_refused(self):
        for name in ("../escape","/absolute","a\\b","a:b","bad\x01"):
            raw,spec,limits=wrapper_fixture([(name,b"x")])
            with self.subTest(name=name),self.assertRaises(ValueError):A.decode_wrapper(raw,spec,limits)
        zi=zipfile.ZipInfo("link");zi.create_system=3;zi.external_attr=(stat.S_IFLNK|0o777)<<16
        raw=zipped([(zi,b"target")]);_,spec,limits=wrapper_fixture([("link",b"target")])
        with self.assertRaises(ValueError):A.decode_wrapper(raw,repin_wrapper(spec,raw),limits)

    def test05_file_directory_collisions_and_unrelated_directory_refused(self):
        for rows in ([("a",b"x"),("a/",b"")],[("a",b"x"),("a/b",b"y")],
                     [("a",b"x"),("unrelated/",b"")]):
            raw,spec,limits=wrapper_fixture(rows)
            with self.subTest(rows=[r[0] for r in rows]),self.assertRaises(ValueError):A.decode_wrapper(raw,spec,limits)

    def test06_corrupt_real_member_crc_refused(self):
        raw,spec,limits=wrapper_fixture()
        marker=b"\x00\xff\x80raw";position=raw.index(marker)
        broken=raw[:position]+b"\x01"+raw[position+1:]
        with self.assertRaises((ValueError,zipfile.BadZipFile)):
            A.decode_wrapper(broken,repin_wrapper(spec,broken),limits)

    def test07_expanded_member_and_path_bounds_refused(self):
        raw,spec,limits=wrapper_fixture()
        variants=[]
        low=copy.deepcopy(limits);low["expanded_bytes"]=1;variants.append((spec,low))
        bad=copy.deepcopy(spec);bad["members"]["receipt.json"]["maximum_bytes"]=1;variants.append((bad,limits))
        low=copy.deepcopy(limits);low["max_member_depth"]=1;variants.append((spec,low))
        for sp,lim in variants:
            with self.subTest(sp=sp["regular_files"],lim=lim["expanded_bytes"]),self.assertRaises(ValueError):
                A.decode_wrapper(raw,sp,lim)

    def test08_unpinned_provider_still_whole_zip_crc_and_role_bounded(self):
        raw,spec,limits=wrapper_fixture([("providers/run.json",b'{"id":7}\n')])
        spec["members"]["providers/run.json"]["identity"]=None
        files,inventory,_=A.decode_wrapper(raw,spec,limits)
        self.assertEqual(inventory[0]["identity"],A.pin(files["providers/run.json"]))
        spec["members"]["providers/run.json"]["maximum_bytes"]=1
        with self.assertRaises(ValueError):A.decode_wrapper(raw,spec,limits)

    def test09_write_budget_exact768_and769_refusal(self):
        reserves={"r%04d"%n:{"maximum_bytes":1,"transport":"utf8"} for n in range(768)}
        budget=A.publication_plan({},reserves,CFG["limits"])
        self.assertEqual(budget["successful_publication_upper_bound"],768)
        reserves["one-too-many"]={"maximum_bytes":1,"transport":"utf8"}
        with self.assertRaises(ValueError):A.publication_plan({},reserves,CFG["limits"])
        self.assertEqual(A.M.J["original_artifact_endpoint_requests"],0)

    def test10_overlapping_invalid_or_unbounded_publication_roles_refused(self):
        for role in ("../a","/a","a\\b"):
            with self.subTest(role=role),self.assertRaises(ValueError):A.planned_row(role,1,"utf8")
        with self.assertRaises(ValueError):A.planned_row("x",A.DIRECT_BYTES+1,"utf8")
        with self.assertRaises(ValueError):A.planned_row("x",True,"base64")
        with self.assertRaises(ValueError):
            A.publication_plan({"x":{"body":b"x","transport":"utf8"}},{"x":{"maximum_bytes":1,"transport":"utf8"}},CFG["limits"])
        caps=copy.deepcopy(CFG["limits"]);caps["max_blob_writes"]=769
        with self.assertRaises(ValueError):A.publication_plan({}, {},caps)

    def test11_configured_complete_upper_bound607_and25_original_parts(self):
        budget=A.configuration_budget(CFG,OLD)
        self.assertEqual(budget["successful_publication_upper_bound"],607)
        self.assertEqual(len(budget["roles"]),79)
        self.assertEqual(sum(r["maximum_bytes"] for r in budget["roles"].values()),430315015)
        parts=[k for k in budget["roles"] if k.startswith("original-members/"+OLD["pair_payload"]["part_directory"]+"/")]
        self.assertEqual(len(parts),25)
        self.assertEqual(sum(budget["roles"][k]["maximum_posts"] for k in parts),145)
        for name in ("latest-derivative.zip","retained-failure-wrapper.zip","original-inspection.zip"):
            self.assertEqual(budget["roles"]["archives/"+name]["transport"],"base64")

    def test12_archives_are_parts_only_and_never_whole_binary_posts(self):
        raw=b"\x00\xffZIP-payload"
        payloads={"archives/"+name:{"body":raw,"transport":"base64"} for name in
                  ("latest-derivative.zip","retained-failure-wrapper.zip","original-inspection.zip")}
        with publication_fixture(payloads) as (blobs,calls):
            for name in payloads:
                record=A.deliver(name,raw)
                self.assertIs(record["whole_hosted"],False)
                self.assertEqual(A.reconstruct_delivery(record,readback(blobs)),raw)
            self.assertTrue(all(name.startswith("parts/archives/") and body!=raw for name,body in calls))
            self.assertNotIn("archive/original.zip",[name for name,_ in calls])

    def test13_multibyte_utf8_crosses_parts_with_exact_raw_inverse(self):
        raw=b"x"*(A.RAW_PART_BYTES-1)+"\u96ea\u6d41".encode("utf-8")+b"tail"
        with publication_fixture({"report":{"body":raw,"transport":"base64"}}) as (blobs,calls):
            record=A.deliver("report",raw)
            self.assertEqual(len(record["parts"]),2)
            self.assertEqual(A.reconstruct_delivery(record,readback(blobs)),raw)
            self.assertTrue(all(len(body)<=1048577 for _,body in calls))
            self.assertEqual(record["whole"],A.pin(raw))

    def test14_small_direct_utf8_and_large_report_transport_are_distinct(self):
        small='{"word":"\u96ea"}\n'.encode("utf-8");large=b"x"*(A.DIRECT_BYTES+1)
        payloads={"small":{"body":small,"transport":"utf8"},"large":{"body":large,"transport":"base64"}}
        with publication_fixture(payloads) as (blobs,_):
            one=A.deliver("small",small);two=A.deliver("large",large)
            self.assertIs(one["whole_hosted"],True);self.assertIs(two["whole_hosted"],False)
            self.assertEqual(A.reconstruct_delivery(one,readback(blobs)),small)
            self.assertEqual(A.reconstruct_delivery(two,readback(blobs)),large)

    def test15_bad_base64_newline_readback_and_whole_pin_refused(self):
        raw=b"retained\x00"
        with publication_fixture({"r":{"body":raw,"transport":"base64"}}) as (blobs,_):
            record=A.deliver("r",raw)
            for bad in (b"***\n",base64.b64encode(raw),base64.b64encode(raw)+b"\n\n"):
                bad_record=copy.deepcopy(record);bad_record["parts"][0]["base64_utf8"]=A.pin(bad)
                with self.subTest(bad=bad),self.assertRaises((ValueError,base64.binascii.Error)):
                    A.reconstruct_delivery(bad_record,lambda _:bad)
            wrong=copy.deepcopy(record);wrong["whole"]["sha256"]="0"*64
            with self.assertRaises(ValueError):A.reconstruct_delivery(wrong,readback(blobs))
            with self.assertRaises(ValueError):A.reconstruct_delivery(record,lambda _:b"wrong\n")

    def test16_part_order_offsets_types_and_omissions_refused(self):
        raw=b"x"*(A.RAW_PART_BYTES+2)
        with publication_fixture({"r":{"body":raw,"transport":"base64"}}) as (blobs,_):
            record=A.deliver("r",raw)
            variants=[]
            bad=copy.deepcopy(record);bad["parts"].reverse();variants.append(bad)
            bad=copy.deepcopy(record);bad["parts"].pop();variants.append(bad)
            bad=copy.deepcopy(record);bad["parts"].append(copy.deepcopy(bad["parts"][-1]));variants.append(bad)
            bad=copy.deepcopy(record);bad["parts"][0]["offset"]=False;variants.append(bad)
            for n,bad in enumerate(variants):
                with self.subTest(n=n),self.assertRaises(ValueError):A.reconstruct_delivery(bad,readback(blobs))

    def test17_latest_metadata_exact_producer_and_original_artifact_refusal(self):
        values=metadata_fixture();A.derivative_metadata(values,CFG)
        for role,key,value in (("artifact","id",18390681241),("artifact","expired",True),
                               ("run","run_attempt",True),("job","head_sha","0"*40),("job","conclusion","failure")):
            bad=copy.deepcopy(values);bad[role][key]=value
            with self.subTest(role=role,key=key),self.assertRaises(ValueError):A.derivative_metadata(bad,CFG)

    def test18_synthetic_root_event_exact_parent_and_separate_derivative_lease(self):
        x,files,now,env,event=root_fixture();raw=A.encoded(x)
        grant,provider=A.root_scope(raw,A.pin(raw),CFG,files,now,env,event)
        self.assertEqual(grant,x);self.assertEqual(provider["run_id"],"999999")
        for key,value in (("before","d"*40),("forced",True),("created",True)):
            bad=copy.deepcopy(event);bad[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):
                A.root_scope(raw,A.pin(raw),CFG,files,now,env,bad)

    def test19_root_counts_types_promotions_expiry_and_pins_refused(self):
        x,files,now,env,event=root_fixture()
        for key,value in (("original_inspection_ZIP_requests",1),("latest_derivative_ZIP_requests",True),
                          ("whole_original_zip_create_requests",1),("automatic_retry",True),
                          ("formatting_authority",{}),("native_acceptance",True)):
            bad=copy.deepcopy(x);bad[key]=value;raw=A.encoded(bad)
            with self.subTest(key=key),self.assertRaises(ValueError):
                A.root_scope(raw,A.pin(raw),CFG,files,now,env,event)
        bad=copy.deepcopy(x);bad["latest_derivative"]["attempt"]=1.0;raw=A.encoded(bad)
        with self.assertRaises(ValueError):A.root_scope(raw,A.pin(raw),CFG,files,now,env,event)
        raw=A.encoded(x)
        with self.assertRaises(ValueError):A.root_scope(raw,A.pin(raw),CFG,files,now+86400,env,event)
        wrong=A.pin(raw);wrong["git_blob"]="0"*40
        with self.assertRaises(ValueError):A.root_scope(raw,wrong,CFG,files,now,env,event)

    def test20_historical_uncertain_write_preserved_not_accepted_or_retried(self):
        failure,journal,pending=A.failure_records(FAILURE,JOURNAL,CFG)
        self.assertEqual(pending["state"],"INTENT_NO_RETRY")
        self.assertEqual(journal["immutable_blob_readbacks"],0)
        self.assertEqual(failure["published"],{})
        self.assertNotIn("HTTP_status",failure)
        for field,value in (("immutable_blob_readbacks",1),("immutable_blob_create_intents",2)):
            j=copy.deepcopy(journal);j[field]=value;f=copy.deepcopy(failure);f["journal"]=j
            jr,fr=A.encoded(j),A.encoded(f);cfg=copy.deepcopy(CFG)
            cfg["historical_failure"]["journal"]=A.pin(jr);cfg["historical_failure"]["record"]=A.pin(fr)
            with self.subTest(field=field),self.assertRaises(ValueError):A.failure_records(fr,jr,cfg)
        j=copy.deepcopy(journal);j["pending_immutable_write"]["state"]="ACKNOWLEDGED"
        f=copy.deepcopy(failure);f["journal"]=j;jr,fr=A.encoded(j),A.encoded(f);cfg=copy.deepcopy(CFG)
        cfg["historical_failure"]["journal"]=A.pin(jr);cfg["historical_failure"]["record"]=A.pin(fr)
        with self.assertRaises(ValueError):A.failure_records(fr,jr,cfg)

    def test21_exact_case_receipt_rejects_skips_missing_cases_and_wrong_provider(self):
        names=sorted(n for n in dir(ResumeTests) if n.startswith("test"));files=A.local_files()
        provider={"run_id":"999999","attempt":"1","head":"b"*40,"job":"custody"}
        row={"schema":"p196.retained-format-custody.owned-cases.v1","status":"PASS","testsRun":24,
             "case_names":names,"started":names,"passed":names,"failures":[],"errors":[],"skipped":[],
             "expectedFailures":[],"unexpectedSuccesses":[],"source_files_before":files,"source_files_after":files,
             "provider":provider,"endpoint_requests":0,"native_execution":False}
        A.validate_resume_cases(A.encoded(row),files,provider)
        for key,value in (("testsRun",23),("passed",names[:-1]),("skipped",[["one","skip"]]),("endpoint_requests",False)):
            bad=copy.deepcopy(row);bad[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):A.validate_resume_cases(A.encoded(bad),files,provider)
        with self.assertRaises(ValueError):A.validate_resume_cases(A.encoded(row),files,{**provider,"head":"c"*40})

    def test22_unbudgeted_pending_duplicate_and_oversized_posts_refused(self):
        old=A.BUDGET
        try:
            A.BUDGET=None
            with self.assertRaises(ValueError):A.bounded_post("x",b"x")
        finally:A.BUDGET=old
        with publication_fixture({"x":{"body":b"x","transport":"utf8"}}) as (_,calls):
            A.M.J["pending_immutable_write"]={"state":"INTENT_NO_RETRY"}
            with self.assertRaises(ValueError):A.deliver("x",b"x")
            self.assertEqual(calls,[])
            A.M.J["pending_immutable_write"]=None
            with self.assertRaises(ValueError):A.bounded_post("x",b"x"*(A.MAX_PART_BYTES+1))
            A.deliver("x",b"x")
            with self.assertRaises(ValueError):A.deliver("x",b"x")
            with self.assertRaises(ValueError):A.deliver("unknown",b"x")

    def test23_once_only_derivative_requests_do_not_touch_original_counters(self):
        previous=A.M.J
        try:
            A.M.J={"derivative_requests":{"run":0,"job":0,"artifact":0,"ZIP":0},
                   "latest_derivative_ZIP_requests":0,"original_inspection_ZIP_requests":0}
            with mock.patch.object(A.M,"persist_journal") as persisted:
                for key in ("run","job","artifact","ZIP"):A.once(key)
                self.assertEqual(persisted.call_count,4)
                with self.assertRaises(ValueError):A.once("ZIP")
                with self.assertRaises(ValueError):A.once("original_ZIP")
                self.assertEqual(A.M.J["latest_derivative_ZIP_requests"],1)
                self.assertEqual(A.M.J["original_inspection_ZIP_requests"],0)
        finally:A.M.J=previous

    def test24_literal_parser_renderer_inverse_and_old32_source_pins(self):
        original_module=A.C.load(A.OLD/"test_archive_inspection.py","resume_literal_pair_fixture",CFG["original_tests"])
        result=original_module.pair_call(original_module.pair_fixture())
        self.assertTrue(result["full_original_byte_inverse"]);self.assertFalse(result["map_written"])
        f=original_module.pair_fixture();f[3]["pairs"][0]["after"]+=" "
        with self.assertRaises(ValueError):original_module.pair_call(f)
        self.assertEqual(A.C.CONFIG_PIN,CFG["original_configuration"])
        self.assertEqual(A.pin((A.OLD/"archive_inspection.py").read_bytes()),CFG["original_adapter"])
        self.assertEqual(OLD["limits"]["regular_files"],2085)
        self.assertEqual(OLD["pair_payload"]["part_count"],25)
        self.assertEqual(A.M.J["original_artifact_endpoint_requests"],0)
        self.assertEqual(A.M.J["immutable_blob_create_intents"],0)

class Result(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started=[];self.passed=[]
    def startTest(self,test):self.started.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):self.passed.append(test._testMethodName);super().addSuccess(test)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(ResumeTests) if n.startswith("test"))
    before=A.local_files()
    result=unittest.TextTestRunner(verbosity=2,resultclass=Result).run(unittest.defaultTestLoader.loadTestsFromTestCase(ResumeTests))
    after=A.local_files()
    status="PASS" if result.wasSuccessful() and result.testsRun==24 and not result.skipped and before==after else "FAIL"
    report={"schema":"p196.retained-format-custody.owned-cases.v1","status":status,"testsRun":result.testsRun,
            "case_names":names,"started":result.started,"passed":result.passed,
            "failures":[[str(a),b] for a,b in result.failures],"errors":[[str(a),b] for a,b in result.errors],
            "skipped":[[str(a),b] for a,b in result.skipped],"expectedFailures":[[str(a),b] for a,b in result.expectedFailures],
            "unexpectedSuccesses":[str(a) for a in result.unexpectedSuccesses],
            "source_files_before":before,"source_files_after":after,
            "provider":{"run_id":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
                        "head":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_JOB")},
            "endpoint_requests":0,"native_execution":False}
    raw=A.encoded(report)
    if len(raw)>1048576:raise SystemExit("Bounded complete local-case report")
    destination=Path(sys.argv[2]).absolute()
    with destination.open("xb") as out:out.write(raw)
    if destination.read_bytes()!=raw:raise SystemExit("Exact case report inverse")
    raise SystemExit(0 if status=="PASS" else 1)
