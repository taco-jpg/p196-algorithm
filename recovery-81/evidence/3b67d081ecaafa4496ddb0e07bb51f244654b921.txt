"""Local Git/file and process fixtures; no original acquisition or CI grant."""
import copy,hashlib,importlib.util,json,os,signal,subprocess,sys,tempfile,time,unittest
from pathlib import Path
from unittest import mock
import derive_native as D

HELPER=Path(os.environ.get("P196_ORIGIN_HELPER",str(Path(__file__).resolve().parents[1]/"source100-tools/tools/historical_origins.py"))).resolve()
SPEC=importlib.util.spec_from_file_location("exact_adopted_historical_origins",HELPER)
H=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(H)
if D.measure_file(HELPER,24571)!={"bytes":24571,"git_blob":"e620f910e6b40b2dc10b5e4507c00b96f15b205b","sha256":"7500273c994d388b86a5f6662876b8f1449e97e7c5fe00036426ee1253683e09"}:
    raise RuntimeError("Exact adopted helper is required")
LIMITS=json.loads((Path(__file__).with_name("contract.json")).read_text())["limits"]

class NativeDerivationTests(unittest.TestCase):
    def setUp(self):
        self.temporary=tempfile.TemporaryDirectory();self.addCleanup(self.temporary.cleanup)
        self.root=Path(self.temporary.name);self.repo=self.root/"repo";self.repo.mkdir()
        self.git("init","-q");self.git("config","core.autocrlf","false");self.git("config","core.filemode","true")
        self.put("old/page.md",b"# Exact {context}\n")
        self.put("old/run.sh",b"#!/bin/sh\nexit 0\n",0o755)
        self.first=self.commit("first local original")
        self.put("other/page.md",b"# Exact {context}\n")
        self.second=self.commit("second local original")
        self.put("research/dynamics/package/page.md",b"# Exact {context}\n")
        self.put("research/dynamics/package/run.sh",b"#!/bin/sh\nexit 0\n",0o755)
        self.current=self.commit("canonical fixture")
        self.requests=[self.row("research/dynamics/package/page.md",[(self.second,"other/page.md")]),self.row("research/dynamics/package/run.sh",[(self.first,"old/run.sh")])]
        first=self.row("research/dynamics/package/page.md",[(self.first,"old/page.md")])
        measured=H.measure_current(self.repo,first["path"])
        self.document={"schema_version":1,"base_commit":self.first,"moves":[],"edits":[],"new_files":[{"path":first["path"],"blob":first["blob"],"mode":first["mode"],"bytes":first["bytes"],"sha256":measured["sha256"],"reference_policy":"historical","immutable_evidence":True,"post_baseline_origin":{k:first["origins"][0][k] for k in ("source_commit","source_path","source_blob","source_mode","reference_policy")}}]}
        self.envelope={"schema":"p196.historical-origin-requests.v1","historical_origin_requests":self.requests,"operative_historical_origins":None,"counts":{"source_occurrences":2,"duplicate_qualified_occurrences":0}}

    def git(self,*arguments):
        return D.local_git(self.repo,list(arguments))
    def put(self,name,raw,mode=0o644):
        target=self.repo/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw);target.chmod(mode)
        return target
    def commit(self,message):
        self.git("add","-A");self.git("-c","user.name=Native derivation fixture","-c","user.email=fixture@example.invalid","commit","-qm",message)
        return self.git("rev-parse","HEAD").decode().strip()
    def row(self,name,origins):
        actual=H.measure_current(self.repo,name)
        return {"path":name,"blob":actual["git_blob_sha1"],"mode":actual["mode"],"bytes":actual["bytes"],"reference_policy":"historical","immutable_evidence":True,"origins":[{"source_commit":commit,"source_path":path,"source_blob":actual["git_blob_sha1"],"source_mode":actual["mode"],"bytes":actual["bytes"],"reference_policy":"historical"} for commit,path in origins]}
    def domain(self):
        return D.build_domain(H,self.document,self.envelope,LIMITS)
    def measured(self):
        return H.derive_historical_origins(self.repo,self.envelope,migration=self.document)

    def test_01_real_git_measured_union_and_complete_inverse(self):
        before=D.json_bytes(self.document);requests=copy.deepcopy(self.envelope)
        rows=self.measured();domain=self.domain();projection=D.measured_projection(H,self.document,rows,domain)
        self.assertEqual(projection["canonical_paths"],2);self.assertEqual(projection["qualified_origins"],3)
        self.assertEqual(self.envelope,requests);self.assertEqual(D.json_bytes(self.document),before)
        table,insertion,after,inverse=D.candidate_insertion(before,rows)
        offset=inverse["offset"];self.assertEqual(after[:offset]+after[offset+len(insertion):],before)
        self.assertEqual(D.strict_json(table),rows);self.assertEqual(inverse["before"],D.pin_bytes(before))
        for row in rows:self.assertEqual(row["sha256"],hashlib.sha256((self.repo/row["path"]).read_bytes()).hexdigest())

    def test_02_finite_domain_has_only_request_and_legacy_commits(self):
        domain=self.domain();self.assertEqual(domain["commits"],sorted([self.first,self.second]))
        self.assertNotIn(self.current,domain["commits"]);self.assertEqual(domain["legacy_commits"],[self.first])
        self.assertEqual(len(D.inspect_local_commits(self.repo,domain["commits"])),1)

    def test_03_executable_tuple_is_measured_and_retained(self):
        row=next(row for row in self.measured() if row["path"].endswith("run.sh"))
        self.assertEqual(row["mode"],"100755");self.assertEqual(row["origins"][0]["source_mode"],"100755")

    def test_04_changed_current_payload_is_refused(self):
        self.put(self.requests[0]["path"],b"changed\n")
        with self.assertRaisesRegex(ValueError,"actual canonical"):self.measured()

    def test_05_missing_original_commit_is_refused(self):
        self.requests[1]["origins"][0]["source_commit"]="f"*40
        with self.assertRaises((ValueError,subprocess.CalledProcessError)):self.measured()

    def test_06_wrong_original_path_is_refused(self):
        self.requests[1]["origins"][0]["source_path"]="old/missing.sh"
        with self.assertRaisesRegex(ValueError,"tuple mismatch"):self.measured()

    def test_07_unmeasured_request_digest_is_refused(self):
        self.requests[0]["sha256"]="a"*64
        with self.assertRaisesRegex(ValueError,"Exact historical payload fields"):self.domain()

    def test_08_duplicate_qualified_destination_is_refused(self):
        row=copy.deepcopy(self.requests[0]);row["path"]="research/another/page.md";self.requests.append(row)
        with self.assertRaisesRegex(D.Refusal,"qualified original destination"):self.domain()

    def test_09_duplicate_request_path_and_byte_bounds_are_refused(self):
        self.requests.append(copy.deepcopy(self.requests[0]))
        with self.assertRaisesRegex(D.Refusal,"Duplicate request path"):self.domain()
        self.requests.pop();limited=dict(LIMITS,maximum_selected_payload_bytes=1)
        with self.assertRaisesRegex(D.Refusal,"byte bounds"):D.build_domain(H,self.document,self.envelope,limited)

    def test_10_missing_or_added_measured_row_is_refused(self):
        rows=self.measured()
        with self.assertRaisesRegex(D.Refusal,"omitted or added"):D.measured_projection(H,self.document,rows[:1],self.domain())
        extra=copy.deepcopy(rows[0]);extra["path"]="research/extra.md"
        with self.assertRaises(ValueError):D.measured_projection(H,self.document,rows+[extra],self.domain())

    def test_11_manifest_whitespace_and_quoted_braces_inverse(self):
        before=b'{"nested":{"x":"} \\\" {"},"unchanged":[1,2]} \r\n\t'
        table,inserted,after,inverse=D.candidate_insertion(before,self.measured())
        offset=inverse["offset"];self.assertEqual(after[:offset]+after[offset+len(inserted):],before)
        decoded=D.strict_json(after);decoded.pop("historical_origins");self.assertEqual(decoded,D.strict_json(before))

    def test_12_existing_field_and_duplicate_json_key_are_refused(self):
        for raw in (b'{"historical_origins":[]}',b'{"x":1,"x":2}',b'{}'):
            with self.subTest(raw=raw),self.assertRaises(D.Refusal):D.candidate_insertion(raw,[])

    def test_13_tampered_inverse_fails_whole_before_pin(self):
        before=D.json_bytes(self.document);_,inserted,after,inverse=D.candidate_insertion(before,self.measured())
        changed=bytearray(after);changed[1]^=1
        offset=inverse["offset"];restored=bytes(changed[:offset]+changed[offset+len(inserted):])
        self.assertNotEqual(D.pin_bytes(restored),inverse["before"])
        self.assertEqual(D.restore_candidate(after,inserted,inverse),before)
        with self.assertRaises(D.Refusal):D.restore_candidate(bytes(changed),inserted,inverse)
        wrong=copy.deepcopy(inverse);wrong["offset"]+=1
        with self.assertRaises(D.Refusal):D.restore_candidate(after,inserted,wrong)

    def test_14_regular_input_symlink_and_mode_mismatch_are_refused(self):
        target=self.repo/self.requests[0]["path"];alias=self.repo/"alias";alias.symlink_to(target)
        with self.assertRaises(D.Refusal):D.regular_path(self.repo,"alias")
        actual=D.measure_file(target,1000);row={"path":self.requests[0]["path"],"mode":"100755",**actual}
        with self.assertRaisesRegex(D.Refusal,"Pinned input"):D.selected_input(self.repo,row)

    def test_15_no_lazy_fetch_replace_or_injected_git_environment(self):
        with mock.patch.dict(os.environ,{"GIT_CONFIG_COUNT":"1","GIT_CONFIG_VALUE_0":"changed","GIT_TRACE":"1","GITHUB_TOKEN":"synthetic","P196_ORIGIN_GIT_READ_TOKEN":"synthetic"}):
            environment=D.no_git_environment()
        self.assertEqual(environment["GIT_NO_REPLACE_OBJECTS"],"1");self.assertEqual(environment["GIT_NO_LAZY_FETCH"],"1")
        self.assertEqual(environment["GIT_ALLOW_PROTOCOL"],"")
        for name in ("GIT_CONFIG_COUNT","GIT_CONFIG_VALUE_0","GIT_TRACE","GITHUB_TOKEN","P196_ORIGIN_GIT_READ_TOKEN"):self.assertNotIn(name,environment)

    def test_16_exact_fetch_argv_and_batch_shape(self):
        command=D.fetch_command([self.first,self.second])
        self.assertIn("--filter=blob:none",command);self.assertIn("--depth=1",command);self.assertIn("--no-write-fetch-head",command)
        self.assertEqual(command[-4:],["--","origin",self.first,self.second])
        for batch in ([self.first]*2,[],[self.first.upper()],self.first,[str(i) for i in range(17)]):
            with self.subTest(batch=batch),self.assertRaises(D.Refusal):D.fetch_command(batch)

    def test_17_ephemeral_fetch_header_is_environment_only(self):
        token="fixture-secret-no-acquisition";environment,header=D.fetch_environment(token)
        self.assertEqual(environment["GIT_CONFIG_KEY_0"],"http.https://github.com/.extraheader")
        self.assertEqual(environment["GIT_CONFIG_VALUE_0"],header);self.assertNotIn(token," ".join(D.fetch_command([self.first])))
        for bad in (None,"",[token],"a\nb"):
            with self.subTest(bad=bad),self.assertRaises(D.Refusal):D.fetch_environment(bad)

    def test_18_configuration_redirection_is_refused(self):
        self.git("config","http.https://github.com/.extraheader","fixture")
        with self.assertRaisesRegex(D.Refusal,"persistent acquisition"):D.config_names(self.repo)

    def test_19_actual_commit_locality_and_replacement_refusal(self):
        self.assertEqual(len(D.inspect_local_commits(self.repo,[self.first,self.second])),1)
        self.git("replace",self.first,self.second)
        with self.assertRaisesRegex(D.Refusal,"replacement refs"):D.git_state(self.repo)

    def test_20_original_worktree_identity_count_and_ref_inventory(self):
        tree=self.git("rev-parse","HEAD^{tree}").decode().strip()
        before=D.git_state(self.repo,{"commit":self.current,"tree":tree,"files":5})
        self.assertEqual(before["files"],5);self.assertEqual(before["status"],D.pin_bytes(b""))
        with self.assertRaisesRegex(D.Refusal,"file count"):D.git_state(self.repo,{"commit":self.current,"tree":tree,"files":4})

    def test_21_network_namespace_and_owner_refusals(self):
        plan={"acquisition_environment":{"network_namespace":"net:[old]","uid":1001,"gid":1002}}
        with mock.patch.object(D.os,"readlink",return_value="net:[new]"),mock.patch.object(D.socket,"if_nameindex",return_value=[(1,"lo")]),mock.patch.object(D.os,"getuid",return_value=1001),mock.patch.object(D.os,"getgid",return_value=1002):
            self.assertEqual(D.offline_environment(plan)["uid"],1001)
            with mock.patch.object(D.os,"readlink",return_value="net:[old]"),self.assertRaises(D.Refusal):D.offline_environment(plan)
            with mock.patch.object(D.socket,"if_nameindex",return_value=[(1,"lo"),(2,"eth0")]),self.assertRaises(D.Refusal):D.offline_environment(plan)
            with mock.patch.dict(os.environ,{"GH_TOKEN":"synthetic"}),self.assertRaises(D.Refusal):D.offline_environment(plan)

    def test_22_owned_command_complete_large_stdin_and_streams(self):
        raw=b"z"*2097152
        code,out,err=D.run_owned([sys.executable,"-B","-c","import sys; data=sys.stdin.buffer.read();sys.stdout.buffer.write(data);sys.stderr.write('fixture\\n')"],cwd=self.root,env=D.no_git_environment(),timeout=10,limit=3000000,stdin=raw)
        self.assertEqual((code,out,err),(0,raw,b"fixture\n"))

    def test_23_owned_timeout_kills_its_child(self):
        pidfile=self.root/"pid.txt"
        script="import os,time;open(%r,'w').write(str(os.getpid()));time.sleep(30)"%str(pidfile)
        with self.assertRaisesRegex(D.Refusal,"timeout"):D.run_owned([sys.executable,"-B","-c",script],cwd=self.root,env=D.no_git_environment(),timeout=0.25,limit=1024)
        pid=int(pidfile.read_text())
        with self.assertRaises(ProcessLookupError):os.kill(pid,0)

    def test_24_owned_output_bound_and_startup_failure(self):
        with self.assertRaisesRegex(D.Refusal,"output bound"):D.run_owned([sys.executable,"-B","-c","import sys;sys.stdout.write('x'*100000)"],cwd=self.root,env=D.no_git_environment(),timeout=5,limit=1000)
        with self.assertRaises(FileNotFoundError):D.run_owned(["/nonexistent/p196-test-fixture"],cwd=self.root,env=D.no_git_environment(),timeout=1,limit=100)

    def test_25_existing_output_is_not_overwritten(self):
        out=self.root/"outputs";out.mkdir();D.atomic_output(out,"one.json",b"original")
        with self.assertRaises(D.Refusal):D.atomic_output(out,"one.json",b"changed")
        self.assertEqual((out/"one.json").read_bytes(),b"original")

    def journal_fixture(self):
        out=self.root/"journal";out.mkdir()
        commits=["%040x"%n for n in range(1,18)]
        plan={"domain":{"commits":commits},"source":{"commit":"a"*40},"ci":{"commit":"b"*40},"inputs":{"fixture":"literal"}}
        planpin=D.pin_bytes(D.json_bytes(plan));records=[]
        with (out/"fetch_events.jsonl").open("xb") as events:
            for start in range(0,len(commits),16):
                i=len(records);batch=commits[start:start+16]
                D.journal_event(events,{"ordinal":i,"state":"INTENT","commits":batch})
                row={"ordinal":i,"commits":batch,"command":D.fetch_command(batch),"returncode":0,"stdout":D.atomic_output(out,"fetch-%03d.stdout.log"%i,b""),"stderr":D.atomic_output(out,"fetch-%03d.stderr.log"%i,b"fixture diagnostic\n")}
                records.append(row);D.journal_event(events,{"ordinal":i,"state":"RETURNED","record":row})
        journal={"schema":"p196.native-historical-origin-fetch-journal.v1","plan":planpin,"complete":True,"records":records,"commits":commits,"source_before":plan["source"],"source_after":plan["source"],"ci_before":plan["ci"],"ci_after":plan["ci"],"inputs_before":plan["inputs"],"inputs_after":plan["inputs"],"fetch_head_before":None,"fetch_head_after":None,"refs_changed":False,"credential_persistence":False,"original_Actions_requests":0,"events":D.measure_file(out/"fetch_events.jsonl",100000)}
        (out/"fetch_journal.json").write_bytes(D.json_bytes(journal))
        return out,plan,planpin,journal

    def test_26_complete_intent_result_batch_journal(self):
        out,plan,planpin,journal=self.journal_fixture()
        result,identity=D.validate_fetch_journal(out,plan,planpin)
        self.assertEqual(result,journal);self.assertEqual(len(result["records"]),2)
        self.assertEqual(identity,D.pin_bytes((out/"fetch_journal.json").read_bytes()))

    def test_27_incomplete_or_changed_fetch_domain_refusal(self):
        out,plan,planpin,journal=self.journal_fixture()
        for mutate in (lambda x:x.update(complete=False),lambda x:x["commits"].append("f"*40),lambda x:x["records"].pop()):
            changed=copy.deepcopy(journal);mutate(changed);(out/"fetch_journal.json").write_bytes(D.json_bytes(changed))
            with self.assertRaises(D.Refusal):D.validate_fetch_journal(out,plan,planpin)

    def test_28_lost_diagnostic_or_return_event_is_refused(self):
        out,plan,planpin,journal=self.journal_fixture()
        original=(out/"fetch-000.stderr.log").read_bytes();(out/"fetch-000.stderr.log").write_bytes(b"changed")
        with self.assertRaises(D.Refusal):D.validate_fetch_journal(out,plan,planpin)
        (out/"fetch-000.stderr.log").write_bytes(original)
        events=(out/"fetch_events.jsonl").read_bytes().splitlines();(out/"fetch_events.jsonl").write_bytes(b"\n".join(events[:-1])+b"\n")
        with self.assertRaises(D.Refusal):D.validate_fetch_journal(out,plan,planpin)

    def test_29_changed_source_or_fetch_head_is_refused(self):
        out,plan,planpin,journal=self.journal_fixture()
        for key,value in (("source_after",{"commit":"f"*40}),("fetch_head_after",D.pin_bytes(b"new")),("credential_persistence",True),("original_Actions_requests",1)):
            changed=copy.deepcopy(journal);changed[key]=value;(out/"fetch_journal.json").write_bytes(D.json_bytes(changed))
            with self.assertRaises(D.Refusal):D.validate_fetch_journal(out,plan,planpin)

    def test_30_fetch_startup_failure_keeps_intent_and_removes_token(self):
        out=self.root/"interrupted";out.mkdir()
        plan={"acquisition_environment":{"network_namespace":os.readlink("/proc/self/ns/net"),"uid":os.getuid()},"domain":{"commits":[self.first]}}
        ctx={"out":out,"source":self.repo,"contract":{"acquisition":{"origin_urls":["https://github.com/taco-jpg/p196-algorithm"],"credential_environment":"P196_ORIGIN_GIT_READ_TOKEN"},"limits":{"command_wall_seconds":1,"fetch_output_bytes":1000}}}
        with mock.patch.dict(os.environ,{"P196_ORIGIN_GIT_READ_TOKEN":"synthetic-no-network"}),mock.patch.object(D,"checked_plan",return_value=(plan,D.pin_bytes(D.json_bytes(plan)))),mock.patch.object(D,"local_git",return_value=b"https://github.com/taco-jpg/p196-algorithm\n"),mock.patch.object(D,"config_names",return_value=[]),mock.patch.object(D,"run_owned",side_effect=FileNotFoundError("synthetic startup failure")):
            with self.assertRaises(FileNotFoundError):D.acquire(ctx)
            self.assertNotIn("P196_ORIGIN_GIT_READ_TOKEN",os.environ)
        self.assertFalse((out/"fetch_journal.json").exists())
        self.assertEqual([D.strict_json(line)["state"] for line in (out/"fetch_events.jsonl").read_bytes().splitlines()],["INTENT"])

    def test_31_dirty_worktree_is_refused(self):
        self.put("untracked.txt",b"new")
        with self.assertRaisesRegex(D.Refusal,"not clean"):D.git_state(self.repo)

    def test_32_sigterm_routes_through_owned_child_cleanup(self):
        pidfile=self.root/"owned.pid"
        script="import sys,signal;sys.path.insert(0,%r);import derive_native as D\ndef stop(n,f):raise D.Refusal('fixture signal')\nsignal.signal(signal.SIGTERM,stop)\ntry:D.run_owned([sys.executable,'-B','-c',%r],cwd=%r,env=D.no_git_environment(),timeout=30,limit=1000)\nexcept D.Refusal:sys.exit(7)\n"%(str(Path(D.__file__).parent),"import os,time;open(%r,'w').write(str(os.getpid()));time.sleep(30)"%str(pidfile),str(self.root))
        process=subprocess.Popen([sys.executable,"-B","-c",script],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        self.addCleanup(lambda:process.kill() if process.poll() is None else None)
        deadline=time.monotonic()+5
        while not pidfile.exists() and time.monotonic()<deadline:time.sleep(0.01)
        self.assertTrue(pidfile.exists());child=int(pidfile.read_text());process.send_signal(signal.SIGTERM)
        stdout,stderr=process.communicate(timeout=5)
        self.assertEqual((process.returncode,stdout,stderr),(7,b"",b""))
        with self.assertRaises(ProcessLookupError):os.kill(child,0)

class RecordedResult(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.rows=[]
    def addSuccess(self,test):
        super().addSuccess(test);self.rows.append({"id":test.id(),"status":"PASS"})
    def addFailure(self,test,err):
        super().addFailure(test,err);self.rows.append({"id":test.id(),"status":"FAIL"})
    def addError(self,test,err):
        super().addError(test,err);self.rows.append({"id":test.id(),"status":"ERROR"})
    def addSkip(self,test,reason):
        super().addSkip(test,reason);self.rows.append({"id":test.id(),"status":"SKIP"})
    def addExpectedFailure(self,test,err):
        super().addExpectedFailure(test,err);self.rows.append({"id":test.id(),"status":"EXPECTED_FAILURE"})
    def addUnexpectedSuccess(self,test):
        super().addUnexpectedSuccess(test);self.rows.append({"id":test.id(),"status":"UNEXPECTED_SUCCESS"})

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(NativeDerivationTests)
    selected=[test.id() for test in suite];D.require(len(selected)==len(set(selected))==32,"Complete unfiltered 32-case domain")
    started=time.monotonic();result=unittest.TextTestRunner(verbosity=2,resultclass=RecordedResult).run(suite)
    accepted=result.wasSuccessful() and result.testsRun==32 and [row["id"] for row in result.rows]==selected and all(row["status"]=="PASS" for row in result.rows)
    report={"schema":"p196.native-origin-deriver-local-cases.v1","expected_ids":selected,"results":result.rows,"tests_run":result.testsRun,"accepted":accepted,"elapsed_seconds":time.monotonic()-started,"helper":D.measure_file(HELPER,24571),"driver":D.measure_file(Path(D.__file__),262144),"tests":D.measure_file(Path(__file__),131072),"actual_acquisition":False,"production_derivation":False,"native_acceptance":False}
    if "P196_ORIGIN_CASE_REPORT" in os.environ:
        destination=Path(os.environ["P196_ORIGIN_CASE_REPORT"]).resolve();destination.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        D.atomic_output(destination.parent,destination.name,D.json_bytes(report))
    raise SystemExit(0 if accepted else 1)
