#!/usr/bin/env python3
"""Exercise original BFive and W reuse using authenticated text and mocked acquisition.

No fixture holds an original proof object or archive. Positive contract checks
use genuine saved text; acquisition stops before any original ZIP is returned.
"""
import copy, hashlib, importlib.util, json, os, stat, sys, tempfile, types, unittest, zipfile
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
WORKFLOW = ".github/workflows/research-direct196-b-finite3-native.yml"

class ArchiveBoundaryReached(Exception):
    pass

class AuthenticationBoundaryReached(Exception):
    pass

class OriginalTwoContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path.cwd().resolve()
        cls.policy_path=cls.root/CONTROL/"policy.json"
        raw=cls.policy_path.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
            raise AssertionError("actual current Y-only policy")
        cls.policy=json.loads(raw)
        def load(path,label):
            source=cls.root/path
            if hashlib.sha256(source.read_bytes()).hexdigest()!=cls.policy["program_sha256"][path]:
                raise AssertionError("pinned original-two fixture import")
            spec=importlib.util.spec_from_file_location(label,source)
            module=importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        prior=load(CONTROL+"/test_resume_one.py","b_resume_two_prior_fixture")
        prior.OriginalOneContracts.setUpClass()
        parent=prior.OriginalOneContracts
        for name in ("common","one","eight","utility","previous","eight_descriptor",
                     "original323_raw","accepted323","eight_bindings"):
            setattr(cls,name,getattr(parent,name))
        cls.one_descriptor=parent.descriptor
        cls.one_records=parent.records
        cls.two=load(CONTROL+"/resume_two.py","b_resume_two_restore_test")
        cls.descriptor=cls.two.load_descriptor(cls.root,cls.common,cls.policy,cls.one)
        def data(name):
            path=CONTROL+"/"+name
            return cls.common.jread(cls.common.pinned(cls.root,path,cls.policy["program_sha256"][path]))
        cls.sources=data("original_two_fixture_sources.json")
        cls.metadata=data("original_two_metadata_fixture.json")
        cls.texts={}
        for name,parts in cls.sources["original_two"].items():
            chunks=[]
            for pin in parts:
                raw=cls.common.pinned(cls.root,pin["path"],pin["sha256"]).read_bytes()
                if len(raw)!=pin["bytes"]:
                    raise AssertionError("exact original-two text fragment length")
                chunks.append(raw)
            cls.texts[name]=b"".join(chunks)
        cls.two.validate_texts(cls.texts,cls.descriptor)
        cls.records={name:json.loads(raw) for name,raw in cls.texts.items() if name.endswith(".json")}

    def contract(self,records=None,descriptor=None,policy=None,texts=None,one_descriptor=None):
        return self.two.validate_contract(self.texts if texts is None else texts,
            self.records if records is None else records,
            self.descriptor if descriptor is None else descriptor,
            self.policy if policy is None else policy,
            self.one_descriptor if one_descriptor is None else one_descriptor,
            self.utility.audit_axioms)

    def base(self,descriptor=None,records=None,accepted323=None,eight_bindings=None):
        return self.two.validate_base(self.descriptor if descriptor is None else descriptor,
            self.records if records is None else records,self.one_descriptor,self.one_records,
            self.accepted323 if accepted323 is None else accepted323,
            self.eight_bindings if eight_bindings is None else eight_bindings,
            self.eight_descriptor,self.policy,self.one)

    def mutate(self,value,case):
        for path in [case["path"]]+case.get("mirrors",[]):
            target=value
            for key in path[:-1]:
                self.assertIn(key,target) if isinstance(target,dict) else self.assertLess(key,len(target))
                target=target[key]
            key=path[-1]
            self.assertIn(key,target) if isinstance(target,dict) else self.assertLess(key,len(target))
            self.assertTrue(self.one.same(target[key],case["before"]))
            self.assertFalse(self.one.same(target[key],case["after"]))
            target[key]=copy.deepcopy(case["after"])

    def boundary(self,metadata=None,environment=None,existing=None):
        meta=copy.deepcopy(self.metadata["transport"] if metadata is None else metadata)
        t=self.descriptor["transport"]
        api="https://api.github.com/repos/"+self.policy["repository"]
        urls=[api+"/actions/artifacts/"+str(t["artifact_id"]),
              api+"/actions/runs/"+str(t["run_id"]),api+"/actions/jobs/"+str(t["job_id"]),
              api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip"]
        responses={urls[i]:json.dumps(meta[key]).encode()
                   for i,key in enumerate(("artifact","run","job"))}
        def read(url):
            if url==urls[3]:
                raise ArchiveBoundaryReached("mocked boundary; no archive bytes returned")
            self.assertIn(url,responses)
            return responses[url]
        reader=types.SimpleNamespace(get=mock.Mock(side_effect=read))
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            out=Path(directory)
            if existing:
                (out/existing).mkdir() if existing in ("payload","original_two") else (out/existing).write_text("{}")
            with mock.patch.dict(os.environ,environment or {},clear=False):
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before authentication")) as copied:
                    expected=ArchiveBoundaryReached if metadata is None and not environment and not existing else ValueError
                    with self.assertRaises(expected):
                        self.two.acquire(self.root,out,self.common,self.policy,self.descriptor,
                                         self.one,self.one_descriptor,reader,self.previous,self.utility)
                    copied.assert_not_called()
        return reader,urls

    def test_whole_original_W_full4_contract(self):
        leaf,obj,origin=self.contract()
        self.assertEqual(leaf,self.records["execution.json"]["targets"][self.two.NAME])
        self.assertEqual(origin,self.descriptor["original_contract_origins"][self.two.NAME])
        self.assertEqual(obj["bytes"],534184)
        self.assertEqual(obj["sha256"],"cb91ab88c2234ab708b21020bbfffa7fdc4d29337e514364fce7e49a6f94e5ea")
        self.assertEqual(len(leaf["new_endpoints"]),4)
        self.assertIsInstance(origin["run_id"],str)
        self.assertEqual(self.records["execution.json"]["status"],"FAILED_INCOMPLETE")

    def test_original331_reconstructed_from_same323_and_eight(self):
        combined=self.base()
        self.assertEqual(len(combined),331)
        self.assertEqual(combined,dict(self.accepted323,**self.eight_bindings))
        self.assertNotIn(self.one.NAME,combined)
        self.assertNotIn(self.two.NAME,combined)
        self.assertEqual(len(self.original323_raw),268695)
        self.assertTrue(all(x["new_compilation"] is False and x["new_replay"] is False
                            for x in combined.values()))

    def test_exact_original_metadata_semantics(self):
        self.one.original_metadata(self.metadata["original_failed"],self.descriptor)
        self.previous.transport_api_metadata(self.metadata["transport"],self.descriptor)
        nested={key:self.records["original_eight/"+key+".current.json"] for key in ("artifact","run","job")}
        self.previous.transport_api_metadata(nested,self.descriptor["prior_eight"])

    def test_actual_new_admission_stops_before_archive(self):
        reader,urls=self.boundary()
        self.assertEqual([call.args[0] for call in reader.get.call_args_list],urls)

    def test_failed_transport_stops_before_zip(self):
        meta=copy.deepcopy(self.metadata["transport"])
        meta["run"]["conclusion"]="failure"
        reader,urls=self.boundary(metadata=meta)
        self.assertEqual([call.args[0] for call in reader.get.call_args_list],urls[:3])

    def test_existing_payload_blocks_all_requests(self):
        reader,_=self.boundary(existing="payload")
        reader.get.assert_not_called()

    def test_existing_execution_blocks_all_requests(self):
        reader,_=self.boundary(existing="execution.json")
        reader.get.assert_not_called()

    def test_existing_acceptance_blocks_all_requests(self):
        reader,_=self.boundary(existing="acceptance.json")
        reader.get.assert_not_called()

    def test_existing_two_cache_blocks_all_requests(self):
        reader,_=self.boundary(existing="original_two")
        reader.get.assert_not_called()

    def test_wrong_compact_hash_precedes_zip_parser(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            path=Path(directory)/"synthetic.zip"
            path.write_bytes(b"0"*self.descriptor["transport"]["artifact_bytes"])
            with mock.patch.object(self.previous.zipfile,"ZipFile") as parser:
                with self.assertRaises(ValueError):
                    self.previous.unpack(path,Path(directory)/"unused",self.two.archive_view(self.descriptor))
                parser.assert_not_called()

    def test_exact_safe_inventory_includes_only_fixed_members(self):
        expected=self.previous.expected_archive_files(self.two.archive_view(self.descriptor))
        self.assertEqual(len(expected),29)
        self.assertEqual(len(self.descriptor["text_pins"]),23)
        self.assertEqual(len(self.descriptor["binary_pins"]),2)
        self.assertNotIn("acceptance.json",expected)
        self.assertIn("payload/lib/P196/Direct196Overflow/BGrowingWMinimalGap.olean",expected)
        self.assertIn("original_one/original.zip",expected)
        self.assertNotIn("payload/lib/P196/Direct196Overflow/BFiveMinimalGapParity.olean",expected)
        self.assertNotIn("payload/lib/P196/Direct196Overflow/BGrowingYEightObstruction.olean",expected)
        self.assertIs(self.metadata["archive_bytes_present"],False)
        self.assertIs(self.metadata["object_bytes_present"],False)

    def test_extra_member_rejected(self):
        expected=self.previous.expected_archive_files(self.two.archive_view(self.descriptor))
        infos=[zipfile.ZipInfo(name) for name in sorted(expected)]+[zipfile.ZipInfo("unselected")]
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names(infos,expected)

    def test_duplicate_member_rejected(self):
        info=zipfile.ZipInfo("a")
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([info,info],{"a"})

    def test_symlink_member_rejected(self):
        info=zipfile.ZipInfo("a")
        info.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([info],{"a"})

    def test_missing_member_rejected(self):
        expected=self.previous.expected_archive_files(self.two.archive_view(self.descriptor))
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([zipfile.ZipInfo(n) for n in sorted(expected)[:-1]],expected)

    def test_current_restoration_has_separate_origin_and_fresh_counts(self):
        result=self.two.restoration_fields(self.policy,self.descriptor)
        self.assertEqual(result["source_commit"],os.environ["GITHUB_SHA"])
        self.assertEqual(result["policy_sha256"],os.environ["PINS_SHA256"])
        self.assertEqual(result["original_actions_reused"],8)
        self.assertEqual(result["prior_eight_actions_reused"],32)
        self.assertEqual(result["fresh_actions"],4)
        self.assertEqual(result["fresh_mathematical_assertions"],5)
        self.assertEqual(result["original_mathematical_assertions"],10)
        self.assertEqual(result["origins"],self.descriptor["original_contract_origins"])
        self.assertIs(result["new_acceptance_claimed"],False)
        self.assertEqual(result["Lean_invocations"],0)

    def test_install_authentication_precedes_payload_copy(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.object(self.two,"validate_all",side_effect=AuthenticationBoundaryReached) as validate:
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before authentication")) as copied:
                    with self.assertRaises(AuthenticationBoundaryReached):
                        self.two.install(self.root,Path(directory),self.common,self.policy,
                            self.descriptor,self.one,self.one_descriptor,self.eight,
                            self.eight_descriptor,self.utility,self.accepted323,self.eight_bindings)
                    validate.assert_called_once()
                    copied.assert_not_called()

    def test_prepare_hook_preserves_source_and_object_absence_gate(self):
        text=(self.root/CONTROL/"prepare.py").read_text()
        hook=text.index("two.acquire_and_restore_context(")
        payload=text.index('    payload = out/"payload"',text.index("def prepare("))
        self.assertLess(hook,payload)
        self.assertIn("for name in policy[\"target_order\"]:",text)
        self.assertIn("fresh target has no original object",text)

    def test_nested_hook_reuses_cached_one_and_eight_with_metadata_checks(self):
        text=(self.root/CONTROL/"resume_two.py").read_text()
        body=text.split("def seed_original_one(",1)[1].split("\ndef acquire_and_restore_context",1)[0]
        for token in ('"/actions/artifacts/"','"/actions/runs/"','"/actions/jobs/"',
                      "previous.transport_api_metadata(meta,one_descriptor)",
                      "one.validate_all("):
            self.assertIn(token,body)
        self.assertNotIn('+"/zip"',body)
        self.assertIn('out/CACHE/"original/original_one/original.zip"',body)
        context=text.split("def acquire_and_restore_context(",1)[1].split("\ndef restoration_fields",1)[0]
        self.assertIn("use_authenticated_cache=True",context)
        self.assertLess(context.index("seed_original_one("),context.index("one.acquire_and_restore_eight("))
        legacy=(self.root/CONTROL/"resume_one.py").read_text()
        nested=legacy.split("def acquire_and_restore_eight(",1)[1].split("\ndef restoration_fields",1)[0]
        for token in ('"/actions/artifacts/"','"/actions/runs/"','"/actions/jobs/"',
                      "previous.transport_api_metadata(meta,descriptor)",
                      "eight.validate_all(","eight.validate_restored(","validate_base("):
            self.assertIn(token,nested)
        self.assertNotIn('+"/zip"',nested)
        self.assertIn('out/CACHE/"original/original_eight/original.zip"',nested)

    def test_run_preserves_indices_and_restores_before_first_inventory(self):
        text=(self.root/CONTROL/"run.py").read_text()
        self.assertLess(text.index("two.install("),text.index("    source_snapshot ="))
        self.assertLess(text.index("    completed = {n:original_objects[n]"),text.index("        check_inputs({})"))
        self.assertLess(text.index("    for n in two.COMPLETED:"),text.index("        check_inputs({})"))
        self.assertLess(text.index("        ready[n] ="),text.index("        check_inputs({})"))
        loop=text.split("        for index,name in enumerate(order):",1)[1]
        self.assertLess(loop.index('if name in policy["resume_two"]["completed_modules"]'),
                        loop.index("            node.mkdir("))
        self.assertIn('str(index).zfill(2)',loop)
        self.assertIn('"targets":dict(original_leaves)',text)

    def test_original_W_target_receipt_keeps_empty_predecessors(self):
        target=self.records[self.two.NODE+"/target-0.json"]
        local=self.records[self.two.NODE+"/execution.json"]
        self.assertEqual(target["completed_predecessors"],[])
        self.assertEqual(target["predecessor_objects"],{})
        self.assertEqual(len(local["actions"]),3)
        self.assertEqual(local["full_type_audit"]["name"],self.two.ACTION_NAMES[3])
        self.assertEqual(self.two.ORIGINAL_OUT,Path("/home/runner/work/_temp/b-finite3-stage-isolated"))
        self.assertEqual(len(self.two.NODE_FILES),7)

    def test_workflow_runs_all_new_prerequisites_before_acquisition(self):
        text=(self.root/WORKFLOW).read_text()
        a='python3 -B "$CONTROL/test_b_finite3.py"'
        b='python3 -B "$CONTROL/test_original_eight.py"'
        c='python3 -B "$CONTROL/test_resume_one.py"'
        d='python3 -B "$CONTROL/test_resume_two.py"'
        rules="tools/verify.py --rules-only"
        entry='python3 -B "$CONTROL/prepare_original314.py"'
        for token in (a,b,c,d,rules,entry):
            self.assertEqual(text.count(token),1)
        self.assertLess(text.index(a),text.index(b))
        self.assertLess(text.index(b),text.index(c))
        self.assertLess(text.index(c),text.index(d))
        self.assertLess(text.index(d),text.index(rules))
        self.assertLess(text.index(rules),text.index(entry))

    def test_declared_new_counts_and_unchanged_historical_result(self):
        manifest=self.common.jread(self.root/self.policy["prerequisites"]["path"])
        self.assertEqual(manifest["required_command_count"],27)
        self.assertEqual(manifest["fresh_original_two_test_count"],EXPECTED_TEST_COUNT)
        self.assertEqual(manifest["required_test_count"],5473+EXPECTED_TEST_COUNT)
        self.assertEqual(manifest["historical_F_test_count"],5195)
        self.assertEqual(manifest["historical_F_native_status"],"FAILED_INCOMPLETE")
        self.assertEqual(manifest["fresh_original_one_test_count"],278)
        self.assertEqual(manifest["fresh_original_eight_test_count"],737)
        self.assertEqual(manifest["fresh_b_finite3_test_count"],126)
        self.assertEqual(manifest["retained_C_test_count"],4332)

    def test_legacy_child_plan_is_distinct_from_current_execution(self):
        legacy=self.one.restoration_fields(self.policy,self.one_descriptor)
        current=self.two.restoration_fields(self.policy,self.descriptor)
        self.assertEqual(legacy["fresh_actions"],8)
        self.assertEqual(legacy["fresh_mathematical_assertions"],9)
        self.assertEqual(current["fresh_actions"],4)
        self.assertEqual(current["fresh_mathematical_assertions"],5)
        child=current["child_original_one_context"]
        self.assertEqual(child["planned_fresh_actions"],legacy["fresh_actions"])
        self.assertEqual(child["planned_fresh_mathematical_assertions"],legacy["fresh_mathematical_assertions"])
        self.assertEqual(child["current_execution_plan_owner"],"resume_two")
        self.assertEqual(legacy["source_commit"],current["source_commit"])
        self.assertEqual(legacy["run_id"],current["run_id"])
        self.assertEqual(legacy["policy_sha256"],current["policy_sha256"])

    def test_cached_one_authentication_precedes_fresh_metadata(self):
        reader=types.SimpleNamespace(get=mock.Mock(side_effect=AssertionError("no request before cached authentication")))
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.object(self.one,"validate_all",side_effect=AuthenticationBoundaryReached) as validate:
                with self.assertRaises(AuthenticationBoundaryReached):
                    self.one.acquire_and_restore_eight(self.root,Path(directory),self.common,
                        self.policy,self.eight_descriptor,self.eight,reader,self.utility,
                        use_authenticated_cache=True)
                validate.assert_called_once()
                reader.get.assert_not_called()

    def test_both_contracts_precede_any_target_object_copy(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.object(self.two,"validate_all",return_value=(None,self.records)):
                with mock.patch.object(self.one,"validate_all",side_effect=AuthenticationBoundaryReached) as validate:
                    with mock.patch.object(self.one,"install",side_effect=AssertionError("no earlier target installation")) as installed:
                        with mock.patch.object(self.common,"copy_exact",side_effect=AssertionError("no target copy")) as copied:
                            with self.assertRaises(AuthenticationBoundaryReached):
                                self.two.install(self.root,Path(directory),self.common,self.policy,
                                    self.descriptor,self.one,self.one_descriptor,self.eight,
                                    self.eight_descriptor,self.utility,self.accepted323,self.eight_bindings)
                            validate.assert_called_once()
                            installed.assert_not_called()
                            copied.assert_not_called()

def install_case(case):
    def test(self):
        domain=case["domain"]
        if domain in ("records","descriptor","records_base","descriptor_base","accepted323","eight_bindings"):
            owner={"records":"records","records_base":"records","descriptor":"descriptor",
                   "descriptor_base":"descriptor","accepted323":"accepted323","eight_bindings":"eight_bindings"}[domain]
            changed=copy.deepcopy(getattr(self,owner))
            self.mutate(changed,case)
            with self.assertRaises((ValueError,AssertionError)):
                if domain=="records":
                    self.contract(records=changed)
                elif domain=="descriptor":
                    self.contract(descriptor=changed)
                else:
                    keyword={"records_base":"records","descriptor_base":"descriptor"}.get(domain,domain)
                    self.base(**{keyword:changed})
        elif domain=="one_descriptor":
            changed=copy.deepcopy(self.one_descriptor)
            self.mutate(changed,case)
            with self.assertRaises((ValueError,AssertionError)):
                self.contract(one_descriptor=changed)
        elif domain=="policy":
            policy=copy.deepcopy(self.policy)
            self.mutate(policy,case)
            with self.assertRaises(ValueError):
                self.common.scope(policy)
        else:
            metadata=copy.deepcopy(self.metadata[domain])
            self.mutate(metadata,case)
            validator=self.one.original_metadata if domain=="original_failed" else self.previous.transport_api_metadata
            with self.assertRaises(ValueError):
                validator(metadata,self.descriptor)
    return test

def install_text(path):
    def test(self):
        texts=dict(self.texts)
        texts[path]+=b"\n"
        with self.assertRaises(ValueError):
            self.two.validate_texts(texts,self.descriptor)
    return test

def install_admission(case):
    def test(self):
        reader,_=self.boundary(environment=case["env"])
        reader.get.assert_not_called()
    return test

def load_cases():
    root=Path.cwd()
    raw=(root/CONTROL/"policy.json").read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual continuation policy before new declarations")
    policy=json.loads(raw)
    path=CONTROL+"/original_two_cases.json"
    raw=(root/path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=policy["program_sha256"][path]:
        raise AssertionError("exact original-two case declarations")
    return json.loads(raw)

CASES=load_cases()
for case in CASES["cases"]:
    setattr(OriginalTwoContracts,"test_"+case["domain"]+"_rejects_"+case["label"],install_case(case))
for i,path in enumerate(CASES["text_corruption_cases"]):
    setattr(OriginalTwoContracts,"test_text_rejects_"+str(i).zfill(3),install_text(path))
for case in CASES["admission_cases"]:
    setattr(OriginalTwoContracts,"test_admission_rejects_"+case["label"],install_admission(case))

EXPECTED_TEST_COUNT = 355
if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OriginalTwoContracts)
    if suite.countTestCases()!=EXPECTED_TEST_COUNT:
        raise AssertionError("all original-two continuation regressions are mandatory")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
