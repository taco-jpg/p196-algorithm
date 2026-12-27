#!/usr/bin/env python3
"""Exercise original BFive reuse using authenticated text and mocked acquisition.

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

class OriginalOneContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path.cwd().resolve()
        cls.policy_path=cls.root/CONTROL/"policy.json"
        raw=cls.policy_path.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
            raise AssertionError("actual current continuation policy")
        cls.policy=json.loads(raw)
        def load(path,label):
            source=cls.root/path
            if hashlib.sha256(source.read_bytes()).hexdigest()!=cls.policy["program_sha256"][path]:
                raise AssertionError("pinned original-one fixture import")
            spec=importlib.util.spec_from_file_location(label,source)
            module=importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        cls.common=load(CONTROL+"/common.py","b_resume_one_common_test")
        cls.one=load(CONTROL+"/resume_one.py","b_resume_one_restore_test")
        cls.eight=load(CONTROL+"/restore_eight.py","b_resume_one_eight_test")
        cls.utility=load(cls.policy["utility_path"],"b_resume_one_utility_test")
        cls.previous=cls.eight.prior_helper(cls.root,cls.common,cls.policy)
        cls.descriptor=cls.one.load_descriptor(cls.root,cls.common,cls.policy)
        cls.eight_descriptor=cls.eight.load_descriptor(cls.root,cls.common,cls.policy)
        def data(name):
            path=CONTROL+"/"+name
            return cls.common.jread(cls.common.pinned(cls.root,path,cls.policy["program_sha256"][path]))
        cls.sources=data("original_one_fixture_sources.json")
        cls.metadata=data("original_one_metadata_fixture.json")
        def assemble(mapping):
            result={}
            for name,parts in mapping.items():
                chunks=[]
                for pin in parts:
                    raw=cls.common.pinned(cls.root,pin["path"],pin["sha256"]).read_bytes()
                    if len(raw)!=pin["bytes"]:
                        raise AssertionError("exact original-one text fragment length")
                    chunks.append(raw)
                result[name]=b"".join(chunks)
            return result
        cls.texts=assemble(cls.sources["original_one"])
        cls.one.validate_texts(cls.texts,cls.descriptor)
        cls.records={name:json.loads(raw) for name,raw in cls.texts.items() if name.endswith(".json")}
        original323=assemble({"accepted_inputs.json":
            cls.eight_descriptor["prior_four"]["fixture_sources"]["accepted_inputs.json"]})["accepted_inputs.json"]
        if hashlib.sha256(original323).hexdigest()!="269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4":
            raise AssertionError("exact nested original323 text")
        cls.original323_raw=original323
        cls.accepted323=json.loads(original323)
        cls.eight_bindings,_=cls.eight.bindings_and_locations(Path("/synthetic-no-io"),cls.eight_descriptor)

    def contract(self,records=None,descriptor=None,policy=None,texts=None):
        return self.one.validate_contract(self.texts if texts is None else texts,
            self.records if records is None else records,
            self.descriptor if descriptor is None else descriptor,
            self.policy if policy is None else policy,self.utility.audit_axioms)

    def base(self,descriptor=None,records=None,accepted323=None,eight_bindings=None):
        return self.one.validate_base(self.descriptor if descriptor is None else descriptor,
            self.records if records is None else records,
            self.accepted323 if accepted323 is None else accepted323,
            self.eight_bindings if eight_bindings is None else eight_bindings,
            self.eight_descriptor,self.policy)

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
                (out/existing).mkdir() if existing in ("payload","original_one") else (out/existing).write_text("{}")
            with mock.patch.dict(os.environ,environment or {},clear=False):
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before authentication")) as copied:
                    expected=ArchiveBoundaryReached if metadata is None and not environment and not existing else ValueError
                    with self.assertRaises(expected):
                        self.one.acquire(self.root,out,self.common,self.policy,self.descriptor,
                                         reader,self.previous,self.utility)
                    copied.assert_not_called()
        return reader,urls

    def test_whole_original_full6_contract(self):
        leaf,obj,origin=self.contract()
        self.assertEqual(leaf,self.records["execution.json"]["targets"][self.one.NAME])
        self.assertEqual(origin,self.descriptor["original_contract_origins"][self.one.NAME])
        self.assertEqual(obj["bytes"],510448)
        self.assertEqual(obj["sha256"],"134d8a7ead719a762ce71aa0de5dd6c25d241e88c03a99930b7a31cb0f2316bc")
        self.assertEqual(len(leaf["new_endpoints"]),6)
        self.assertIsInstance(origin["run_id"],str)
        self.assertEqual(self.records["execution.json"]["status"],"FAILED_INCOMPLETE")

    def test_original331_reconstructed_from_same323_and_eight(self):
        combined=self.base()
        self.assertEqual(len(combined),331)
        self.assertEqual(combined,dict(self.accepted323,**self.eight_bindings))
        self.assertNotIn(self.one.NAME,combined)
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

    def test_existing_one_cache_blocks_all_requests(self):
        reader,_=self.boundary(existing="original_one")
        reader.get.assert_not_called()

    def test_wrong_compact_hash_precedes_zip_parser(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            path=Path(directory)/"synthetic.zip"
            path.write_bytes(b"0"*self.descriptor["transport"]["artifact_bytes"])
            with mock.patch.object(self.previous.zipfile,"ZipFile") as parser:
                with self.assertRaises(ValueError):
                    self.previous.unpack(path,Path(directory)/"unused",self.one.archive_view(self.descriptor))
                parser.assert_not_called()

    def test_exact_safe_inventory_includes_only_fixed_members(self):
        expected=self.previous.expected_archive_files(self.one.archive_view(self.descriptor))
        self.assertEqual(len(expected),25)
        self.assertEqual(len(self.descriptor["text_pins"]),19)
        self.assertEqual(len(self.descriptor["binary_pins"]),2)
        self.assertNotIn("acceptance.json",expected)
        self.assertNotIn("payload/lib/P196/Direct196Overflow/BGrowingWMinimalGap.olean",expected)
        self.assertNotIn("payload/lib/P196/Direct196Overflow/BGrowingYEightObstruction.olean",expected)
        self.assertIs(self.metadata["archive_bytes_present"],False)
        self.assertIs(self.metadata["object_bytes_present"],False)

    def test_extra_member_rejected(self):
        expected=self.previous.expected_archive_files(self.one.archive_view(self.descriptor))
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
        expected=self.previous.expected_archive_files(self.one.archive_view(self.descriptor))
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([zipfile.ZipInfo(n) for n in sorted(expected)[:-1]],expected)

    def test_current_restoration_has_separate_origin_and_fresh_counts(self):
        result=self.one.restoration_fields(self.policy,self.descriptor)
        self.assertEqual(result["source_commit"],os.environ["GITHUB_SHA"])
        self.assertEqual(result["policy_sha256"],os.environ["PINS_SHA256"])
        self.assertEqual(result["original_actions_reused"],4)
        self.assertEqual(result["prior_eight_actions_reused"],32)
        self.assertEqual(result["fresh_actions"],8)
        self.assertEqual(result["fresh_mathematical_assertions"],9)
        self.assertEqual(result["original_mathematical_assertions"],6)
        self.assertEqual(result["origins"],self.descriptor["original_contract_origins"])
        self.assertIs(result["new_acceptance_claimed"],False)
        self.assertEqual(result["Lean_invocations"],0)

    def test_install_authentication_precedes_payload_copy(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.object(self.one,"validate_all",side_effect=AuthenticationBoundaryReached) as validate:
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before authentication")) as copied:
                    with self.assertRaises(AuthenticationBoundaryReached):
                        self.one.install(self.root,Path(directory),self.common,self.policy,
                            self.descriptor,self.eight,self.eight_descriptor,self.utility,
                            self.accepted323,self.eight_bindings)
                    validate.assert_called_once()
                    copied.assert_not_called()

    def test_prepare_hook_preserves_source_and_object_absence_gate(self):
        text=(self.root/CONTROL/"prepare.py").read_text()
        hook=text.index("two.acquire_and_restore_context(")
        payload=text.index('    payload = out/"payload"',text.index("def prepare("))
        self.assertLess(hook,payload)
        self.assertIn("for name in policy[\"target_order\"]:",text)
        self.assertIn("fresh target has no original object",text)

    def test_nested_hook_reuses_cached_eight_and_retains_metadata_checks(self):
        text=(self.root/CONTROL/"resume_one.py").read_text()
        body=text.split("def acquire_and_restore_eight(",1)[1].split("\ndef restoration_fields",1)[0]
        for token in ('"/actions/artifacts/"','"/actions/runs/"','"/actions/jobs/"',
                      "previous.transport_api_metadata(meta,descriptor)",
                      "eight.validate_all(","eight.validate_restored(","validate_base("):
            self.assertIn(token,body)
        self.assertNotIn('+"/zip"',body)
        self.assertIn('out/CACHE/"original/original_eight/original.zip"',body)

    def test_run_preserves_indices_and_restores_before_first_inventory(self):
        text=(self.root/CONTROL/"run.py").read_text()
        self.assertLess(text.index("two.install("),text.index("    source_snapshot ="))
        self.assertLess(text.index("    completed = {n:original_objects[n]"),text.index("        check_inputs({})"))
        self.assertLess(text.index("        ready[n] ="),text.index("        check_inputs({})"))
        loop=text.split("        for index,name in enumerate(order):",1)[1]
        self.assertLess(loop.index('if name in policy["resume_two"]["completed_modules"]'),
                        loop.index("            node.mkdir("))
        self.assertIn('str(index).zfill(2)',loop)
        self.assertIn('"targets":dict(original_leaves)',text)

    def test_original_one_target_receipts_keep_empty_predecessors(self):
        target=self.records[self.one.NODE+"/target-0.json"]
        local=self.records[self.one.NODE+"/execution.json"]
        self.assertEqual(target["completed_predecessors"],[])
        self.assertEqual(target["predecessor_objects"],{})
        self.assertEqual(len(local["actions"]),3)
        self.assertEqual(local["full_type_audit"]["name"],self.one.ACTION_NAMES[3])
        self.assertEqual(self.one.ORIGINAL_OUT,Path("/home/runner/work/_temp/b-finite3-stage-isolated"))
        self.assertEqual(len(self.one.NODE_FILES),7)

    def test_workflow_runs_all_new_prerequisites_before_acquisition(self):
        text=(self.root/WORKFLOW).read_text()
        a='python3 -B "$CONTROL/test_b_finite3.py"'
        b='python3 -B "$CONTROL/test_original_eight.py"'
        c='python3 -B "$CONTROL/test_resume_one.py"'
        rules="tools/verify.py --rules-only"
        entry='python3 -B "$CONTROL/prepare_original314.py"'
        for token in (a,b,c,rules,entry):
            self.assertEqual(text.count(token),1)
        self.assertLess(text.index(a),text.index(b))
        self.assertLess(text.index(b),text.index(c))
        self.assertLess(text.index(c),text.index(rules))
        self.assertLess(text.index(rules),text.index(entry))

    def test_declared_new_counts_and_unchanged_historical_result(self):
        manifest=self.common.jread(self.root/self.policy["prerequisites"]["path"])
        self.assertEqual(manifest["required_command_count"],27)
        self.assertEqual(manifest["fresh_original_one_test_count"],EXPECTED_TEST_COUNT)
        self.assertEqual(manifest["fresh_original_two_test_count"],355)
        self.assertEqual(manifest["required_test_count"],5195+EXPECTED_TEST_COUNT+355)
        self.assertEqual(manifest["historical_F_test_count"],5195)
        self.assertEqual(manifest["historical_F_native_status"],"FAILED_INCOMPLETE")
        self.assertEqual(manifest["fresh_original_eight_test_count"],737)
        self.assertEqual(manifest["fresh_b_finite3_test_count"],126)
        self.assertEqual(manifest["retained_C_test_count"],4332)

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
            self.one.validate_texts(texts,self.descriptor)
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
    path=CONTROL+"/original_one_cases.json"
    raw=(root/path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=policy["program_sha256"][path]:
        raise AssertionError("exact original-one case declarations")
    return json.loads(raw)

CASES=load_cases()
for case in CASES["cases"]:
    setattr(OriginalOneContracts,"test_"+case["domain"]+"_rejects_"+case["label"],install_case(case))
for i,path in enumerate(CASES["text_corruption_cases"]):
    setattr(OriginalOneContracts,"test_text_rejects_"+str(i).zfill(3),install_text(path))
for case in CASES["admission_cases"]:
    setattr(OriginalOneContracts,"test_admission_rejects_"+case["label"],install_admission(case))

EXPECTED_TEST_COUNT = 278
if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OriginalOneContracts)
    if suite.countTestCases()!=EXPECTED_TEST_COUNT:
        raise AssertionError("all original-one continuation regressions are mandatory")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
