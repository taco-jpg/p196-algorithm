#!/usr/bin/env python3
"""Check exact original-four metadata and fail-closed reuse boundaries.

The positive contract input is the immutable original text packet. These tests
do not possess original object bytes and cannot establish object acceptance.
Archive boundary tests stop at a mocked reader before any original ZIP access.
"""
import copy, hashlib, importlib.util, json, os, stat, sys, tempfile, types, unittest, zipfile
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
WORKFLOW = ".github/workflows/research-direct196-finite8-native.yml"

class ArchiveBoundaryReached(Exception):
    pass

class OriginalFourContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path.cwd().resolve()
        cls.policy_path=cls.root/CONTROL/"policy.json"
        raw=cls.policy_path.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
            raise AssertionError("actual selected policy")
        cls.policy=json.loads(raw)
        def load(path,label):
            source=cls.root/path
            if hashlib.sha256(source.read_bytes()).hexdigest()!=cls.policy["program_sha256"][path]:
                raise AssertionError("pinned fixture import")
            spec=importlib.util.spec_from_file_location(label,source)
            module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
            return module
        cls.common=load(CONTROL+"/common.py","finite8_resume4_common_test")
        cls.resumer=load(CONTROL+"/resume_four.py","finite8_resume4_helper_test")
        cls.utility=load(cls.policy["utility_path"],"finite8_resume4_utility_test")
        cls.old_fixture=load(CONTROL+"/test_finite8.py","finite8_original_fixture_test")
        cls.descriptor=cls.resumer.load_descriptor(cls.root,cls.common,cls.policy)
        cls.texts={}
        for name,parts in cls.descriptor["fixture_sources"].items():
            assembled=[]
            for pin in parts:
                source=cls.common.pinned(cls.root,pin["path"],pin["sha256"])
                raw=source.read_bytes()
                if len(raw)!=pin["bytes"]:
                    raise AssertionError("exact original fragment bytes")
                assembled.append(raw)
            cls.texts[name]=b"".join(assembled)
        cls.resumer.validate_text_pins(cls.texts,cls.descriptor)
        cls.records={name:json.loads(raw) for name,raw in cls.texts.items() if name.endswith(".json")}
        path=CONTROL+"/original_metadata_fixture.json"
        cls.metadata=cls.common.jread(cls.common.pinned(cls.root,path,cls.policy["program_sha256"][path]))
        path=CONTROL+"/resume_four_cases.json"
        cls.cases=cls.common.jread(cls.common.pinned(cls.root,path,cls.policy["program_sha256"][path]))

    def validate(self,records=None,descriptor=None):
        return self.resumer.validate_contracts(self.texts,self.records if records is None else records,
            self.descriptor if descriptor is None else descriptor,self.policy,self.utility.audit_axioms)

    def mutate(self,value,case):
        target=value
        for key in case["path"][:-1]:
            self.assertIn(key,target)
            target=target[key]
        key=case["path"][-1]
        self.assertIn(key,target)
        self.assertTrue(self.common.exact_json(target[key],case["before"]))
        self.assertFalse(self.common.exact_json(target[key],case["after"]))
        target[key]=copy.deepcopy(case["after"])

    def boundary(self,metadata=None,environment=None):
        meta=copy.deepcopy(self.metadata["transport"] if metadata is None else metadata)
        t=self.descriptor["transport"]
        api="https://api.github.com/repos/"+self.policy["repository"]
        urls=[api+"/actions/artifacts/"+str(t["artifact_id"]),
              api+"/actions/runs/"+str(t["run_id"]),api+"/actions/jobs/"+str(t["job_id"]),
              api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip"]
        responses={urls[i]:json.dumps(meta[k]).encode() for i,k in enumerate(("artifact","run","job"))}
        def read(url):
            if url==urls[3]:
                raise ArchiveBoundaryReached("mocked acquisition boundary; no archive fetched")
            self.assertIn(url,responses)
            return responses[url]
        reader=types.SimpleNamespace(get=mock.Mock(side_effect=read))
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,environment or {},clear=False):
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before archive authentication")) as copied:
                    expected=ArchiveBoundaryReached if metadata is None and not environment else ValueError
                    with self.assertRaises(expected):
                        self.resumer.restore(self.root,Path(directory),self.policy_path,self.policy,
                            self.common,self.descriptor,reader,self.utility)
                    copied.assert_not_called()
        return reader,urls

    def test_actual_admission_stops_before_archive_acquisition(self):
        reader,urls=self.boundary()
        self.assertEqual([c.args[0] for c in reader.get.call_args_list],urls)

    def test_wrong_transport_run_stops_before_archive_request(self):
        meta=copy.deepcopy(self.metadata["transport"])
        meta["run"]["conclusion"]="failure"
        reader,urls=self.boundary(meta)
        self.assertEqual([c.args[0] for c in reader.get.call_args_list],urls[:3])

    def test_retired_ref_cannot_request_any_metadata(self):
        reader,_=self.boundary(environment={"GITHUB_REF_NAME":"ci/direct196-finite8-ee16bcbe-5c8c105226cc"})
        reader.get.assert_not_called()

    def test_second_attempt_cannot_request_any_metadata(self):
        reader,_=self.boundary(environment={"GITHUB_RUN_ATTEMPT":"2"})
        reader.get.assert_not_called()

    def test_whole_original_metadata_contracts(self):
        leaves,objects,origins=self.validate()
        self.assertEqual(list(objects),self.policy["target_order"][:4])
        self.assertEqual(set(leaves),set(objects))
        self.assertEqual(set(origins),set(objects))
        for name in objects:
            self.assertEqual(objects[name],self.records["execution.json"]["targets"][name]["object_sha256"])
            self.assertIsInstance(origins[name]["run_id"],str)

    def test_original_and_transport_metadata_are_separate(self):
        self.resumer.original_api_metadata(self.metadata["original"],self.descriptor)
        self.resumer.transport_api_metadata(self.metadata["transport"],self.descriptor)
        self.assertEqual(self.metadata["original"]["run"]["conclusion"],"failure")
        self.assertEqual(self.metadata["transport"]["run"]["conclusion"],"success")
        self.assertNotEqual(self.metadata["original"]["run"]["id"],self.metadata["transport"]["run"]["id"])

    def test_original_definition_credit_is_not_theorem_credit(self):
        leaves,_,_=self.validate()
        first=self.policy["target_order"][0]
        self.assertFalse(leaves[first]["new_mathematical_credit"])
        self.assertTrue(leaves[first]["definition_support_credit"])
        self.assertEqual(leaves[first]["new_endpoints"],[])
        self.assertEqual(len(leaves[first]["definition_endpoints"]),2)
        self.assertEqual(sum(len(b["new_endpoints"]) for b in leaves.values()),9)

    def test_original_empty_replay_logs_are_zero_bytes(self):
        for i,name in enumerate(self.policy["target_order"][:4]):
            path=self.resumer.node_for(i,name)+"/official-same-object-replay-0.log"
            self.assertEqual(self.texts[path],b"")
            self.assertEqual(self.descriptor["text_pins"][path]["bytes"],0)

    def test_original_fifth_failure_remains_unaccepted(self):
        node=self.resumer.node_for(4,self.policy["target_order"][4])
        self.assertEqual(self.records[node+"/execution.json"]["status"],"running")
        self.assertEqual(self.records[node+"/target-0.json"]["status"],"failed")
        self.assertEqual(self.records[node+"/target-0.json"]["stage"],"strict_compile")
        self.assertEqual(self.records["execution.json"]["status"],"FAILED_INCOMPLETE")
        self.assertNotIn(self.policy["target_order"][4],self.records["execution.json"]["targets"])
        self.assertNotIn("payload/"+self.policy["targets"][self.policy["target_order"][4]]["object"],
                         self.descriptor["object_pins"])

    def test_selected_repair_changes_only_pending_source_binding(self):
        n=self.policy["target_order"][4]
        old=copy.deepcopy(self.records["policy.json"]["targets"][n])
        self.assertNotEqual(old["source_sha256"],self.policy["targets"][n]["source_sha256"])
        old["source_sha256"]=self.policy["targets"][n]["source_sha256"]
        self.assertTrue(self.common.exact_json(old,self.policy["targets"][n]))
        self.assertEqual(self.policy["targets"][n]["source_sha256"],
                         "82b1ecd82ec1e8cd70ccf8b64b3f76c911f01d4c890311ee260e72810f249a4e")
        for n in self.policy["target_order"][5:]:
            self.assertTrue(self.common.exact_json(self.records["policy.json"]["targets"][n],
                                                  self.policy["targets"][n]))

    def test_all_four_original_node_records_are_pinned(self):
        paths=[]
        for i,name in enumerate(self.policy["target_order"][:4]):
            paths.extend(self.resumer.node_for(i,name)+"/"+n for n in self.resumer.NODE_FILES)
        self.assertEqual(len(paths),28)
        self.assertTrue(set(paths)<=set(self.descriptor["text_pins"]))
        self.assertEqual(len(self.descriptor["text_pins"]),51)
        self.assertEqual(len(self.descriptor["object_pins"]),4)

    def test_exact_compact_file_names(self):
        names=self.resumer.expected_archive_files(self.descriptor)
        self.assertEqual(len(names),59)
        self.resumer.safe_archive_names([zipfile.ZipInfo(n) for n in sorted(names)],names)

    def test_duplicate_zip_name_rejected(self):
        info=zipfile.ZipInfo("a.json")
        with self.assertRaises(ValueError):
            self.resumer.safe_archive_names([info,info],{"a.json"})

    def test_path_escape_rejected(self):
        with self.assertRaises(ValueError):
            self.resumer.safe_archive_names([zipfile.ZipInfo("../a.json")],{"../a.json"})

    def test_symlink_member_rejected(self):
        info=zipfile.ZipInfo("a.json");info.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):
            self.resumer.safe_archive_names([info],{"a.json"})

    def test_extra_zip_member_rejected(self):
        with self.assertRaises(ValueError):
            self.resumer.safe_archive_names([zipfile.ZipInfo("a.json"),zipfile.ZipInfo("extra")],{"a.json"})

    def test_missing_zip_member_rejected(self):
        with self.assertRaises(ValueError):
            self.resumer.safe_archive_names([zipfile.ZipInfo("a.json")],{"a.json","missing"})

    def test_bad_archive_bytes_fail_before_zip_parser(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            path=Path(directory)/"deliberately-invalid.zip"
            path.write_bytes(b"Negative boundary test; not original archive bytes.")
            with mock.patch.object(self.resumer.zipfile,"ZipFile",
                    side_effect=AssertionError("must reject bytes before ZIP parser")) as parser:
                with self.assertRaises(ValueError):
                    self.resumer.unpack(path,Path(directory)/"unused",self.descriptor)
                parser.assert_not_called()

    def test_retained_finite_fixture_is_exact(self):
        path=CONTROL+"/test_finite8.py"
        self.assertEqual(self.policy["program_sha256"][path],
                         "5b0550dce6d6f1d76ef142739bf36d9f8c32dd173ff6834ccc11094ed0be3f61")
        self.assertEqual(self.common.digest(self.root/path),self.policy["program_sha256"][path])
        suite=unittest.defaultTestLoader.loadTestsFromTestCase(self.old_fixture.FiniteEightControls)
        self.assertEqual(suite.countTestCases(),59)

    def test_remaining_action_and_assertion_partition(self):
        cfg=self.policy["resume_four"]
        self.assertEqual(cfg["completed_modules"],self.policy["target_order"][:4])
        self.assertEqual(cfg["fresh_modules"],self.policy["target_order"][4:])
        self.assertEqual(cfg["original_actions"],16)
        self.assertEqual(cfg["fresh_actions"],16)
        self.assertEqual(sum(len(self.policy["targets"][n]["new_endpoints"])
                            for n in cfg["fresh_modules"]),10)
        self.assertEqual(self.policy["scope"]["closure_modules"],331)

    def test_workflow_keeps_all_gates_before_reuse_and_new_proofs(self):
        text=(self.root/WORKFLOW).read_text()
        original='python3 -B "$CONTROL/test_finite8.py"'
        new='python3 -B "$CONTROL/test_resume_four.py"'
        restore='python3 -B "$CONTROL/resume_four.py"'
        proof='python3 -u -B "$CONTROL/run.py"'
        self.assertEqual(text.count(new),1)
        self.assertEqual(text.count(restore),1)
        self.assertLess(text.index(original),text.index(new))
        self.assertLess(text.index(new),text.index('tools/verify.py --rules-only'))
        self.assertLess(text.index('record.update(status="passed",compiler='),text.index(restore))
        self.assertLess(text.index(restore),text.index(proof))
        self.assertIn("branches: ["+self.policy["branch"]+"]",text)
        manifest=self.common.jread(self.root/self.policy["prerequisites"]["path"])
        self.assertEqual(manifest["required_command_count"],25)
        self.assertEqual(manifest["required_test_count"],4391+EXPECTED_TEST_COUNT)
        self.assertEqual(manifest["retained_finite_tests"],59)
        self.assertEqual(manifest["new_resume_tests"],EXPECTED_TEST_COUNT)

def install_contract(case):
    def test(self):
        records=copy.deepcopy(self.records)
        self.mutate(records,case)
        with self.assertRaises((ValueError,AssertionError)):
            self.validate(records=records)
    return test

def install_api(case):
    def test(self):
        meta=copy.deepcopy(self.metadata[case["origin"]])
        self.mutate(meta,case)
        validator=(self.resumer.original_api_metadata if case["origin"]=="original"
                   else self.resumer.transport_api_metadata)
        with self.assertRaises(ValueError):
            validator(meta,self.descriptor)
    return test

def install_config(case):
    def test(self):
        policy=copy.deepcopy(self.policy)
        self.mutate(policy,case)
        with self.assertRaises(ValueError):
            self.common.scope(policy)
    return test

def install_text(path):
    def test(self):
        texts=dict(self.texts)
        self.assertIn(path,texts)
        texts[path]=texts[path]+b"\n"
        with self.assertRaises(ValueError):
            self.resumer.validate_text_pins(texts,self.descriptor)
    return test

def load_cases():
    root=Path.cwd()
    policy_raw=(root/CONTROL/"policy.json").read_bytes()
    if hashlib.sha256(policy_raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual policy before fixture declaration")
    policy=json.loads(policy_raw)
    path=CONTROL+"/resume_four_cases.json"
    raw=(root/path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=policy["program_sha256"][path]:
        raise AssertionError("exact mutation declarations")
    return json.loads(raw)

CASES=load_cases()
for case in CASES["contract_cases"]:
    setattr(OriginalFourContracts,"test_contract_rejects_"+case["label"],install_contract(case))
for case in CASES["api_cases"]:
    setattr(OriginalFourContracts,"test_api_rejects_"+case["label"],install_api(case))
for case in CASES["config_cases"]:
    setattr(OriginalFourContracts,"test_config_rejects_"+case["label"],install_config(case))
for i,path in enumerate(CASES["text_corruption_cases"]):
    setattr(OriginalFourContracts,"test_original_text_rejects_"+str(i).zfill(3),install_text(path))

EXPECTED_TEST_COUNT=325
if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OriginalFourContracts)
    if suite.countTestCases()!=EXPECTED_TEST_COUNT:
        raise AssertionError("all original-four regression declarations are mandatory")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
