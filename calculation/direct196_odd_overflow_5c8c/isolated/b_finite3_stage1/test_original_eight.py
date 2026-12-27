#!/usr/bin/env python3
"""Exercise the exact original-eight restore boundary using original text only.

No fixture possesses an original binary or archive. Acquisition tests stop at a
mocked reader. Fresh F admission uses the actual F event and checkout.
"""
import copy, hashlib, importlib.util, json, os, stat, sys, tempfile, types, unittest, zipfile
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
PRIOR_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
WORKFLOW = ".github/workflows/research-direct196-b-finite3-native.yml"

class ArchiveBoundaryReached(Exception):
    pass

class OriginalEightContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path.cwd().resolve()
        cls.policy_path=cls.root/CONTROL/"policy.json"
        raw=cls.policy_path.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
            raise AssertionError("actual F policy")
        cls.policy=json.loads(raw)
        def load(path,label):
            source=cls.root/path
            if hashlib.sha256(source.read_bytes()).hexdigest()!=cls.policy["program_sha256"][path]:
                raise AssertionError("pinned fixture import")
            spec=importlib.util.spec_from_file_location(label,source)
            module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
            return module
        cls.common=load(CONTROL+"/common.py","b_finite3_eight_common_test")
        cls.restorer=load(CONTROL+"/restore_eight.py","b_finite3_eight_restore_test")
        cls.utility=load(cls.policy["utility_path"],"b_finite3_eight_utility_test")
        cls.previous=cls.restorer.prior_helper(cls.root,cls.common,cls.policy)
        cls.descriptor=cls.restorer.load_descriptor(cls.root,cls.common,cls.policy)
        def data(name):
            path=CONTROL+"/"+name
            return cls.common.jread(cls.common.pinned(cls.root,path,cls.policy["program_sha256"][path]))
        cls.sources=data("fixture_sources.json")
        cls.metadata=data("original_metadata_fixture.json")
        def assemble(mapping):
            result={}
            for name,parts in mapping.items():
                raw=[]
                for pin in parts:
                    source=cls.common.pinned(cls.root,pin["path"],pin["sha256"])
                    part=source.read_bytes()
                    if len(part)!=pin["bytes"]:
                        raise AssertionError("exact original text fragment length")
                    raw.append(part)
                result[name]=b"".join(raw)
            return result
        cls.texts=assemble(cls.sources["original_eight"])
        cls.prior_texts=assemble(cls.descriptor["prior_four"]["fixture_sources"])
        cls.restorer.validate_texts(cls.texts,cls.descriptor)
        cls.previous.validate_text_pins(cls.prior_texts,cls.descriptor["prior_four"])
        cls.records={n:json.loads(raw) for n,raw in cls.texts.items() if n.endswith(".json")}
        cls.prior_records={n:json.loads(raw) for n,raw in cls.prior_texts.items() if n.endswith(".json")}
        cls.prior_result=cls.previous.validate_contracts(cls.prior_texts,cls.prior_records,
            cls.descriptor["prior_four"],cls.records["policy.json"],cls.utility.audit_axioms)

    def validate(self,records=None,descriptor=None):
        return self.restorer.validate_outer_contracts(self.texts,self.records if records is None else records,
            self.descriptor if descriptor is None else descriptor,self.policy,self.prior_result,
            self.prior_records,self.utility.audit_axioms)

    def mutate(self,value,case):
        target=value
        for key in case["path"][:-1]:
            self.assertIn(key,target) if isinstance(target,dict) else self.assertLess(key,len(target))
            target=target[key]
        key=case["path"][-1]
        self.assertIn(key,target) if isinstance(target,dict) else self.assertLess(key,len(target))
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
                raise ArchiveBoundaryReached("mocked boundary; no archive acquired")
            self.assertIn(url,responses)
            return responses[url]
        reader=types.SimpleNamespace(get=mock.Mock(side_effect=read))
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,environment or {},clear=False):
                with mock.patch.object(self.common,"copy_exact",
                        side_effect=AssertionError("no payload copy before authentication")) as copied:
                    expected=ArchiveBoundaryReached if metadata is None and not environment else ValueError
                    with self.assertRaises(expected):
                        self.restorer.restore(self.root,Path(directory),self.common,self.policy,
                            self.descriptor,reader,self.utility)
                    copied.assert_not_called()
        return reader,urls

    def test_actual_E_admission_stops_at_mocked_archive(self):
        reader,urls=self.boundary()
        self.assertEqual([c.args[0] for c in reader.get.call_args_list],urls)

    def test_failed_transport_stops_before_archive_request(self):
        meta=copy.deepcopy(self.metadata["transport"])
        meta["run"]["conclusion"]="failure"
        reader,urls=self.boundary(meta)
        self.assertEqual([c.args[0] for c in reader.get.call_args_list],urls[:3])

    def test_prior_D_ref_cannot_request_metadata(self):
        reader,_=self.boundary(environment={"GITHUB_REF_NAME":"ci/direct196-finite8-resume4-ddb6bfdc-5c8c105226cc"})
        reader.get.assert_not_called()

    def test_second_attempt_cannot_request_metadata(self):
        reader,_=self.boundary(environment={"GITHUB_RUN_ATTEMPT":"2"})
        reader.get.assert_not_called()

    def test_whole_eight_original_contracts(self):
        leaves,objects,origins=self.validate()
        self.assertEqual(set(leaves),set(self.descriptor["completed_modules"]))
        self.assertEqual(set(objects),set(leaves))
        self.assertEqual(set(origins),set(leaves))
        self.assertEqual(len(objects),8)
        self.assertEqual(leaves,self.records["execution.json"]["targets"])
        self.assertTrue(all(isinstance(o["run_id"],str) for o in origins.values()))
        self.assertEqual(self.prior_records["execution.json"]["status"],"FAILED_INCOMPLETE")
        self.assertEqual(self.records["execution.json"]["status"],"ISOLATED_ACCEPTANCE")

    def test_original_prior_four_are_whole_unchanged_leaves(self):
        leaves,objects,origins=self.prior_result
        for name in self.descriptor["completed_modules"][:4]:
            self.assertEqual(leaves[name],self.records["execution.json"]["targets"][name])
            self.assertEqual(origins[name],self.records["execution.json"]["reused_contract_origins"][name])
        self.assertEqual(len(objects),4)

    def test_definition_credit_stays_separate(self):
        first=self.descriptor["completed_modules"][0]
        leaf=self.records["execution.json"]["targets"][first]
        self.assertEqual(leaf["new_endpoints"],[])
        self.assertEqual(len(leaf["definition_endpoints"]),2)
        self.assertFalse(leaf["new_mathematical_credit"])
        self.assertTrue(leaf["definition_support_credit"])
        self.assertEqual(self.descriptor["counts"]["mathematical_assertions"],19)
        self.assertEqual(self.descriptor["counts"]["definition_theorem_credit"],0)

    def test_input_bindings_preserve_origin_without_fresh_actions(self):
        bindings,locations=self.restorer.bindings_and_locations(Path("/synthetic-no-io"),self.descriptor)
        self.assertEqual(list(bindings),self.policy["input_modules"]["finite8"])
        self.assertEqual(len(bindings),8)
        for index,name in enumerate(self.descriptor["completed_modules"]):
            binding=bindings[name]
            self.assertIs(binding["new_compilation"],False)
            self.assertIs(binding["new_replay"],False)
            self.assertEqual(binding["original_origin"],self.descriptor["original_contract_origins"][name])
            self.assertIn("prior_four" if index<4 else "original",locations[name]["object"].parts)
        self.assertEqual(len(self.prior_records["accepted_inputs.json"]),323)

    def test_exact_two_container_and_member_counts(self):
        self.assertEqual(self.descriptor["transport"]["artifact_bytes"],758911)
        self.assertEqual(self.descriptor["prior_four"]["transport"]["artifact_bytes"],461413)
        self.assertEqual(len(self.previous.expected_archive_files(self.restorer.archive_view(self.descriptor))),55)
        self.assertEqual(len(self.previous.expected_archive_files(self.descriptor["prior_four"])),59)
        self.assertIs(self.metadata["archive_bytes_present"],False)
        self.assertIs(self.metadata["object_bytes_present"],False)

    def test_exact_original323_raw_catalog(self):
        raw=self.prior_texts["accepted_inputs.json"]
        self.assertEqual(len(raw),268695)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
            "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4")
        self.assertTrue(all(b["new_compilation"] is False and b["new_replay"] is False
                            for b in self.prior_records["accepted_inputs.json"].values()))

    def test_original_metadata_producers(self):
        self.restorer.original_success_metadata(self.metadata["original_success"],self.descriptor)
        self.previous.transport_api_metadata(self.metadata["transport"],self.descriptor)
        self.previous.transport_api_metadata(
            {k:self.records["original_four/"+k+".current.json"] for k in ("artifact","run","job")},
            self.descriptor["prior_four"])

    def test_wrong_container_hash_rejected_before_ZIP_parser(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            path=Path(directory)/"synthetic.zip"
            path.write_bytes(b"0"*self.descriptor["transport"]["artifact_bytes"])
            with mock.patch.object(self.previous.zipfile,"ZipFile") as parser:
                with self.assertRaises(ValueError):
                    self.previous.unpack(path,Path(directory)/"unused",
                                         self.restorer.archive_view(self.descriptor))
                parser.assert_not_called()

    def test_path_traversal_rejected(self):
        info=zipfile.ZipInfo("../escape")
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([info],{"../escape"})

    def test_duplicate_archive_member_rejected(self):
        info=zipfile.ZipInfo("a")
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([info,info],{"a"})

    def test_archive_symlink_rejected(self):
        info=zipfile.ZipInfo("a")
        info.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([info],{"a"})

    def test_missing_selected_archive_member_rejected(self):
        expected=self.previous.expected_archive_files(self.restorer.archive_view(self.descriptor))
        names=sorted(expected)
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names([zipfile.ZipInfo(n) for n in names[:-1]],expected)

    def test_extra_archive_member_rejected(self):
        expected=self.previous.expected_archive_files(self.restorer.archive_view(self.descriptor))
        infos=[zipfile.ZipInfo(n) for n in sorted(expected)]+[zipfile.ZipInfo("unselected")]
        with self.assertRaises(ValueError):
            self.previous.safe_archive_names(infos,expected)

    def test_changed_outer_text_pin_rejected(self):
        descriptor=copy.deepcopy(self.descriptor)
        descriptor["text_pins"]["acceptance.json"]["sha256"]="0"*64
        with self.assertRaises(ValueError):
            self.restorer.validate_texts(self.texts,descriptor)

    def test_workflow_gates_precede_intake_and_proofs(self):
        text=(self.root/WORKFLOW).read_text()
        upper='python3 -B "$CONTROL/test_b_finite3.py"'
        original='python3 -B "$CONTROL/test_original_eight.py"'
        entry='python3 -B "$CONTROL/prepare_original314.py"'
        prepare='python3 -B "$CONTROL/prepare.py"'
        proof='python3 -u -B "$CONTROL/run.py"'
        for token in (upper,original,entry,prepare,proof):
            self.assertEqual(text.count(token),1)
        self.assertLess(text.index(upper),text.index(original))
        self.assertLess(text.index(original),text.index('tools/verify.py --rules-only'))
        self.assertLess(text.index('tools/verify.py --rules-only'),text.index(entry))
        self.assertLess(text.index(entry),text.index(prepare))
        self.assertLess(text.index(prepare),text.index("Install the original pinned Lean release"))
        self.assertLess(text.index('record.update(status="passed",compiler='),text.index(proof))
        self.assertNotIn('$CONTROL/resume_four.py',text)
        self.assertIn("branches: ["+self.policy["branch"]+"]",text)

    def test_all_eight_authenticate_before_payload_copies(self):
        text=(self.root/CONTROL/"prepare.py").read_text()
        self.assertLess(text.index("finite8,locations,original323 = two.acquire_and_restore_context("),
                        text.index('    payload = out/"payload"',text.index("def prepare(")))
        copy=text.index('common.copy_exact(locations[name][kind]')
        self.assertGreater(copy,text.index("finite8,locations,original323 = two.acquire_and_restore_context("))
        helper=(self.root/CONTROL/"restore_eight.py").read_text()
        self.assertNotIn("common.copy_exact(",helper)
        self.assertIn('not (out/"payload").exists()',helper)

    def test_declared_new_and_historical_fixture_counts(self):
        manifest=self.common.jread(self.root/self.policy["prerequisites"]["path"])
        self.assertEqual(manifest["retained_C_test_count"],4332)
        self.assertEqual(manifest["historical_D_test_count"],4716)
        self.assertIs(manifest["historical_D_tests_repeated"],False)
        self.assertEqual(manifest["fresh_original_eight_test_count"],EXPECTED_TEST_COUNT)
        self.assertEqual(manifest["fresh_b_finite3_test_count"],126)
        self.assertEqual(manifest["required_command_count"],27)
        self.assertEqual(manifest["required_test_count"],4332+126+EXPECTED_TEST_COUNT+278+355)
        self.assertEqual(manifest["fresh_original_one_test_count"],278)
        self.assertEqual(manifest["fresh_original_two_test_count"],355)

def install_case(case):
    def test(self):
        domain=case["domain"]
        if domain=="records":
            records=copy.deepcopy(self.records)
            self.mutate(records,case)
            with self.assertRaises((ValueError,AssertionError)):
                self.validate(records=records)
        elif domain=="descriptor":
            descriptor=copy.deepcopy(self.descriptor)
            self.mutate(descriptor,case)
            with self.assertRaises((ValueError,AssertionError)):
                self.validate(descriptor=descriptor)
        else:
            metadata=copy.deepcopy(self.metadata[domain])
            self.mutate(metadata,case)
            validator=(self.restorer.original_success_metadata if domain=="original_success"
                       else self.previous.transport_api_metadata)
            with self.assertRaises(ValueError):
                validator(metadata,self.descriptor)
    return test

def install_prior_contract(case):
    def test(self):
        records=copy.deepcopy(self.prior_records)
        self.mutate(records,case)
        with self.assertRaises((ValueError,AssertionError)):
            self.previous.validate_contracts(self.prior_texts,records,self.descriptor["prior_four"],
                self.records["policy.json"],self.utility.audit_axioms)
    return test

def install_text(path,prior=False):
    def test(self):
        texts=dict(self.prior_texts if prior else self.texts)
        self.assertIn(path,texts)
        texts[path]+=b"\n"
        with self.assertRaises(ValueError):
            if prior:
                self.previous.validate_text_pins(texts,self.descriptor["prior_four"])
            else:
                self.restorer.validate_texts(texts,self.descriptor)
    return test

def load_cases():
    root=Path.cwd()
    raw=(root/CONTROL/"policy.json").read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual F policy before declarations")
    policy=json.loads(raw)
    def pinned(path):
        raw=(root/path).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=policy["program_sha256"][path]:
            raise AssertionError("exact original mutation declarations")
        return json.loads(raw)
    cases=pinned(CONTROL+"/original_eight_cases.json")
    previous=pinned(cases["prior_contract_cases_file"])
    if len(previous["contract_cases"])!=cases["prior_contract_case_count"] or len(previous["text_corruption_cases"])!=51:
        raise AssertionError("unchanged prior-four cases")
    return cases,previous

CASES,PRIOR_CASES=load_cases()
for case in CASES["cases"]:
    setattr(OriginalEightContracts,"test_"+case["domain"]+"_rejects_"+case["label"],install_case(case))
for case in PRIOR_CASES["contract_cases"]:
    setattr(OriginalEightContracts,"test_prior_contract_rejects_"+case["label"],install_prior_contract(case))
for i,path in enumerate(CASES["outer_text_corruption_cases"]):
    setattr(OriginalEightContracts,"test_outer_text_rejects_"+str(i).zfill(3),install_text(path))
for i,path in enumerate(PRIOR_CASES["text_corruption_cases"]):
    setattr(OriginalEightContracts,"test_prior_text_rejects_"+str(i).zfill(3),install_text(path,True))

EXPECTED_TEST_COUNT=737
if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OriginalEightContracts)
    if suite.countTestCases()!=EXPECTED_TEST_COUNT:
        raise AssertionError("all original-eight restore regressions are mandatory")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
