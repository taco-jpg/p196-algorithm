#!/usr/bin/env python3
"""Historical F pure-contract fixtures for a separately admitted G controller.

This module does not admit a current run. The caller authenticates its real G
policy, branch, program pins and test entry points, then supplies the exact
historical F policy and a byte-authenticated Python module loader.

load_suite returns (unittest.TestSuite, metadata). It never reads a current policy file or
PINS_SHA256, imports an old fixture module, changes os.environ, acquires original
material, restores objects, or invokes Lean. Three retained synthetic bad-hash
tests use the caller's existing RUNNER_TEMP without changing it.
"""
import copy
import hashlib
import json
import os
import stat
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

HISTORICAL_REF = "1c789f72bad38a5a7f7b1e789fe060d82f9a3ffe"
HISTORICAL_POLICY_SHA256 = "b9ace048ca7d37cb14ba2ab3b1c42e73085fa9140756057cc028aa4ee716fbae"
HISTORICAL_POLICY_OBJECT_SHA256 = "cc2b96a37a282d8e03ef5d8c7784a3852a30169a83ff18ddd98250d4767e29f1"
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
PRIOR_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
EXPECTED_RETAINED = {"original_eight": 730, "original_one": 258, "original_two": 332}
HISTORICAL_TOTALS = {"original_eight": 737, "original_one": 278, "original_two": 355}


def _need(ok, label):
    if not ok:
        raise AssertionError(label)


def _policy_context(historical_policy):
    _need(isinstance(historical_policy, dict), "parsed authenticated historical F policy")
    policy = copy.deepcopy(historical_policy)
    raw = json.dumps(policy, sort_keys=True, separators=(",", ":"),
                     ensure_ascii=False).encode("utf-8")
    _need(hashlib.sha256(raw).hexdigest() == HISTORICAL_POLICY_OBJECT_SHA256,
          "exact historical F policy object; no current-policy substitution")
    return policy


def _read_context(root, historical_policy, load_pinned):
    root = Path(root).resolve()
    policy = _policy_context(historical_policy)
    _need(callable(load_pinned), "caller-provided authenticated module loader")
    loaded = {}

    def module(path, label):
        wanted = policy["program_sha256"][path]
        loaded[path] = wanted
        return load_pinned(path, wanted, label)

    common = module(CONTROL + "/common.py", "historical_f_common")
    eight = module(CONTROL + "/restore_eight.py", "historical_f_restore_eight")
    one = module(CONTROL + "/resume_one.py", "historical_f_resume_one")
    two = module(CONTROL + "/resume_two.py", "historical_f_resume_two")
    utility = module(policy["utility_path"], "historical_f_utility")
    previous = module(PRIOR_CONTROL + "/resume_four.py", "historical_f_prior_four")
    common.scope(policy)

    data_pins = {}

    def data_path(path):
        wanted = policy["program_sha256"][path]
        data_pins[path] = wanted
        return common.jread(common.pinned(root, path, wanted))

    def data(name):
        return data_path(CONTROL + "/" + name)

    fragment_pins = {}

    def assemble(mapping):
        result = {}
        for name, parts in mapping.items():
            chunks = []
            for pin in parts:
                raw = common.pinned(root, pin["path"], pin["sha256"]).read_bytes()
                _need(len(raw) == pin["bytes"], "exact historical text fragment length")
                signature = (pin["sha256"], pin["bytes"])
                if pin["path"] in fragment_pins:
                    _need(fragment_pins[pin["path"]] == signature,
                          "one immutable identity per historical fragment path")
                fragment_pins[pin["path"]] = signature
                chunks.append(raw)
            result[name] = b"".join(chunks)
        return result

    eight_descriptor = eight.load_descriptor(root, common, policy)
    eight_sources = data("fixture_sources.json")
    eight_metadata = data("original_metadata_fixture.json")
    eight_texts = assemble(eight_sources["original_eight"])
    prior_texts = assemble(eight_descriptor["prior_four"]["fixture_sources"])
    eight.validate_texts(eight_texts, eight_descriptor)
    previous.validate_text_pins(prior_texts, eight_descriptor["prior_four"])
    eight_records = {n: json.loads(raw) for n, raw in eight_texts.items()
                     if n.endswith(".json")}
    prior_records = {n: json.loads(raw) for n, raw in prior_texts.items()
                     if n.endswith(".json")}
    prior_result = previous.validate_contracts(
        prior_texts, prior_records, eight_descriptor["prior_four"],
        eight_records["policy.json"], utility.audit_axioms)

    one_descriptor = one.load_descriptor(root, common, policy)
    one_sources = data("original_one_fixture_sources.json")
    one_metadata = data("original_one_metadata_fixture.json")
    one_texts = assemble(one_sources["original_one"])
    one.validate_texts(one_texts, one_descriptor)
    one_records = {n: json.loads(raw) for n, raw in one_texts.items()
                   if n.endswith(".json")}
    original323_raw = prior_texts["accepted_inputs.json"]
    _need(hashlib.sha256(original323_raw).hexdigest() ==
          "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4",
          "exact nested original323 text")
    accepted323 = json.loads(original323_raw)
    eight_bindings, _ = eight.bindings_and_locations(
        Path("/synthetic-no-io"), eight_descriptor)

    two_descriptor = two.load_descriptor(root, common, policy, one)
    two_sources = data("original_two_fixture_sources.json")
    two_metadata = data("original_two_metadata_fixture.json")
    two_texts = assemble(two_sources["original_two"])
    two.validate_texts(two_texts, two_descriptor)
    two_records = {n: json.loads(raw) for n, raw in two_texts.items()
                   if n.endswith(".json")}

    eight_cases = data("original_eight_cases.json")
    prior_cases = data_path(eight_cases["prior_contract_cases_file"])
    _need(policy["program_sha256"][eight_cases["prior_contract_cases_file"]] ==
          eight_cases["prior_contract_cases_sha256"],
          "same original-four case source")
    _need(len(prior_cases["contract_cases"]) ==
          eight_cases["prior_contract_case_count"] == 203 and
          len(prior_cases["text_corruption_cases"]) ==
          eight_cases["prior_text_corruption_count"] == 51,
          "all unchanged original-four contract and text cases")
    one_cases = data("original_one_cases.json")
    two_cases = data("original_two_cases.json")

    shared = {"root": root, "policy": policy, "common": common,
              "utility": utility, "previous": previous}
    eight_context = dict(shared, restorer=eight, descriptor=eight_descriptor,
                         sources=eight_sources, metadata=eight_metadata,
                         texts=eight_texts, prior_texts=prior_texts,
                         records=eight_records, prior_records=prior_records,
                         prior_result=prior_result)
    one_context = dict(shared, one=one, eight=eight, descriptor=one_descriptor,
                       eight_descriptor=eight_descriptor, sources=one_sources,
                       metadata=one_metadata, texts=one_texts, records=one_records,
                       original323_raw=original323_raw, accepted323=accepted323,
                       eight_bindings=eight_bindings)
    two_context = dict(shared, one=one, two=two, eight=eight,
                       descriptor=two_descriptor, one_descriptor=one_descriptor,
                       one_records=one_records, eight_descriptor=eight_descriptor,
                       sources=two_sources, metadata=two_metadata, texts=two_texts,
                       records=two_records, original323_raw=original323_raw,
                       accepted323=accepted323, eight_bindings=eight_bindings)
    metadata = {
        "historical_source_commit": HISTORICAL_REF,
        "historical_policy_sha256": HISTORICAL_POLICY_SHA256,
        "historical_policy_object_sha256": HISTORICAL_POLICY_OBJECT_SHA256,
        "module_pins": loaded,
        "data_pins": data_pins,
        "fragment_path_count": len(fragment_pins),
        "current_admission_performed": False,
        "original_material_acquired": False,
        "objects_restored": False,
        "native_actions": 0,
    }
    return (eight_context, one_context, two_context,
            eight_cases, prior_cases, one_cases, two_cases, metadata)


class _HistoricalEightContracts(unittest.TestCase):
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


def _eight_install_case(case):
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

def _eight_install_prior_contract(case):
    def test(self):
        records=copy.deepcopy(self.prior_records)
        self.mutate(records,case)
        with self.assertRaises((ValueError,AssertionError)):
            self.previous.validate_contracts(self.prior_texts,records,self.descriptor["prior_four"],
                self.records["policy.json"],self.utility.audit_axioms)
    return test

def _eight_install_text(path,prior=False):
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

class _HistoricalOneContracts(unittest.TestCase):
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

    def test_original_one_target_receipts_keep_empty_predecessors(self):
        target=self.records[self.one.NODE+"/target-0.json"]
        local=self.records[self.one.NODE+"/execution.json"]
        self.assertEqual(target["completed_predecessors"],[])
        self.assertEqual(target["predecessor_objects"],{})
        self.assertEqual(len(local["actions"]),3)
        self.assertEqual(local["full_type_audit"]["name"],self.one.ACTION_NAMES[3])
        self.assertEqual(self.one.ORIGINAL_OUT,Path("/home/runner/work/_temp/b-finite3-stage-isolated"))
        self.assertEqual(len(self.one.NODE_FILES),7)


def _one_install_case(case):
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

def _one_install_text(path):
    def test(self):
        texts=dict(self.texts)
        texts[path]+=b"\n"
        with self.assertRaises(ValueError):
            self.one.validate_texts(texts,self.descriptor)
    return test

class _HistoricalTwoContracts(unittest.TestCase):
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

    def test_original_W_target_receipt_keeps_empty_predecessors(self):
        target=self.records[self.two.NODE+"/target-0.json"]
        local=self.records[self.two.NODE+"/execution.json"]
        self.assertEqual(target["completed_predecessors"],[])
        self.assertEqual(target["predecessor_objects"],{})
        self.assertEqual(len(local["actions"]),3)
        self.assertEqual(local["full_type_audit"]["name"],self.two.ACTION_NAMES[3])
        self.assertEqual(self.two.ORIGINAL_OUT,Path("/home/runner/work/_temp/b-finite3-stage-isolated"))
        self.assertEqual(len(self.two.NODE_FILES),7)


def _two_install_case(case):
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

def _two_install_text(path):
    def test(self):
        texts=dict(self.texts)
        texts[path]+=b"\n"
        with self.assertRaises(ValueError):
            self.two.validate_texts(texts,self.descriptor)
    return test

EXCLUDED_STATIC_TESTS = {
    "original_eight": [
        "test_actual_E_admission_stops_at_mocked_archive",
        "test_failed_transport_stops_before_archive_request",
        "test_prior_D_ref_cannot_request_metadata",
        "test_second_attempt_cannot_request_metadata",
        "test_workflow_gates_precede_intake_and_proofs",
        "test_all_eight_authenticate_before_payload_copies",
        "test_declared_new_and_historical_fixture_counts"
    ],
    "original_one": [
        "test_actual_new_admission_stops_before_archive",
        "test_failed_transport_stops_before_zip",
        "test_existing_payload_blocks_all_requests",
        "test_existing_execution_blocks_all_requests",
        "test_existing_acceptance_blocks_all_requests",
        "test_existing_one_cache_blocks_all_requests",
        "test_current_restoration_has_separate_origin_and_fresh_counts",
        "test_install_authentication_precedes_payload_copy",
        "test_prepare_hook_preserves_source_and_object_absence_gate",
        "test_nested_hook_reuses_cached_eight_and_retains_metadata_checks",
        "test_run_preserves_indices_and_restores_before_first_inventory",
        "test_workflow_runs_all_new_prerequisites_before_acquisition",
        "test_declared_new_counts_and_unchanged_historical_result"
    ],
    "original_two": [
        "test_actual_new_admission_stops_before_archive",
        "test_failed_transport_stops_before_zip",
        "test_existing_payload_blocks_all_requests",
        "test_existing_execution_blocks_all_requests",
        "test_existing_acceptance_blocks_all_requests",
        "test_existing_two_cache_blocks_all_requests",
        "test_current_restoration_has_separate_origin_and_fresh_counts",
        "test_install_authentication_precedes_payload_copy",
        "test_prepare_hook_preserves_source_and_object_absence_gate",
        "test_nested_hook_reuses_cached_one_and_eight_with_metadata_checks",
        "test_run_preserves_indices_and_restores_before_first_inventory",
        "test_workflow_runs_all_new_prerequisites_before_acquisition",
        "test_declared_new_counts_and_unchanged_historical_result",
        "test_legacy_child_plan_is_distinct_from_current_execution",
        "test_cached_one_authentication_precedes_fresh_metadata",
        "test_both_contracts_precede_any_target_object_copy"
    ]
}


def _install(test_class, name, method):
    _need(name.startswith("test_") and not hasattr(test_class, name),
          "unique retained historical test name")
    setattr(test_class, name, method)


def _domain_counts(cases):
    counts = {}
    for case in cases:
        counts[case["domain"]] = counts.get(case["domain"], 0) + 1
    return counts


def load_suite(root, historical_policy, load_pinned):
    """Return every retained pure historical case and exact count metadata.

    The caller must authenticate HISTORICAL_POLICY_SHA256 from the original F
    bytes before passing its parsed object. load_pinned(path, sha256, label)
    returns the authenticated module at root/path. Current G admission and
    fresh workflow/restoration/count tests belong to the caller.
    """
    (eight_context, one_context, two_context, eight_cases, prior_cases,
     one_cases, two_cases, metadata) = _read_context(
         root, historical_policy, load_pinned)
    Eight = type("HistoricalOriginalEightContracts",
                 (_HistoricalEightContracts,),
                 dict(eight_context, __module__=__name__))
    One = type("HistoricalOriginalOneContracts",
               (_HistoricalOneContracts,),
               dict(one_context, __module__=__name__))
    Two = type("HistoricalOriginalTwoContracts",
               (_HistoricalTwoContracts,),
               dict(two_context, __module__=__name__))

    for case in eight_cases["cases"]:
        _install(Eight, "test_" + case["domain"] + "_rejects_" + case["label"],
                 _eight_install_case(case))
    for case in prior_cases["contract_cases"]:
        _install(Eight, "test_prior_contract_rejects_" + case["label"],
                 _eight_install_prior_contract(case))
    for i, path in enumerate(eight_cases["outer_text_corruption_cases"]):
        _install(Eight, "test_outer_text_rejects_" + str(i).zfill(3),
                 _eight_install_text(path))
    for i, path in enumerate(prior_cases["text_corruption_cases"]):
        _install(Eight, "test_prior_text_rejects_" + str(i).zfill(3),
                 _eight_install_text(path, True))
    for case in one_cases["cases"]:
        _install(One, "test_" + case["domain"] + "_rejects_" + case["label"],
                 _one_install_case(case))
    for i, path in enumerate(one_cases["text_corruption_cases"]):
        _install(One, "test_text_rejects_" + str(i).zfill(3),
                 _one_install_text(path))
    for case in two_cases["cases"]:
        _install(Two, "test_" + case["domain"] + "_rejects_" + case["label"],
                 _two_install_case(case))
    for i, path in enumerate(two_cases["text_corruption_cases"]):
        _install(Two, "test_text_rejects_" + str(i).zfill(3),
                 _two_install_text(path))

    classes = {"original_eight": Eight, "original_one": One,
               "original_two": Two}
    suites = {name: unittest.defaultTestLoader.loadTestsFromTestCase(cls)
              for name, cls in classes.items()}
    actual_counts = {name: suite.countTestCases()
                     for name, suite in suites.items()}
    _need(actual_counts == EXPECTED_RETAINED,
          "all 1320 retained pure historical cases are present")
    suite = unittest.TestSuite(list(suites.values()))
    _need(suite.countTestCases() == 1320, "exact historical contract total")
    metadata.update({
        "schema": "p196.g.historical-f-pure-contract-suite.v1",
        "historical_full_suite_counts": dict(HISTORICAL_TOTALS),
        "retained_case_counts": actual_counts,
        "retained_total": suite.countTestCases(),
        "retained_static_case_counts":
            {"original_eight": 14, "original_one": 10, "original_two": 10},
        "retained_dynamic_case_counts":
            {"original_eight": 716, "original_one": 248, "original_two": 322},
        "retained_mutation_domains": {
            "original_eight": _domain_counts(eight_cases["cases"]),
            "original_one": _domain_counts(one_cases["cases"]),
            "original_two": _domain_counts(two_cases["cases"]),
        },
        "retained_test_names": {
            name: unittest.defaultTestLoader.getTestCaseNames(cls)
            for name, cls in classes.items()
        },
        "excluded_static_tests": copy.deepcopy(EXCLUDED_STATIC_TESTS),
        "excluded_dynamic_admission_tests": {
            "original_one": ["test_admission_rejects_" + c["label"]
                             for c in one_cases["admission_cases"]],
            "original_two": ["test_admission_rejects_" + c["label"]
                             for c in two_cases["admission_cases"]],
        },
        "excluded_case_counts":
            {"original_eight": 7, "original_one": 20, "original_two": 23},
        "excluded_total": 50,
        "excluded_cases_require_genuine_current_G_equivalents": True,
        "historical_counts_are_not_current_G_execution_results": True,
    })
    return suite, metadata
