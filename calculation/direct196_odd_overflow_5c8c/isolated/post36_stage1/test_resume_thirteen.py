#!/usr/bin/env python3
"""Original thirteen-contract custody and named-carrier regressions; no proof execution."""
import copy, hashlib, importlib.util, json, os, tempfile, unittest, zipfile
from pathlib import Path
from unittest import mock
ROOT = Path(__file__).resolve().parents[4]
B = "calculation/direct196_odd_overflow_5c8c"
CONTROL = ROOT / B / "isolated/post36_stage1"
ORIGINAL = ROOT / B / "verification/post36_stage1_gate13_completed_original"
TWELVE = ROOT / B / "verification/post36_stage1_gate12_completed_original"
ELEVEN = ROOT / B / "verification/post36_stage1_gate11_completed_original"
NINE = ROOT / B / "verification/post36_stage1_gate10_completed_original"
EIGHT = ROOT / B / "verification/post36_stage1_gate9_completed_original"
SEVEN = ROOT / B / "verification/post36_stage1_gate8_completed_original"
SIX = ROOT / B / "verification/post36_stage1_gate7_completed_original"
FIVE = ROOT / B / "verification/post36_stage1_gate5_completed_original"
PARTIAL = ROOT / B / "verification/post36_stage1_gate4_partial_original"
FOUR = ROOT / B / "verification/post36_stage1_gate3_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_thirteen", CONTROL / "resume_thirteen.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

def pinned_records(directory, pins):
    result = {}
    for name, pin in pins.items():
        if name.endswith(".json"):
            data = (directory / name).read_bytes()
            assert len(data) == pin["bytes"] and hashlib.sha256(data).hexdigest() == pin["sha256"]
            result[name] = json.loads(data)
    return result

class ThirteenContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((ROOT / B / "verification/post36_stage1_gate15_completed_original/policy.json").read_bytes())
        cls.original_policy = resume.predecessor_policy(ROOT, cls.policy)
        cls.previous = resume.previous_helper(ROOT, cls.original_policy)
        cls.previous_policy = cls.previous.predecessor_policy(ROOT, cls.original_policy)
        cls.earlier = cls.previous.previous_helper(ROOT, cls.previous_policy)
        cls.earlier_policy = cls.earlier.predecessor_policy(ROOT, cls.previous_policy)
        cls.oldest = cls.earlier.previous_helper(ROOT, cls.earlier_policy)
        cls.oldest_policy = cls.oldest.predecessor_policy(ROOT, cls.earlier_policy)
        cls.initial = cls.oldest.previous_helper(ROOT, cls.oldest_policy)
        cls.initial_policy = cls.initial.predecessor_policy(ROOT, cls.oldest_policy)
        cls.foundation = cls.initial.previous_helper(ROOT, cls.initial_policy)
        cls.foundation_policy = cls.foundation.predecessor_policy(ROOT, cls.initial_policy)
        cls.anchor = cls.foundation.previous_helper(ROOT, cls.foundation_policy)
        cls.anchor_policy = cls.anchor.predecessor_policy(ROOT, cls.foundation_policy)
        cls.bedrock = cls.anchor.previous_helper(ROOT, cls.anchor_policy)
        cls.bedrock_policy = cls.bedrock.predecessor_policy(ROOT, cls.anchor_policy)
        cls.partial, cls.old, cls.old_policy = cls.bedrock.previous_helpers(ROOT, cls.bedrock_policy)
        cls.records = pinned_records(ORIGINAL, cls.policy["resume_thirteen"]["files"])
        cls.twelve = pinned_records(TWELVE, cls.original_policy["resume_twelve"]["files"])
        cls.eleven = pinned_records(ELEVEN, cls.previous_policy["resume_eleven"]["files"])
        cls.nine = pinned_records(NINE, cls.earlier_policy["resume_nine"]["files"])
        cls.eight = pinned_records(EIGHT, cls.oldest_policy["resume_eight"]["files"])
        cls.seven = pinned_records(SEVEN, cls.initial_policy["resume_seven"]["files"])
        cls.six = pinned_records(SIX, cls.foundation_policy["resume_six"]["files"])
        cls.five = pinned_records(FIVE, cls.anchor_policy["resume_five"]["files"])
        cls.partial_records = pinned_records(PARTIAL, cls.bedrock_policy["resume_nine_run_partial"]["files"])
        cls.four = pinned_records(FOUR, cls.old_policy["resume_four"]["files"])
        cls.four_leaves = cls.old.validate_contracts(cls.four, cls.four["policy.json"],
                                                     cls.four["runtime.json"], cls.old_policy)
        cls.native = cls.partial.validate_contracts(cls.partial_records, cls.old_policy,
            cls.partial_records["runtime.json"], cls.bedrock_policy, cls.four_leaves)
        cls.five_leaves = cls.bedrock.validate_contracts(cls.five, cls.bedrock_policy,
            cls.anchor_policy, cls.four_leaves, cls.native)
        cls.six_leaves = cls.anchor.validate_contracts(cls.six, cls.anchor_policy,
            cls.foundation_policy, cls.five_leaves)
        cls.seven_leaves = cls.foundation.validate_contracts(cls.seven, cls.foundation_policy,
            cls.initial_policy, cls.six_leaves)
        cls.eight_leaves = cls.initial.validate_contracts(cls.eight, cls.initial_policy,
            cls.oldest_policy, cls.seven_leaves)
        cls.nine_leaves = cls.oldest.validate_contracts(cls.nine, cls.oldest_policy,
            cls.earlier_policy, cls.eight_leaves)
        cls.eleven_leaves = cls.earlier.validate_contracts(cls.eleven, cls.earlier_policy,
            cls.previous_policy, cls.nine_leaves)
        cls.old_leaves = cls.previous.validate_contracts(cls.twelve, cls.previous_policy,
            cls.original_policy, cls.eleven_leaves)
        cls.guard = resume.load_pinned(ROOT, resume.TRANSPORT_GUARD,
                                      resume.TRANSPORT_GUARD_SHA, "original_low_next_transport_fixture")

    def check(self, case=None):
        values = [copy.deepcopy(x) for x in
                  (self.records, self.original_policy, self.policy, self.old_leaves)]
        if case:
            current = values[case["group"]]
            for key in case["path"][:-1]:
                current = current[key]
            current[case["path"][-1]] = copy.deepcopy(case["value"])
            name = case.get("module", resume.FRESH_MODULE)
            index = resume.MODULES.index(name)
            node = "targets/" + str(index).zfill(2) + "_" + name.rsplit(".", 1)[1] + "/"
            if case.get("sync_target"):
                target = values[0][node + "target-0.json"]
                local = values[0][node + "execution.json"]
                local["targets"] = {name:copy.deepcopy(target)}
                local["actions"] = [copy.deepcopy(target[k])
                                   for k in ("build", "replay", "endpoint_audit")]
            if case.get("sync_actions"):
                local = values[0][node + "execution.json"]
                values[2]["resume_thirteen"]["successful_actions"][name] = (
                    copy.deepcopy(local["actions"]) + [copy.deepcopy(local["full_type_audit"])])
        resume.predecessor_policy(ROOT, values[2])
        resume.exact_transport(values[2]["resume_thirteen"]["transport"])
        return resume.validate_contracts(*values)

    def test_actual_ten_layer_original_chain(self):
        leaves = self.check()
        self.assertEqual(list(leaves), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 33)
        self.assertEqual(len(self.old_leaves), 12)
        self.assertEqual(len(self.four_leaves), 4)

    def test_exact_policy_inverse_and_old_layer_apis(self):
        self.assertEqual(resume.predecessor_policy(ROOT, self.policy), self.records["policy.json"])
        self.assertEqual(self.previous.predecessor_policy(ROOT, self.original_policy), self.twelve["policy.json"])
        self.assertEqual(self.earlier.predecessor_policy(ROOT, self.previous_policy), self.eleven["policy.json"])
        self.assertEqual(self.oldest.predecessor_policy(ROOT, self.earlier_policy), self.nine["policy.json"])
        self.assertEqual(self.initial.predecessor_policy(ROOT, self.oldest_policy), self.eight["policy.json"])
        self.assertEqual(self.foundation.predecessor_policy(ROOT, self.initial_policy), self.seven["policy.json"])
        self.assertEqual(self.anchor.predecessor_policy(ROOT, self.foundation_policy), self.six["policy.json"])
        self.assertEqual(self.bedrock.predecessor_policy(ROOT, self.anchor_policy), self.five["policy.json"])
        self.assertEqual(self.partial.predecessor_policy(ROOT, self.bedrock_policy),
                         self.partial_records["policy.json"])
        self.assertEqual(self.policy["scope"]["closure_modules"], 361)

    def test_original_four_actions_are_the_authenticated_job_records(self):
        count = 0
        for index, name in enumerate(resume.FRESH_MODULES, 12):
            node = "targets/" + str(index).zfill(2) + "_" + name.rsplit(".", 1)[1] + "/"
            local = self.records[node + "execution.json"]
            actual = local["actions"] + [local["full_type_audit"]]
            self.assertEqual(actual, self.policy["resume_thirteen"]["successful_actions"][name])
            self.assertEqual(len(actual), 4)
            self.assertTrue(all(a["status"] == "passed" and a["exit_code"] == 0 for a in actual))
            count += len(actual)
        self.assertEqual(count, 4)

    def test_same_twelve_and_mixed_origins_are_retained(self):
        leaves = self.check()
        self.assertEqual({n:leaves[n] for n in resume.MODULES[:12]}, self.old_leaves)
        mixed = leaves[resume.MIXED_MODULE]["reused_partial_phase_origin"]
        self.assertEqual(mixed["run_id"], 51879167300)
        self.assertFalse(mixed["original_full_type_audit_passed"])
        self.assertEqual(self.original_policy["resume_five"]["original"]["run_id"], 51882875562)

    def test_original_staging_receipt_matches_unchanged_twelve_validator(self):
        with mock.patch.dict(os.environ, {"GITHUB_SHA":"fixture", "PINS_SHA256":"fixture"}):
            record = self.previous.stage_record(self.original_policy, self.old_leaves)
        record["source_commit"] = self.policy["resume_thirteen"]["original"]["source_commit"]
        record["policy_sha256"] = resume.BASE_POLICY_SHA
        self.assertEqual(record, self.records["twelve_resume/receipt.json"])

    def test_stage_record_accounts_for_all_thirteen_origins(self):
        with mock.patch.dict(os.environ, {"GITHUB_SHA":"fixture", "PINS_SHA256":"fixture"}):
            record = resume.stage_record(self.policy, self.check())
        self.assertEqual(record["original_completed_actions"], 52)
        self.assertEqual(record["original_full_assertions"], 33)
        self.assertEqual(record["original_run"], 51930530147)
        self.assertEqual(record["first_four_original_run"], 51875073175)
        self.assertEqual(record["mixed_phase_origin"]["run_id"], 51879167300)
        self.assertEqual(record["mixed_full_audit_origin"]["run_id"], 51882875562)
        self.assertEqual(record["mixed_full_audit_origin"]["action"],
                         self.policy["resume_five"]["full_type_audit_action"])
        self.assertEqual(record["Lean_invocations"], 0)
        self.assertFalse(record["new_mathematical_acceptance_claimed"])

    def test_all_resolved_original_receipt_hashes(self):
        for name, leaf in self.check().items():
            if name in resume.FRESH_MODULES:
                path = ORIGINAL / leaf["receipt"].removeprefix("thirteen_resume/original/")
            elif name in self.previous.FRESH_MODULES:
                path = TWELVE / leaf["receipt"].removeprefix("twelve_resume/original/")
            elif name in self.earlier.FRESH_MODULES:
                path = ELEVEN / leaf["receipt"].removeprefix("eleven_resume/original/")
            elif name == self.oldest.FRESH_MODULE:
                path = NINE / leaf["receipt"].removeprefix("nine_resume/original/")
            elif name == self.initial.FRESH_MODULE:
                path = EIGHT / leaf["receipt"].removeprefix("eight_resume/original/")
            elif name == self.foundation.FRESH_MODULE:
                path = SEVEN / leaf["receipt"].removeprefix("seven_resume/original/")
            elif name == self.anchor.FRESH_MODULE:
                path = SIX / leaf["receipt"].removeprefix("six_resume/original/")
            elif name == resume.MIXED_MODULE:
                path = FIVE / leaf["receipt"].removeprefix("five_resume/original/")
            else:
                path = FOUR / leaf["receipt"].removeprefix("complete_resume/original/")
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), leaf["receipt_sha256"])

    def test_all_twenty_four_original_text_hashes(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (24, 2))
        self.assertEqual(text | binary, set(self.policy["resume_thirteen"]["files"]))
        for name in text:
            data = (ORIGINAL / name).read_bytes()
            pin = self.policy["resume_thirteen"]["files"][name]
            self.assertEqual((len(data), hashlib.sha256(data).hexdigest()), (pin["bytes"], pin["sha256"]))

    def test_exact_executed_exporter_identity(self):
        original = self.policy["resume_thirteen"]["original"]
        self.assertEqual(set(self.guard.MEMBERS), resume.TEXT_MEMBERS)
        self.assertEqual(set(self.guard.BINARY_MEMBERS), resume.BINARY_MEMBERS)
        self.assertEqual((self.guard.SOURCE, self.guard.RUN, self.guard.JOB, self.guard.ARTIFACT),
                         (original["source_commit"], original["run_id"], original["job_id"], original["artifact_id"]))
        self.assertEqual((self.guard.SIZE, self.guard.ZIP_SHA),
                         (original["artifact_bytes"], original["artifact_sha256"]))

    def test_both_native_and_transport_original_metadata(self):
        for kind, prefix in (("original", "native"), ("transport", "transport")):
            cfg = self.policy["resume_thirteen"][kind]
            artifacts = json.loads((ORIGINAL / ("api-" + prefix + "-artifacts.json")).read_bytes())
            jobs = json.loads((ORIGINAL / ("api-" + prefix + "-jobs.json")).read_bytes())
            a = next(x for x in artifacts["artifacts"] if x["id"] == cfg["artifact_id"])
            j = next(x for x in jobs["jobs"] if x["id"] == cfg["job_id"])
            r = json.loads((ORIGINAL / ("api-" + prefix + "-run.json")).read_bytes())
            self.old.check_api(a, r, j, cfg)
            changed = copy.deepcopy(a)
            changed["digest"] = "sha256:" + "0" * 64
            with self.assertRaises(ValueError):
                self.old.check_api(changed, r, j, cfg)

    def test_exact_named_container_is_the_only_new_allowance(self):
        cfg = self.policy["resume_thirteen"]["transport"]
        resume.exact_transport(cfg)
        self.assertEqual(cfg, resume.EXACT_TRANSPORT)
        self.assertEqual(cfg["artifact_bytes"], 7442629)
        self.assertGreater(cfg["artifact_bytes"], 2 * 1048576)
        for key, old in cfg.items():
            with self.subTest(field=key):
                changed = copy.deepcopy(cfg)
                changed[key] = old + 1 if isinstance(old, int) else old + "-changed"
                with self.assertRaises(ValueError):
                    resume.exact_transport(changed)

    def test_unreviewed_container_rejected_before_network(self):
        policy = copy.deepcopy(self.policy)
        policy["resume_thirteen"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(resume, "load_pinned", return_value=reader), \
                 mock.patch.object(resume, "fetch_api") as metadata:
                with self.assertRaises(ValueError):
                    resume.restore_thirteen(ROOT, Path(directory), policy, self.original_policy,
                        self.previous, self.previous_policy, self.earlier, self.earlier_policy,
                        self.oldest, self.oldest_policy, self.initial, self.initial_policy,
                        self.foundation, self.foundation_policy, self.anchor, self.anchor_policy,
                        self.bedrock, self.bedrock_policy, self.partial, self.old)
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_twelve_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.original_policy)
        policy["resume_twelve"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.previous, "fetch_api") as metadata, \
                 mock.patch.object(resume, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    resume.restore_previous(reader, self.previous, self.earlier, self.oldest,
                        self.initial, self.foundation, self.anchor, self.bedrock, self.partial, self.old,
                        Path(directory), policy, self.previous_policy, self.earlier_policy,
                        self.oldest_policy, self.initial_policy, self.foundation_policy,
                        self.anchor_policy, self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_eleven_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.previous_policy)
        policy["resume_eleven"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.earlier, "fetch_api") as metadata, \
                 mock.patch.object(resume, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.previous.restore_previous(reader, self.earlier, self.oldest, self.initial,
                        self.foundation, self.anchor, self.bedrock, self.partial, self.old,
                        Path(directory), policy, self.earlier_policy, self.oldest_policy,
                        self.initial_policy, self.foundation_policy, self.anchor_policy,
                        self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_nine_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.earlier_policy)
        policy["resume_nine"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.oldest, "fetch_api") as metadata, \
                 mock.patch.object(resume, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.earlier.restore_previous(reader, self.oldest, self.initial, self.foundation,
                        self.anchor, self.bedrock, self.partial, self.old, Path(directory), policy,
                        self.oldest_policy, self.initial_policy, self.foundation_policy,
                        self.anchor_policy, self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_eight_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.oldest_policy)
        policy["resume_eight"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.initial, "fetch_api") as metadata, \
                 mock.patch.object(self.oldest, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.oldest.restore_previous(reader, self.initial, self.foundation, self.anchor,
                        self.bedrock, self.partial, self.old, Path(directory), policy,
                        self.initial_policy, self.foundation_policy, self.anchor_policy, self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_seven_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.initial_policy)
        policy["resume_seven"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.foundation, "fetch_api") as metadata, \
                 mock.patch.object(self.initial, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.initial.restore_previous(reader, self.foundation, self.anchor, self.bedrock,
                        self.partial, self.old, Path(directory), policy,
                        self.foundation_policy, self.anchor_policy, self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_six_named_bound_is_still_enforced_before_network_or_copy(self):
        policy = copy.deepcopy(self.foundation_policy)
        policy["resume_six"]["transport"]["artifact_bytes"] += 1
        reader = mock.Mock()
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.anchor, "fetch_api") as metadata, \
                 mock.patch.object(self.foundation, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.foundation.restore_previous(reader, self.anchor, self.bedrock,
                        self.partial, self.old, Path(directory), policy,
                        self.anchor_policy, self.bedrock_policy)
                copied.assert_not_called()
                metadata.assert_not_called()
                reader.get.assert_not_called()

    def test_original_five_bound_is_still_enforced_before_copy(self):
        policy = copy.deepcopy(self.anchor_policy)
        policy["resume_five"]["transport"]["artifact_bytes"] = 2 * 1048576 + 1
        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.object(self.bedrock, "fetch_api"), \
                 mock.patch.object(self.anchor, "copy_original") as copied:
                with self.assertRaises(ValueError):
                    self.anchor.restore_previous(mock.Mock(), self.bedrock, self.partial,
                        self.old, Path(directory), policy, self.bedrock_policy)
                copied.assert_not_called()

    def test_authenticated_copy_remains_exclusive(self):
        with tempfile.TemporaryDirectory() as directory:
            source, dest = Path(directory) / "source", Path(directory) / "dest"
            data = b"synthetic non-proof copy fixture"
            source.write_bytes(data)
            wanted = hashlib.sha256(data).hexdigest()
            resume.copy_original(source, dest, wanted, len(data))
            self.assertEqual(dest.read_bytes(), data)
            with self.assertRaises(ValueError):
                resume.copy_original(source, dest, wanted, len(data))

    def test_bad_copy_pin_fails_before_destination(self):
        with tempfile.TemporaryDirectory() as directory:
            source, dest = Path(directory) / "source", Path(directory) / "dest"
            source.write_bytes(b"x")
            with self.assertRaises(ValueError):
                resume.copy_original(source, dest, "0" * 64, 1)
            self.assertFalse(dest.exists())

    def small_archive(self, directory, extra=False, missing=False):
        archive = Path(directory) / "original-outputs.zip"
        entries = {name:b"{}\n" for name in resume.META}
        entries["fixture.txt"] = b"synthetic bounded member\n"
        if extra:
            entries["unexpected.txt"] = b"x"
        if missing:
            entries.pop("fixture.txt")
        with zipfile.ZipFile(archive, "w") as z:
            for name, data in entries.items():
                z.writestr(name, data)
        return archive, entries

    def test_generic_bounded_archive_roundtrip_without_native_objects(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            archive, entries = self.small_archive(directory)
            resume.unpack_fixed(archive, base / "original", {"fixture.txt"}, set())
            cfg = {"transport":{"artifact_bytes":archive.stat().st_size,
                                 "artifact_sha256":resume.sha(archive)},
                   "files":{"fixture.txt":{"bytes":len(entries["fixture.txt"]),
                                            "sha256":hashlib.sha256(entries["fixture.txt"]).hexdigest()}}}
            resume.validate_archive(base, cfg, {"fixture.txt"}, set())

    def test_unlisted_member_rejected_before_extraction(self):
        with tempfile.TemporaryDirectory() as directory:
            archive, _ = self.small_archive(directory, extra=True)
            target = Path(directory) / "original"
            with self.assertRaises(ValueError):
                resume.unpack_fixed(archive, target, {"fixture.txt"}, set())
            self.assertEqual(list(target.rglob("*")), [])

    def test_missing_member_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            archive, _ = self.small_archive(directory, missing=True)
            with self.assertRaises(ValueError):
                resume.unpack_fixed(archive, Path(directory) / "original", {"fixture.txt"}, set())

    def test_generic_archive_digest_is_mandatory(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            archive, entries = self.small_archive(directory)
            resume.unpack_fixed(archive, base / "original", {"fixture.txt"}, set())
            cfg = {"transport":{"artifact_bytes":archive.stat().st_size, "artifact_sha256":"0" * 64},
                   "files":{"fixture.txt":{"bytes":len(entries["fixture.txt"]),
                                            "sha256":hashlib.sha256(entries["fixture.txt"]).hexdigest()}}}
            with self.assertRaises(ValueError):
                resume.validate_archive(base, cfg, {"fixture.txt"}, set())

    def test_failed_fork_object_is_absent_and_status_stays_incomplete(self):
        self.assertEqual(self.records["execution.json"]["status"], "FAILED_INCOMPLETE")
        self.assertEqual(self.records["execution.json"]["active_target"], resume.FAILED_MODULE)
        self.assertNotIn(resume.FAILED_MODULE, self.check())
        self.assertNotIn(self.policy["targets"][resume.FAILED_MODULE]["object"],
                         {name.removeprefix("payload/") for name in resume.BINARY_MEMBERS})

CASES = json.loads("[{\"name\":\"global_source_commit\",\"group\":0,\"path\":[\"execution.json\",\"source_commit\"],\"value\":\"0000000000000000000000000000000000000000\"},{\"name\":\"global_run_id\",\"group\":0,\"path\":[\"execution.json\",\"run_id\"],\"value\":\"0\"},{\"name\":\"global_run_attempt\",\"group\":0,\"path\":[\"execution.json\",\"run_attempt\"],\"value\":2},{\"name\":\"global_policy_sha256\",\"group\":0,\"path\":[\"execution.json\",\"policy_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"global_status\",\"group\":0,\"path\":[\"execution.json\",\"status\"],\"value\":\"ISOLATED_ACCEPTANCE\"},{\"name\":\"global_active_target\",\"group\":0,\"path\":[\"execution.json\",\"active_target\"],\"value\":\"P196.Direct196Overflow.AZeroZeroOneNineRun\"},{\"name\":\"global_completed_targets\",\"group\":0,\"path\":[\"execution.json\",\"completed_targets\"],\"value\":[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"P196.Direct196Overflow.AZeroFourteenNineForced\"]},{\"name\":\"global_completed_full_type_audits\",\"group\":0,\"path\":[\"execution.json\",\"completed_full_type_audits\"],\"value\":[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"P196.Direct196Overflow.AZeroFourteenNineForced\"]},{\"name\":\"global_reused_native_modules\",\"group\":0,\"path\":[\"execution.json\",\"reused_native_modules\"],\"value\":[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\"]},{\"name\":\"global_fresh_native_modules\",\"group\":0,\"path\":[\"execution.json\",\"fresh_native_modules\"],\"value\":[]},{\"name\":\"global_accepted_inputs\",\"group\":0,\"path\":[\"execution.json\",\"accepted_inputs\"],\"value\":322},{\"name\":\"global_original_completed_actions_reused\",\"group\":0,\"path\":[\"execution.json\",\"original_completed_actions_reused\"],\"value\":20},{\"name\":\"global_original_actions_repeated\",\"group\":0,\"path\":[\"execution.json\",\"original_actions_repeated\"],\"value\":1},{\"name\":\"global_canonical_full_gate_pass\",\"group\":0,\"path\":[\"execution.json\",\"canonical_full_gate_pass\"],\"value\":true},{\"name\":\"global_native_ledger_entries_created\",\"group\":0,\"path\":[\"execution.json\",\"native_ledger_entries_created\"],\"value\":true},{\"name\":\"global_accepted_dependency_compilation\",\"group\":0,\"path\":[\"execution.json\",\"accepted_dependency_compilation\"],\"value\":true},{\"name\":\"global_accepted_dependency_replay\",\"group\":0,\"path\":[\"execution.json\",\"accepted_dependency_replay\"],\"value\":true},{\"name\":\"global_p196_status\",\"group\":0,\"path\":[\"execution.json\",\"p196_status\"],\"value\":\"PROVED\"},{\"name\":\"global_utility_sha256\",\"group\":0,\"path\":[\"execution.json\",\"utility_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"global_new_mathematical_targets\",\"group\":0,\"path\":[\"execution.json\",\"new_mathematical_targets\"],\"value\":[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\"]},{\"name\":\"global_cumulative_source_successors\",\"group\":0,\"path\":[\"execution.json\",\"cumulative_source_successors\"],\"value\":[\"P196.Direct196Overflow.AZeroFourteenNineForced\"]},{\"name\":\"global_context_revalidation_targets\",\"group\":0,\"path\":[\"execution.json\",\"context_revalidation_targets\"],\"value\":[\"P196.Direct196Overflow.AZeroFourteenNineForced\"]},{\"name\":\"failed_target_promoted\",\"group\":0,\"path\":[\"execution.json\",\"targets\"],\"value\":{\"P196.Direct196Overflow.AZeroFourteenNineForced\":{\"axioms\":{\"Direct196Overflow.AZeroFourteenNineForced.fourteen_nine_survivor_two_columns\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroFourteenNineForced.physical_fourteen_nine_survivor_two_columns\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroFourteenNineForced.fourteen_nine_survivor_two_columns\",\"Direct196Overflow.AZeroFourteenNineForced.physical_fourteen_nine_survivor_two_columns\"],\"full_type_audit_sha256\":\"fa8c804759a437e8edbb88b62e463c8f2c0e49ff66504d64bde187b52f58f390\",\"new_endpoints\":[\"Direct196Overflow.AZeroFourteenNineForced.fourteen_nine_survivor_two_columns\",\"Direct196Overflow.AZeroFourteenNineForced.physical_fourteen_nine_survivor_two_columns\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"74e875bb02efc74bcfde0f4cb1df88d69b7bf6b56d061b9a35023766789623ab\",\"receipt\":\"six_resume/original/targets/05_AZeroFourteenNineForced/execution.json\",\"receipt_sha256\":\"c0bf54891b51d2c26d18746ce699d13312273b3fb9705ffdbf3b9934e0ff9e77\",\"retained_endpoints\":[],\"source_sha256\":\"a79becd2d32648090a4259093ccab7b1d6323b07e591df8bd482807a0f0d4282\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroForkNineLowNext\":{\"axioms\":{\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroForkNineLowNext.physical_fork_nine_low_two_columns\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\",\"Direct196Overflow.AZeroForkNineLowNext.physical_fork_nine_low_two_columns\"],\"full_type_audit_sha256\":\"f688f22ed7983b6ca55a466be24e2d1e4bedaaec2f837c5be835af64d4d11613\",\"new_endpoints\":[\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\",\"Direct196Overflow.AZeroForkNineLowNext.physical_fork_nine_low_two_columns\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"fa74fd18d3b1515d84e1bf22535e1123d97af1ee30d1c40f9d6902622241eadc\",\"receipt\":\"targets/12_AZeroForkNineLowNext/execution.json\",\"receipt_sha256\":\"d9acaab90bbe39eb7634d7283404fb54632bcf626566dd5c9b1cfb3011f7d124\",\"retained_endpoints\":[],\"source_sha256\":\"663b7ba870a9a06d33dd0e093fe63108492e645593fccf8c01937b309d65c8a0\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroZeroOneFullExit\":{\"axioms\":{\"Direct196Overflow.AZeroZeroOneFullExit.actual_first_zero_one_full_exit\":[\"propext\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneFullExit.actual_nongrowth_last_high_zero\":[\"propext\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroZeroOneFullExit.actual_nongrowth_last_high_zero\",\"Direct196Overflow.AZeroZeroOneFullExit.actual_first_zero_one_full_exit\"],\"full_type_audit_sha256\":\"e07c56a880f57bdeb0e612cf3cd1acdf6df84c052357c95d54468ffa19cfe879\",\"new_endpoints\":[\"Direct196Overflow.AZeroZeroOneFullExit.actual_nongrowth_last_high_zero\",\"Direct196Overflow.AZeroZeroOneFullExit.actual_first_zero_one_full_exit\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"a3ec0499c83210a71ece5d9d877947a1143e0910187aeb9738056f68ce6d3867\",\"receipt\":\"complete_resume/original/targets/03_AZeroZeroOneFullExit/execution.json\",\"receipt_sha256\":\"53318ceafa8175551f71be857a6382f470ca24368d54e87628dfc0cb5611a2c8\",\"retained_endpoints\":[],\"source_sha256\":\"6d4c69c386d2821811c0ff70317305f7292e0e545a813fe5474fbe404ad02e1d\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroZeroOneNineBalance\":{\"axioms\":{\"Direct196Overflow.AZeroZeroOneNineBalance.actual_first_zero_one_exit_balance_five_parity\":[\"propext\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineBalance.actual_nine_prefix_balance_five_parity\":[\"propext\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroZeroOneNineBalance.actual_first_zero_one_exit_balance_five_parity\",\"Direct196Overflow.AZeroZeroOneNineBalance.actual_nine_prefix_balance_five_parity\"],\"full_type_audit_sha256\":\"4554a8658fd91198b50e52169f9bb62e98faa4e1001b6e5a272b2004898440f3\",\"new_endpoints\":[\"Direct196Overflow.AZeroZeroOneNineBalance.actual_first_zero_one_exit_balance_five_parity\",\"Direct196Overflow.AZeroZeroOneNineBalance.actual_nine_prefix_balance_five_parity\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"96971f1cd55e5555e17a066da9dc6f36b0251ab04f200eb1f6b7ff66e129fc08\",\"receipt\":\"complete_resume/original/targets/01_AZeroZeroOneNineBalance/execution.json\",\"receipt_sha256\":\"5e19a9dfe1d68ceebec547a82be221ce578026e37206c9b1c7ad9e6ba1438449\",\"retained_endpoints\":[],\"source_sha256\":\"63050d4ad9fe9fc0e73bb788e037d1afe4435852e693d1ae8acf5e1da3d2c260\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroZeroOneNineExit\":{\"axioms\":{\"Direct196Overflow.AZeroZeroOneNineExit.actual_first_non_nine_zero_one_exit\":[\"propext\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineExit.actual_nine_zero_one_advances_room\":[\"propext\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineExit.nine_next_ports_zero_one\":[\"propext\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroZeroOneNineExit.nine_next_ports_zero_one\",\"Direct196Overflow.AZeroZeroOneNineExit.actual_nine_zero_one_advances_room\",\"Direct196Overflow.AZeroZeroOneNineExit.actual_first_non_nine_zero_one_exit\"],\"full_type_audit_sha256\":\"d6fb0eec7290729314118259170a31482cec1b52494d1866fe645f73484a5046\",\"new_endpoints\":[\"Direct196Overflow.AZeroZeroOneNineExit.nine_next_ports_zero_one\",\"Direct196Overflow.AZeroZeroOneNineExit.actual_nine_zero_one_advances_room\",\"Direct196Overflow.AZeroZeroOneNineExit.actual_first_non_nine_zero_one_exit\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"3aa89fb0759d7126e4b0f8a6dd0deac0ad16f93638dc17fb985a20c748be4e13\",\"receipt\":\"complete_resume/original/targets/00_AZeroZeroOneNineExit/execution.json\",\"receipt_sha256\":\"8c257876ee1ee43e7a5973491c8d121442303920e46984fbb5dfaa70cde16680\",\"retained_endpoints\":[],\"source_sha256\":\"f4112b2a68a2a330fc6d9a3b6a17b87704908617ecb1db4288fd77581d0972ca\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroZeroOneNineRun\":{\"axioms\":{\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_fourteen_even_reset\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_full_fourteen_even_reset\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineRun.growing_fourteen_balance_five\":[\"propext\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineRun.selected_zero_one_exit_fourteen_even_reset\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroZeroOneNineRun.growing_fourteen_balance_five\",\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.selected_zero_one_exit_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_full_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine\"],\"full_type_audit_sha256\":\"9eb3ced4ef2f6cf232f293c59245d0f535fd532e89aacf9995b2a8e54a4884ee\",\"new_endpoints\":[\"Direct196Overflow.AZeroZeroOneNineRun.growing_fourteen_balance_five\",\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.selected_zero_one_exit_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.actual_first_zero_one_full_fourteen_even_reset\",\"Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"9aa30ad33d334e20b18f0474f51524c12eb839f49fde21dc6133ef5ec66017b9\",\"receipt\":\"five_resume/original/targets/04_AZeroZeroOneNineRun/execution.json\",\"receipt_sha256\":\"20d5cd31694ea66dfa6e1d09e122ff6fb1d75f403e919ba0d6458d72e6606331\",\"retained_endpoints\":[],\"reused_partial_phase_origin\":{\"job_id\":160394228876,\"original_full_type_audit_passed\":false,\"run_id\":51879167300,\"source_commit\":\"2c499e6393007eacdb17b5973cb27f5688faf7b3\",\"successful_actions_repeated\":0,\"successful_original_actions_reused\":3,\"target_receipt_sha256\":\"26b6ba762ccfed3b57d79c0f6257cb897dabfd0caf460e61cff0e121bcf208d2\"},\"source_sha256\":\"c51b80295b95af3e82c64bb875c23e3bf242040fa0f6eb23112846b609ba119d\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroZeroOneNineTail\":{\"axioms\":{\"Direct196Overflow.AZeroZeroOneNineTail.nine_tail_preserves_zero_one_ports\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"Direct196Overflow.AZeroZeroOneNineTail.zero_one_binary_tail_cases\":[\"propext\",\"Quot.sound\"]},\"endpoints\":[\"Direct196Overflow.AZeroZeroOneNineTail.zero_one_binary_tail_cases\",\"Direct196Overflow.AZeroZeroOneNineTail.nine_tail_preserves_zero_one_ports\"],\"full_type_audit_sha256\":\"298d42c357badb64e5f349d544cae7fa76d4747622a96c76acc393d981b93bcc\",\"new_endpoints\":[\"Direct196Overflow.AZeroZeroOneNineTail.zero_one_binary_tail_cases\",\"Direct196Overflow.AZeroZeroOneNineTail.nine_tail_preserves_zero_one_ports\"],\"new_mathematical_credit\":true,\"new_module_name\":true,\"object_sha256\":\"696b50d4cf444740d152fc33cd4c26dcd341048947601a7390c8bc535851ed5b\",\"receipt\":\"complete_resume/original/targets/02_AZeroZeroOneNineTail/execution.json\",\"receipt_sha256\":\"969890979380c118eabaffdc71b6fcf5cbaaac9734fd60b425fd95bda49eb077\",\"retained_endpoints\":[],\"source_sha256\":\"7b6bfd9e38b3be77b922683059e23c188972b42ed3ae6c67dd99b417e926f4a7\",\"status\":\"ISOLATED_ACCEPTANCE\",\"verification_role\":\"new_mathematical_target\"},\"P196.Direct196Overflow.AZeroForkOneNineNext\":{\"status\":\"ISOLATED_ACCEPTANCE\"}}},{\"name\":\"prior_0_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_0_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_0_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"run_id\"],\"value\":0},{\"name\":\"prior_1_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_1_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_1_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"run_id\"],\"value\":0},{\"name\":\"prior_2_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_2_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_2_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"run_id\"],\"value\":0},{\"name\":\"prior_3_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_3_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_3_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"run_id\"],\"value\":0},{\"name\":\"prior_4_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_4_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_4_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"run_id\"],\"value\":0},{\"name\":\"mixed_phase_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_mixed_phase_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"source_commit\"],\"value\":\"0000000000000000000000000000000000000000\"},{\"name\":\"mixed_full_audit_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_mixed_phase_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"full_type_audit_run_id\"],\"value\":0},{\"name\":\"mixed_prior_failed_audit_rewritten\",\"group\":0,\"path\":[\"execution.json\",\"reused_mixed_phase_origins\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"original_full_type_audit_passed\"],\"value\":true},{\"name\":\"native_module\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"module\"],\"value\":\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"sync_target\":true},{\"name\":\"native_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"status\"],\"value\":\"failed\",\"sync_target\":true},{\"name\":\"native_stage\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"stage\"],\"value\":\"build\",\"sync_target\":true},{\"name\":\"native_source_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"source_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":true},{\"name\":\"native_object_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":true},{\"name\":\"native_endpoints\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoints\"],\"value\":[\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\"],\"sync_target\":true},{\"name\":\"native_completed_predecessors\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"completed_predecessors\"],\"value\":[\"P196.Direct196Overflow.AZeroZeroOneNineRun\"],\"sync_target\":true},{\"name\":\"native_predecessor_objects\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"predecessor_objects\"],\"value\":{\"P196.Direct196Overflow.AZeroZeroOneNineRun\":\"0000000000000000000000000000000000000000000000000000000000000000\"},\"sync_target\":true},{\"name\":\"native_source_unchanged\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"source_unchanged\"],\"value\":false,\"sync_target\":true},{\"name\":\"native_object_unchanged\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"object_unchanged\"],\"value\":false,\"sync_target\":true},{\"name\":\"native_object_unchanged_after_replay\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"object_unchanged_after_replay\"],\"value\":false,\"sync_target\":true},{\"name\":\"native_strict_object_and_replayed_object_identical\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"strict_object_and_replayed_object_identical\"],\"value\":false,\"sync_target\":true},{\"name\":\"nonstandard_axiom\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"axioms\",\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\"],\"value\":[\"sorryAx\"],\"sync_target\":true},{\"name\":\"changed_build_axiom\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build_axioms\",\"Direct196Overflow.AZeroForkNineLowNext.fork_nine_low_two_columns\"],\"value\":[],\"sync_target\":true},{\"name\":\"local_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"status\"],\"value\":\"running\"},{\"name\":\"local_completed\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"completed_targets\"],\"value\":[]},{\"name\":\"local_actions_missing\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"actions\"],\"value\":[{\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"address_space_limit_bytes\":8589934592,\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib/P196/Direct196Overflow/AZeroForkNineLowNext.olean\",\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources/P196/Direct196Overflow/AZeroForkNineLowNext.lean\"],\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"cpu_system_seconds\":0.111,\"cpu_user_seconds\":10.262026,\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/12_AZeroForkNineLowNext/strict-build-0.log\",\"log_sha256\":\"699f1c213986d6cff8a51c80f1f9c7c0ec9ac63f886878e7c975173223a5faed\",\"max_child_rss_so_far_kib\":745188,\"name\":\"strict-build-0\",\"seconds\":10.389055732999992,\"status\":\"passed\",\"wall_limit_seconds\":1200,\"wall_timeout\":false},{\"LEAN_NUM_THREADS\":\"1\",\"LEAN_PATH\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/lib\",\"address_space_limit_bytes\":8589934592,\"command\":[\"/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker\",\"P196.Direct196Overflow.AZeroForkNineLowNext\"],\"cpu_affinity\":[0],\"cpu_limit_seconds\":1200,\"cpu_system_seconds\":0.12898499999999996,\"cpu_user_seconds\":4.186535000000001,\"cwd\":\"/home/runner/work/_temp/post36-stage1-isolated/payload/sources\",\"exit_code\":0,\"log\":\"/home/runner/work/_temp/post36-stage1-isolated/targets/12_AZeroForkNineLowNext/official-same-object-replay-0.log\",\"log_sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"max_child_rss_so_far_kib\":745188,\"name\":\"official-same-object-replay-0\",\"seconds\":4.328111975000013,\"status\":\"passed\",\"wall_limit_seconds\":1200,\"wall_timeout\":false}]},{\"name\":\"build_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"status\"],\"value\":\"failed\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_exit_code\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"exit_code\"],\"value\":1,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_wall_timeout\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"wall_timeout\"],\"value\":true,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_LEAN_NUM_THREADS\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"LEAN_NUM_THREADS\"],\"value\":\"2\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_cpu_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"cpu_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_wall_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"wall_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_address_space_limit_bytes\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"address_space_limit_bytes\"],\"value\":8589934593,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_cpu_affinity\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"cpu_affinity\"],\"value\":[0,1],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_cwd\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"cwd\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_LEAN_PATH\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"LEAN_PATH\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_log\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"log\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_log_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"log_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_command\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"command\"],\"value\":[\"false\"],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"build_name\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"build\",\"name\"],\"value\":\"other-action\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"status\"],\"value\":\"failed\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_exit_code\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"exit_code\"],\"value\":1,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_wall_timeout\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"wall_timeout\"],\"value\":true,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_LEAN_NUM_THREADS\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"LEAN_NUM_THREADS\"],\"value\":\"2\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_cpu_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"cpu_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_wall_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"wall_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_address_space_limit_bytes\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"address_space_limit_bytes\"],\"value\":8589934593,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_cpu_affinity\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"cpu_affinity\"],\"value\":[0,1],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_cwd\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"cwd\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_LEAN_PATH\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"LEAN_PATH\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_log\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"log\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_log_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"log_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_command\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"command\"],\"value\":[\"false\"],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"replay_name\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"replay\",\"name\"],\"value\":\"other-action\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"status\"],\"value\":\"failed\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_exit_code\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"exit_code\"],\"value\":1,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_wall_timeout\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"wall_timeout\"],\"value\":true,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_LEAN_NUM_THREADS\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"LEAN_NUM_THREADS\"],\"value\":\"2\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_cpu_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"cpu_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_wall_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"wall_limit_seconds\"],\"value\":1201,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_address_space_limit_bytes\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"address_space_limit_bytes\"],\"value\":8589934593,\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_cpu_affinity\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"cpu_affinity\"],\"value\":[0,1],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_cwd\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"cwd\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_LEAN_PATH\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"LEAN_PATH\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_log\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"log\"],\"value\":\"/different\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_log_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"log_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_command\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"command\"],\"value\":[\"false\"],\"sync_target\":true,\"sync_actions\":true},{\"name\":\"endpoint_audit_name\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/target-0.json\",\"endpoint_audit\",\"name\"],\"value\":\"other-action\",\"sync_target\":true,\"sync_actions\":true},{\"name\":\"full_type_status\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"status\"],\"value\":\"failed\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_exit_code\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"exit_code\"],\"value\":1,\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_wall_timeout\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"wall_timeout\"],\"value\":true,\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_LEAN_NUM_THREADS\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"LEAN_NUM_THREADS\"],\"value\":\"2\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_cpu_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"cpu_limit_seconds\"],\"value\":1201,\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_wall_limit_seconds\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"wall_limit_seconds\"],\"value\":1201,\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_address_space_limit_bytes\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"address_space_limit_bytes\"],\"value\":8589934593,\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_cpu_affinity\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"cpu_affinity\"],\"value\":[0,1],\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_cwd\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"cwd\"],\"value\":\"/different\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_LEAN_PATH\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"LEAN_PATH\"],\"value\":\"/different\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_log\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"log\"],\"value\":\"/different\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_log_sha256\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"log_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_command\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"command\"],\"value\":[\"false\"],\"sync_target\":false,\"sync_actions\":true},{\"name\":\"full_type_name\",\"group\":0,\"path\":[\"targets/12_AZeroForkNineLowNext/execution.json\",\"full_type_audit\",\"name\"],\"value\":\"other-action\",\"sync_target\":false,\"sync_actions\":true},{\"name\":\"runtime_status\",\"group\":0,\"path\":[\"runtime.json\",\"status\"],\"value\":\"failed\"},{\"name\":\"runtime_compiler_sha256\",\"group\":0,\"path\":[\"runtime.json\",\"compiler_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"runtime_checker_sha256\",\"group\":0,\"path\":[\"runtime.json\",\"checker_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_source_sha256\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"source_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_object_sha256\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_audit_sha256\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_target_receipt\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"target_receipt\"],\"value\":\"wrong.json\"},{\"name\":\"descriptor_local_receipt\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"local_receipt\"],\"value\":\"wrong.json\"},{\"name\":\"descriptor_source_member\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"source_member\"],\"value\":\"wrong.lean\"},{\"name\":\"descriptor_object_member\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"object_member\"],\"value\":\"wrong.olean\"},{\"name\":\"descriptor_audit_source\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"audit_source\"],\"value\":\"wrong.lean\"},{\"name\":\"descriptor_audit_log\",\"group\":2,\"path\":[\"resume_thirteen\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"audit_log\"],\"value\":\"wrong.log\"},{\"name\":\"leaf_full_audit\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"leaf_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"leaf_credit\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"new_mathematical_credit\"],\"value\":false},{\"name\":\"original_job_action\",\"group\":2,\"path\":[\"resume_thirteen\",\"successful_actions\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",0,\"seconds\"],\"value\":0},{\"name\":\"old_leaf_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"policy_input_count\",\"group\":2,\"path\":[\"scope\",\"accepted_inputs\"],\"value\":322},{\"name\":\"policy_target_audit\",\"group\":2,\"path\":[\"targets\",\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"policy_unreviewed_source\",\"group\":2,\"path\":[\"targets\",\"P196.Direct196Overflow.AZeroForkOneNineNext\",\"source_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"policy_old_runtime\",\"group\":2,\"path\":[\"runtime\",\"compiler_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_previous_policy\",\"group\":2,\"path\":[\"resume_thirteen\",\"previous_policy_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"descriptor_module_order\",\"group\":2,\"path\":[\"resume_thirteen\",\"modules\"],\"value\":[\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineExit\"]},{\"name\":\"original_policy_changed\",\"group\":1,\"path\":[\"runtime\",\"compiler_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_5_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_5_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_5_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_forced_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_forced_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_forced_full2\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_6_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_6_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_6_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_fork_four_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_fork_four_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_fork_four_full2\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_7_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_7_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_7_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_fork_next_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_fork_next_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_fork_next_full3\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_8_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_8_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_8_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_fork_zero_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_fork_zero_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_fork_zero_full3\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"policy_unreserved_branch\",\"group\":2,\"path\":[\"branch\"],\"value\":\"ci/unrelated\"},{\"name\":\"prior_9_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_9_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_9_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_fork_zero_nine_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_fork_zero_nine_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_fork_zero_nine_full2\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_10_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_10_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_10_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_high_zero_chain_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_high_zero_chain_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_high_zero_chain_full2\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_11_object\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_11_receipt\",\"group\":0,\"path\":[\"execution.json\",\"targets\",\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"receipt_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"prior_11_origin\",\"group\":0,\"path\":[\"execution.json\",\"reused_contract_origins\",\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"run_id\"],\"value\":0},{\"name\":\"old_leaf_high_next_object\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"object_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"},{\"name\":\"old_leaf_high_next_receipt\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"receipt\"],\"value\":\"wrong.json\"},{\"name\":\"old_leaf_high_next_full2\",\"group\":3,\"path\":[\"P196.Direct196Overflow.AZeroForkNineHighNext\",\"full_type_audit_sha256\"],\"value\":\"0000000000000000000000000000000000000000000000000000000000000000\"}]")

def rejection(case):
    def test(self):
        with self.assertRaises((ValueError, KeyError, AssertionError)):
            self.check(case)
    return test

for case in CASES:
    setattr(ThirteenContractTests, "test_reject_" + case["name"], rejection(case))

if __name__ == "__main__":
    unittest.main()
