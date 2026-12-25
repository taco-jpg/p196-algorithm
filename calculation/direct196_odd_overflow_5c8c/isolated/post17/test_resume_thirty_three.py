#!/usr/bin/env python3
"""Rejection fixtures for thirty-three original contracts from twelve preserved attempts."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/post17"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate16_completed_original"
CLOSE = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate15_completed_original"
NEAR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate14_completed_original"
NEWEST = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate12_completed_original"
LATEST = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate11_completed_original"
IMMEDIATE = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate10_completed_original"
PRECEDING = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate9_completed_original"
PRIOR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate8_completed_original"
RECENT = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate6_completed_original"
EARLIER = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate5_completed_original"
OLDER = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate4_completed_original"
EARLIEST = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate3_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_thirty_three.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL / "policy.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_thirty_three"]["files"].items():
            if name.endswith(".json"):
                path = ORIGINAL / name
                data = path.read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.old_policy = cls.records["policy.json"]
        cls.runtime = cls.records["runtime.json"]
        cls.close_records = {}
        for name, pin in cls.policy["resume_thirty"]["files"].items():
            if name.endswith(".json"):
                data = (CLOSE / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.close_records[name] = json.loads(data)
        cls.near_records = {}
        for name, pin in cls.policy["resume_twenty_six"]["files"].items():
            if name.endswith(".json"):
                data = (NEAR / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.near_records[name] = json.loads(data)
        cls.newest_records = {}
        for name, pin in cls.policy["resume_twenty_five"]["files"].items():
            if name.endswith(".json"):
                data = (NEWEST / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.newest_records[name] = json.loads(data)
        cls.latest_records = {}
        for name, pin in cls.policy["resume_twenty_four"]["files"].items():
            if name.endswith(".json"):
                data = (LATEST / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.latest_records[name] = json.loads(data)
        cls.immediate_records = {}
        for name, pin in cls.policy["resume_twenty_three"]["files"].items():
            if name.endswith(".json"):
                data = (IMMEDIATE / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.immediate_records[name] = json.loads(data)
        cls.preceding_records = {}
        for name, pin in cls.policy["resume_twenty_one"]["files"].items():
            if name.endswith(".json"):
                data = (PRECEDING / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.preceding_records[name] = json.loads(data)
        cls.prior_records = {}
        for name, pin in cls.policy["resume_twenty"]["files"].items():
            if name.endswith(".json"):
                data = (PRIOR / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.prior_records[name] = json.loads(data)
        cls.recent_records = {}
        for name, pin in cls.policy["resume_eighteen"]["files"].items():
            if name.endswith(".json"):
                data = (RECENT / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.recent_records[name] = json.loads(data)
        cls.earlier_records = {}
        for name, pin in cls.policy["resume_fourteen"]["files"].items():
            if name.endswith(".json"):
                data = (EARLIER / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.earlier_records[name] = json.loads(data)
        cls.older_records = {}
        for name, pin in cls.policy["resume_five"]["files"].items():
            if name.endswith(".json"):
                data = (OLDER / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.older_records[name] = json.loads(data)
        cls.earliest_records = {}
        for name, pin in cls.policy["resume_completed"]["files"].items():
            if name.endswith(".json"):
                data = (EARLIEST / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.earliest_records[name] = json.loads(data)
        cls.close = resume.load_previous(ROOT, cls.policy)
        cls.near = cls.close.load_previous(ROOT, cls.policy)
        cls.newest = cls.near.load_previous(ROOT, cls.policy)
        cls.latest = cls.newest.load_previous(ROOT, cls.policy)
        cls.immediate = cls.latest.load_previous(ROOT, cls.policy)
        cls.preceding = cls.immediate.load_previous(ROOT, cls.policy)
        cls.previous = cls.preceding.load_previous(ROOT, cls.policy)
        cls.recent = cls.previous.load_previous(ROOT, cls.policy)
        cls.earlier = cls.recent.load_previous(ROOT, cls.policy)
        cls.older = cls.earlier.load_previous(ROOT, cls.policy)
        cls.earliest = cls.older.load_previous(ROOT, cls.policy)

    def check(self, mutate=None):
        records = copy.deepcopy(self.records)
        old_policy = copy.deepcopy(self.old_policy)
        runtime = copy.deepcopy(self.runtime)
        policy = copy.deepcopy(self.policy)
        prior_records = copy.deepcopy(self.prior_records)
        recent_records = copy.deepcopy(self.recent_records)
        earlier_records = copy.deepcopy(self.earlier_records)
        older_records = copy.deepcopy(self.older_records)
        earliest_records = copy.deepcopy(self.earliest_records)
        preceding_records = copy.deepcopy(self.preceding_records)
        immediate_records = copy.deepcopy(self.immediate_records)
        latest_records = copy.deepcopy(self.latest_records)
        newest_records = copy.deepcopy(self.newest_records)
        near_records = copy.deepcopy(self.near_records)
        close_records = copy.deepcopy(self.close_records)
        if mutate:
            mutate(records, old_policy, runtime, policy, prior_records,
                   recent_records, earlier_records, older_records, earliest_records, preceding_records, immediate_records, latest_records, newest_records, near_records, close_records)
        return resume.validate_contracts(records, old_policy, runtime, policy,
            close_records, self.close, near_records, self.near, newest_records, self.newest, latest_records, self.latest, immediate_records, self.immediate, preceding_records, self.preceding, prior_records, self.previous, recent_records, self.recent,
            earlier_records, self.earlier,
            older_records, self.older, earliest_records, self.earliest)

    def test_original_thirty_three_contracts_pass(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 58)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (40, 4))
        self.assertEqual(text | binary, set(self.policy["resume_thirty_three"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_thirty_three"]["original"]
        a = {"id": e["artifact_id"], "name": e["artifact_name"],
             "size_in_bytes": e["artifact_bytes"], "digest": "sha256:" + e["artifact_sha256"],
             "expired": False, "workflow_run": {"id": e["run_id"], "head_sha": e["source_commit"]}}
        r = {"id": e["run_id"], "head_sha": e["source_commit"], "run_attempt": 1,
             "status": "completed", "conclusion": "failure"}
        j = {"id": e["job_id"], "run_id": e["run_id"], "status": "completed", "conclusion": "failure"}
        resume.check_api(a, r, j, e)
        for obj, key, value in ((a,"expired",True),(a,"digest","sha256:"+"0"*64),
                                (r,"run_attempt",2),(r,"conclusion","success"),
                                (j,"id",e["job_id"]+1)):
            changed = copy.deepcopy((a,r,j))
            index = 0 if obj is a else 1 if obj is r else 2
            changed[index][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                resume.check_api(*changed,e)

    def test_exact_transport_size_and_digest(self):
        spec = self.policy["resume_thirty_three"]["transport"]
        resume.check_transport_spec(spec)
        self.assertEqual(spec["artifact_bytes"], resume.TRANSPORT_BYTES)
        self.assertGreater(spec["artifact_bytes"], 0)
        for key, value in (("artifact_bytes", 0),
                           ("artifact_bytes", resume.TRANSPORT_BYTES + 1),
                           ("artifact_sha256", "0"*64)):
            changed = copy.deepcopy(spec)
            changed[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                resume.check_transport_spec(changed)

    def test_unchanged_close_thirty_validator(self):
        leaves = self.close.validate_contracts(self.close_records,
            self.close_records["policy.json"], self.close_records["runtime.json"],
            self.old_policy, self.near_records, self.near,
            self.newest_records, self.newest,
            self.latest_records, self.latest,
            self.immediate_records, self.immediate,
            self.preceding_records, self.preceding, self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(resume.PRIOR_MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 52)

    def test_unchanged_near_twenty_six_validator(self):
        leaves = self.near.validate_contracts(self.near_records,
            self.near_records["policy.json"], self.near_records["runtime.json"],
            self.close_records["policy.json"], self.newest_records, self.newest,
            self.latest_records, self.latest,
            self.immediate_records, self.immediate,
            self.preceding_records, self.preceding, self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.near.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 45)

    def test_unchanged_newest_twenty_five_validator(self):
        leaves = self.newest.validate_contracts(self.newest_records,
            self.newest_records["policy.json"], self.newest_records["runtime.json"],
            self.near_records["policy.json"], self.latest_records, self.latest,
            self.immediate_records, self.immediate,
            self.preceding_records, self.preceding, self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.newest.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 42)

    def test_unchanged_latest_twenty_four_validator(self):
        leaves = self.latest.validate_contracts(self.latest_records,
            self.latest_records["policy.json"], self.latest_records["runtime.json"],
            self.newest_records["policy.json"], self.immediate_records, self.immediate,
            self.preceding_records, self.preceding, self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.latest.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 40)

    def test_unchanged_immediate_twenty_three_validator(self):
        leaves = self.immediate.validate_contracts(self.immediate_records,
            self.immediate_records["policy.json"], self.immediate_records["runtime.json"],
            self.latest_records["policy.json"], self.preceding_records, self.preceding,
            self.prior_records, self.previous, self.recent_records, self.recent,
            self.earlier_records, self.earlier, self.older_records, self.older,
            self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.immediate.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 38)

    def test_unchanged_preceding_twenty_one_validator(self):
        leaves = self.preceding.validate_contracts(self.preceding_records,
            self.preceding_records["policy.json"], self.preceding_records["runtime.json"],
            self.immediate_records["policy.json"], self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.preceding.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 34)

    def test_unchanged_prior_twenty_validator(self):
        leaves = self.previous.validate_contracts(self.prior_records,
            self.prior_records["policy.json"], self.prior_records["runtime.json"],
            self.preceding_records["policy.json"], self.recent_records, self.recent,
            self.earlier_records, self.earlier, self.older_records, self.older,
            self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.previous.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 32)

    def test_unchanged_recent_eighteen_validator(self):
        leaves = self.recent.validate_contracts(self.recent_records,
            self.recent_records["policy.json"], self.recent_records["runtime.json"],
            self.prior_records["policy.json"], self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.recent.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 28)

    def test_unchanged_earlier_fourteen_validator(self):
        leaves = self.earlier.validate_contracts(self.earlier_records,
            self.earlier_records["policy.json"], self.earlier_records["runtime.json"],
            self.recent_records["policy.json"], self.older_records, self.older,
            self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.earlier.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 22)

    def test_unchanged_older_five_validator(self):
        leaves = self.older.validate_contracts(self.older_records,
            self.older_records["policy.json"], self.older_records["runtime.json"],
            self.earlier_records["policy.json"], self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.older.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 11)

    def test_unchanged_earliest_one_validator(self):
        leaves = self.earliest.validate_contracts(self.earliest_records,
            self.earliest_records["policy.json"], self.earliest_records["runtime.json"],
            self.older_records["policy.json"])
        self.assertEqual(list(leaves), list(self.earliest.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 5)

    def test_original_native_origins_retained(self):
        leaves = self.check()
        first_run = self.policy["resume_completed"]["original"]["run_id"]
        second_run = self.policy["resume_five"]["original"]["run_id"]
        third_run = self.policy["resume_fourteen"]["original"]["run_id"]
        fourth_run = self.policy["resume_eighteen"]["original"]["run_id"]
        fifth_run = self.policy["resume_twenty"]["original"]["run_id"]
        sixth_run = self.policy["resume_twenty_one"]["original"]["run_id"]
        seventh_run = self.policy["resume_twenty_three"]["original"]["run_id"]
        eighth_run = self.policy["resume_twenty_four"]["original"]["run_id"]
        ninth_run = self.policy["resume_twenty_five"]["original"]["run_id"]
        tenth_run = self.policy["resume_twenty_six"]["original"]["run_id"]
        eleventh_run = self.policy["resume_thirty"]["original"]["run_id"]
        twelfth_run = self.policy["resume_thirty_three"]["original"]["run_id"]
        self.assertEqual(len({first_run,second_run,third_run,fourth_run,fifth_run,sixth_run,seventh_run,eighth_run,ninth_run,tenth_run,eleventh_run,twelfth_run}),12)
        for name in self.earliest.MODULES:
            self.assertEqual(leaves[name]["original_run"], first_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 11))
        for name in self.older.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], second_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 10))
        for name in self.earlier.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], third_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 9))
        for name in self.recent.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], fourth_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 8))
        for name in self.previous.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], fifth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 7))
        for name in self.preceding.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], sixth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 6))
        for name in self.immediate.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], seventh_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 5))
        for name in self.latest.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], eighth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 4))
        for name in self.newest.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], ninth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 3))
        for name in self.near.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], tenth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 2))
        for name in self.close.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], eleventh_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/"))
        for name in resume.FRESH_ORIGINAL_MODULES:
            self.assertNotIn("original_run", leaves[name])
            self.assertTrue(leaves[name]["receipt"].startswith("targets/"))

    def test_exact_container_rejects_missing_pin_before_open(self):
        files = copy.deepcopy(self.policy["resume_thirty_three"]["files"])
        del files[resume.NESTED_MEMBER]
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, resume.load_packages(ROOT, self.policy))

    def test_exact_container_rejects_changed_size_before_open(self):
        files = copy.deepcopy(self.policy["resume_thirty_three"]["files"])
        files[resume.NESTED_MEMBER]["bytes"] += 1
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, resume.load_packages(ROOT, self.policy))

    def test_exact_container_rejects_changed_digest_before_open(self):
        files = copy.deepcopy(self.policy["resume_thirty_three"]["files"])
        files[resume.NESTED_MEMBER]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, resume.load_packages(ROOT, self.policy))

    def _container_reject(self, extra_entries=(), missing=(), duplicate=False,
                          nested_size=None, nested_data=b"", existing=False,
                          create=True, saved_bad=False, pattern="bounded original member"):
        import io
        import tempfile
        from unittest.mock import patch
        packages = resume.load_packages(ROOT, self.policy)
        files = {resume.NESTED_MEMBER: {"bytes": resume.NESTED_BYTES,
                                      "sha256": resume.NESTED_SHA}}
        entries = [(name, 2, b"{}") for name in packages.META]
        entries.append((resume.NESTED_MEMBER,
                        resume.NESTED_BYTES if nested_size is None else nested_size,
                        nested_data))
        for name, size, data, selected in extra_entries:
            entries.append((name, size, data))
            if selected:
                files[name] = {"bytes": size, "sha256": hashlib.sha256(data).hexdigest()}
        entries = [entry for entry in entries if entry[0] not in missing]
        if duplicate:
            entries.append(entries[0])
        class OriginalArchive:
            def __enter__(self):
                return self
            def __exit__(self, *_args):
                return False
            def infolist(self):
                result = []
                for name, size, _data in entries:
                    info = resume.zipfile.ZipInfo(name)
                    info.file_size = size
                    result.append(info)
                return result
            def getinfo(self, name):
                return next(info for info in self.infolist() if info.filename == name)
            def open(self, name):
                return io.BytesIO(next(data for member, _size, data in entries if member == name))
        with tempfile.TemporaryDirectory() as directory:
            dest = Path(directory)
            if existing or saved_bad:
                (dest / "artifact.original.json").write_bytes(b"occupied")
            error = FileExistsError if existing else ValueError
            with patch.object(resume.zipfile, "ZipFile", return_value=OriginalArchive()):
                if existing:
                    with self.assertRaises(error):
                        resume.unpack_exact_outer_container(dest / "input.zip", dest,
                            files, create, packages)
                else:
                    with self.assertRaisesRegex(error, pattern):
                        resume.unpack_exact_outer_container(dest / "input.zip", dest,
                            files, create, packages)

    def test_exact_container_rejects_declared_archive_size(self):
        self._container_reject(nested_size=resume.NESTED_BYTES-1,
            pattern="exact historical container size")

    def test_exact_container_rejects_original_body_digest(self):
        self._container_reject(nested_data=bytes(resume.NESTED_BYTES),
            pattern="exact original file pin")

    def test_exact_container_rejects_oversized_other_zip(self):
        self._container_reject(extra_entries=(("a.zip", 16*1048576+1, b"", True),))

    def test_exact_container_rejects_oversized_lean_object(self):
        self._container_reject(extra_entries=(("a.olean", 16*1048576+1, b"", True),))

    def test_exact_container_rejects_oversized_text(self):
        self._container_reject(extra_entries=(("a.txt", 1048576+1, b"", True),))

    def test_exact_container_rejects_extra_archive_member(self):
        self._container_reject(extra_entries=(("extra.txt", 0, b"", False),),
            pattern="complete bounded unique package")

    def test_exact_container_rejects_duplicate_archive_member(self):
        self._container_reject(duplicate=True, pattern="complete bounded unique package")

    def test_exact_container_rejects_unsafe_path(self):
        self._container_reject(extra_entries=(("../escape.txt", 0, b"", True),),
            pattern="")

    def test_exact_container_rejects_total_uncompressed_size(self):
        self._container_reject(extra_entries=(("a.bin", 129*1048576, b"", True),),
            pattern="complete bounded unique package")

    def test_exact_container_preserves_existing_destination(self):
        self._container_reject(existing=True)

    def test_exact_container_rejects_changed_saved_bytes(self):
        self._container_reject(create=False, saved_bad=True,
            pattern="saved original bytes unchanged")

def set_value(container, path, value):
    for key in path[:-1]:
        container = container[key]
    container[path[-1]] = value

T = "targets/30_AZeroSevenRetainedContinuation/target-0.json"
L = "targets/30_AZeroSevenRetainedContinuation/execution.json"
N = "P196.Direct196Overflow.AZeroSevenRetainedContinuation"
P = "P196.Direct196Overflow.AZeroSevenRetainedLocalLoop"
PT = "targets/00_AZeroLowGThirdNine/target-0.json"
PL = "targets/00_AZeroLowGThirdNine/execution.json"
PN = "P196.Direct196Overflow.AZeroLowGThirdNine"
T2 = "targets/19_AZeroLowHDoubleNine/target-0.json"
L2 = "targets/19_AZeroLowHDoubleNine/execution.json"
N2 = "P196.Direct196Overflow.AZeroLowHDoubleNine"
T7 = "targets/13_AZeroElevenFourTailActual/target-0.json"
L7 = "targets/13_AZeroElevenFourTailActual/execution.json"
N7 = "P196.Direct196Overflow.AZeroElevenFourTailActual"
MT = "targets/01_AZeroLowGThirdNineRoot/target-0.json"
ML = "targets/01_AZeroLowGThirdNineRoot/execution.json"
MN = "P196.Direct196Overflow.AZeroLowGThirdNineRoot"
MT2 = "targets/04_AZeroLowGUpperSevenActual/target-0.json"
ML2 = "targets/04_AZeroLowGUpperSevenActual/execution.json"
MN2 = "P196.Direct196Overflow.AZeroLowGUpperSevenActual"
MT3 = "targets/02_AZeroLowGThirdNineRootActual/target-0.json"
ML3 = "targets/02_AZeroLowGThirdNineRootActual/execution.json"
MN3 = "P196.Direct196Overflow.AZeroLowGThirdNineRootActual"
MT4 = "targets/03_AZeroLowGUpperSeven/target-0.json"
ML4 = "targets/03_AZeroLowGUpperSeven/execution.json"
MN4 = "P196.Direct196Overflow.AZeroLowGUpperSeven"

CASES = {
    "wrong_original_source": (0,["execution.json","source_commit"],"0"*40),
    "wrong_original_run": (0,["execution.json","run_id"],"1"),
    "concealed_whole_failure": (0,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "wrong_failed_leaf": (0,["execution.json","active_target"],N),
    "missing_completed_contract": (0,["execution.json","completed_targets"],[N]),
    "wrong_dependency_count": (0,["execution.json","accepted_inputs"],5),
    "wrong_history_count": (0,["execution.json","accepted_provenance_counts","original_history_native_ledger"],3),
    "dependency_replay_claim": (0,["execution.json","accepted_dependency_replay"],True),
    "canonical_claim": (0,["execution.json","canonical_full_gate_pass"],True),
    "wrong_compiler": (2,["compiler_sha256"],"0"*64),
    "wrong_checker": (2,["checker_sha256"],"0"*64),
    "changed_old_environment": (1,["runtime","toolchain"],"different"),
    "undeclared_other_source": (3,["targets",N,"source_sha256"],"0"*64),
    "wrong_remaining_source_origin": (1,["targets",P,"source_sha256"],"0"*64),
    "wrong_original_object": (0,[T,"object_sha256"],"0"*64),
    "changed_original_source": (0,[T,"source_unchanged"],False),
    "changed_replayed_object": (0,[T,"strict_object_and_replayed_object_identical"],False),
    "extra_endpoint": (0,[T,"endpoints"],["unreviewed"]),
    "failed_native_build": (0,[T,"build","status"],"failed"),
    "replay_wrong_command": (0,[T,"replay","command"],["false"]),
    "replay_wrong_log": (0,[T,"replay","log_sha256"],"0"*64),
    "wrong_cpu_cap": (0,[T,"replay","cpu_limit_seconds"],1201),
    "wrong_memory_cap": (0,[T,"build","address_space_limit_bytes"],17179869184),
    "wrong_thread_count": (0,[T,"build","LEAN_NUM_THREADS"],"2"),
    "full_audit_timeout": (0,[L,"full_type_audit","wall_timeout"],True),
    "full_audit_missing_strict_flag": (0,[L,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_credit": (0,["execution.json","targets",N,"new_mathematical_credit"],False),
    "wrong_original_policy": (0,["execution.json","policy_sha256"],"0"*64),
    "unexpected_provenance_source": (0,["execution.json","accepted_provenance_counts","original_Global2_official_report"],1),
    "wrong_follower_count": (0,["execution.json","accepted_provenance_counts","original_Follower11_isolated_contract"],1),
    "changed_package_context": (1,["isolated_packages","Follower11","original","source_commit"],"0"*40),
    "wrong_local_carry_count": (0,["execution.json","accepted_provenance_counts","original_Local18_isolated_contract"],2),
    "wrong_suffix_count": (0,["execution.json","accepted_provenance_counts","original_Suffix19_isolated_contract"],4),
    "changed_suffix_package": (1,["suffix_package","validation_policy_sha256"],"0"*64),
}
CASES.update({
    "wrong_reused_prefix": (0,["execution.json","reused_native_modules"],[]),
    "wrong_fresh_originals": (0,["execution.json","fresh_native_modules"],[]),
    "wrong_reused_native_origin": (0,["execution.json","targets",PN,"original_run"],1),
    "concealed_prior_failure": (6,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "prior_full_audit_failed": (8,[PL,"full_type_audit","status"],"failed"),
    "prior_replayed_object_changed": (8,[PT,"strict_object_and_replayed_object_identical"],False),
    "wrong_prior_run": (6,["execution.json","run_id"],"1"),
    "wrong_prior_native_object": (8,[PT,"object_sha256"],"0"*64),
    "wrong_prior_input_count": (6,["execution.json","accepted_inputs"],5),
    "wrong_prior_compiler": (6,["runtime.json","compiler_sha256"],"0"*64),
    "wrong_fresh_pin_origin": (3,["resume_thirty_three","targets",N,"origin"],"prior_two"),
    "wrong_prior_pin_origin": (3,["resume_twenty_one","targets",PN,"origin"],"current_two"),
    "changed_prior_descriptor": (3,["resume_twenty","modules"],[]),
    "wrong_fresh_object_pin": (3,["resume_thirty_three","targets",N,"object_sha256"],"0"*64),
    "wrong_prior_object_pin": (3,["resume_twenty_one","targets",PN,"object_sha256"],"0"*64),
    "prior_full_audit_missing_strict_flag": (8,[PL,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_centre_count": (0,["execution.json","accepted_provenance_counts","original_CentreLoop_isolated_contract"],0),
    "changed_centre_package": (1,["centre_loop_package","validation_policy_sha256"],"0"*64),
    "wrong_second_new_source": (4,[T2,"source_sha256"],"0"*64),
    "wrong_second_new_object": (4,[T2,"object_sha256"],"0"*64),
    "second_new_replay_failed": (4,[T2,"replay","status"],"failed"),
    "second_new_full_audit_failed": (4,[L2,"full_type_audit","status"],"failed"),
    "wrong_second_new_pin": (3,["resume_twenty_one","targets",N2,"object_sha256"],"0"*64),
})
CASES.update({
    "wrong_second_prior_fresh_source": (6,[T7,"source_sha256"],"0"*64),
    "wrong_second_prior_fresh_object": (6,[T7,"object_sha256"],"0"*64),
    "second_prior_fresh_replay_failed": (6,[T7,"replay","status"],"failed"),
    "second_prior_fresh_full_audit_failed": (6,[L7,"full_type_audit","status"],"failed"),
    "wrong_second_prior_fresh_pin": (3,["resume_twenty_one","targets",N7,"object_sha256"],"0"*64),
    "wrong_middle_first_source": (7,[MT,"source_sha256"],"0"*64),
    "wrong_middle_first_object": (7,[MT,"object_sha256"],"0"*64),
    "middle_first_replay_failed": (7,[MT,"replay","status"],"failed"),
    "middle_first_full_audit_failed": (7,[ML,"full_type_audit","status"],"failed"),
    "wrong_middle_second_object": (7,[MT2,"object_sha256"],"0"*64),
    "wrong_middle_third_object": (7,[MT3,"object_sha256"],"0"*64),
    "middle_third_full_audit_failed": (7,[ML3,"full_type_audit","status"],"failed"),
    "wrong_middle_fourth_object": (7,[MT4,"object_sha256"],"0"*64),
    "middle_fourth_full_audit_failed": (7,[ML4,"full_type_audit","status"],"failed"),
    "middle_second_replay_failed": (7,[MT2,"replay","status"],"failed"),
    "middle_second_full_audit_failed": (7,[ML2,"full_type_audit","status"],"failed"),
    "wrong_middle_object_pin": (3,["resume_twenty_one","targets",MN2,"object_sha256"],"0"*64),
    "wrong_middle_origin_pin": (3,["resume_twenty_one","targets",MN,"origin"],"prior_two"),
    "wrong_older_run": (8,["execution.json","run_id"],"1"),
    "wrong_older_compiler": (8,["runtime.json","compiler_sha256"],"0"*64),
    "concealed_older_failure": (8,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "changed_older_descriptor": (3,["resume_five","modules"],[]),
})
AT = "targets/05_AZeroLowGUpperSix/target-0.json"
AL = "targets/05_AZeroLowGUpperSix/execution.json"
AN = "P196.Direct196Overflow.AZeroLowGUpperSix"
CASES.update({
    "wrong_fourteen_origin_source": (6,["execution.json","source_commit"],"0"*40),
    "wrong_fourteen_original_policy": (6,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_first_source": (6,[AT,"source_sha256"],"0"*64),
    "wrong_prior_first_object": (6,[AT,"object_sha256"],"0"*64),
    "prior_first_replay_failed": (6,[AT,"replay","status"],"failed"),
    "prior_first_full_audit_failed": (6,[AL,"full_type_audit","status"],"failed"),
    "wrong_earlier_run": (7,["execution.json","run_id"],"1"),
    "concealed_earlier_failure": (7,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "changed_earlier_descriptor": (3,["resume_fourteen","modules"],[]),
})
BT = "targets/14_AZeroLowGUpperSixCorrelated/target-0.json"
BL = "targets/14_AZeroLowGUpperSixCorrelated/execution.json"
BN = "P196.Direct196Overflow.AZeroLowGUpperSixCorrelated"
BT2 = "targets/15_AZeroLowGUpperSixCorrelatedActual/target-0.json"
BL2 = "targets/15_AZeroLowGUpperSixCorrelatedActual/execution.json"
BN2 = "P196.Direct196Overflow.AZeroLowGUpperSixCorrelatedActual"
CASES.update({
    "wrong_eighteen_origin_source": (5,["execution.json","source_commit"],"0"*40),
    "wrong_eighteen_original_policy": (5,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_eighteen_first_source": (5,[BT,"source_sha256"],"0"*64),
    "wrong_prior_eighteen_first_object": (5,[BT,"object_sha256"],"0"*64),
    "prior_eighteen_first_replay_failed": (5,[BT,"replay","status"],"failed"),
    "prior_eighteen_first_full_audit_failed": (5,[BL,"full_type_audit","status"],"failed"),
    "wrong_prior_eighteen_second_object": (5,[BT2,"object_sha256"],"0"*64),
    "changed_earliest_descriptor": (3,["resume_completed","modules"],[]),
})
RT = "targets/18_AZeroLowHUpperNine/target-0.json"
RL = "targets/18_AZeroLowHUpperNine/execution.json"
RN = "P196.Direct196Overflow.AZeroLowHUpperNine"
CASES.update({
    "wrong_twenty_origin_source": (4,["execution.json","source_commit"],"0"*40),
    "wrong_twenty_original_policy": (4,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_twenty_first_source": (4,[RT,"source_sha256"],"0"*64),
    "wrong_prior_twenty_first_object": (4,[RT,"object_sha256"],"0"*64),
    "prior_twenty_first_replay_failed": (4,[RT,"replay","status"],"failed"),
    "prior_twenty_first_full_audit_failed": (4,[RL,"full_type_audit","status"],"failed"),
    "changed_recent_descriptor": (3,["resume_eighteen","modules"],[]),
    "wrong_twenty_local_receipt": (4,["execution.json","targets",RN,"receipt_sha256"],"0"*64),
    "wrong_twenty_run": (4,["execution.json","run_id"],"1"),
})
ET = "targets/20_AZeroLowHUpperFour/target-0.json"
EL = "targets/20_AZeroLowHUpperFour/execution.json"
EN = "P196.Direct196Overflow.AZeroLowHUpperFour"
REPAIRED = "P196.Direct196Overflow.AZeroSevenRetainedLocalLoop"
CASES.update({
    "wrong_preceding_twenty_one_source": (9,["execution.json","source_commit"],"0"*40),
    "wrong_preceding_twenty_one_policy": (9,["execution.json","policy_sha256"],"0"*64),
    "wrong_preceding_twenty_one_run": (9,["execution.json","run_id"],"1"),
    "wrong_preceding_upper_four_object": (9,[ET,"object_sha256"],"0"*64),
    "preceding_upper_four_replay_failed": (9,[ET,"replay","status"],"failed"),
    "preceding_upper_four_full_audit_failed": (9,[EL,"full_type_audit","status"],"failed"),
    "changed_preceding_descriptor": (3,["resume_twenty_one","modules"],[]),
    "wrong_preceding_object_pin": (3,["resume_thirty_three","targets",EN,"object_sha256"],"0"*64),
    "wrong_declared_repair_original_source": (1,["targets",REPAIRED,"source_sha256"],"0"*64),
    "wrong_declared_repair_selected_source": (3,["targets",REPAIRED,"source_sha256"],"0"*64),
    "wrong_declared_repair_pin": (3,["resume_thirty_three","source_repair","new_sha256"],"0"*64),
    "missing_declared_repair": (3,["resume_thirty_three","source_repair"],{}),
})
CASES.update({
    "wrong_immediate_twenty_three_source": (10,["execution.json","source_commit"],"0"*40),
    "wrong_immediate_twenty_three_policy": (10,["execution.json","policy_sha256"],"0"*64),
    "wrong_immediate_twenty_three_run": (10,["execution.json","run_id"],"1"),
    "changed_immediate_descriptor": (3,["resume_twenty_three","modules"],[]),
    "missing_prior_pending_normalizations": (3,["resume_twenty_four","source_normalizations"],[]),
    "wrong_prior_pending_normalization_pin": (3,["resume_twenty_four","source_normalizations",0,"new_sha256"],"0"*64),
    "unexpected_current_source_overlay": (3,["resume_thirty_three","source_normalizations"],[{}]),
})
for normalization in json.loads((CONTROL / "policy.json").read_bytes())["resume_twenty_four"]["source_normalizations"]:
    module = normalization["module"]
    short = module.rsplit(".",1)[1]
    CASES.update({
        "normalization_"+short+"_original": (11,["policy.json","targets",module,"source_sha256"],"0"*64),
        "normalization_"+short+"_selected": (12,["policy.json","targets",module,"source_sha256"],"0"*64),
    })
CASES.update({
    "wrong_latest_twenty_four_source": (11,["execution.json","source_commit"],"0"*40),
    "wrong_latest_twenty_four_policy": (11,["execution.json","policy_sha256"],"0"*64),
    "wrong_latest_twenty_four_run": (11,["execution.json","run_id"],"1"),
    "changed_latest_descriptor": (3,["resume_twenty_four","modules"],[]),
})
CASES.update({
    "wrong_newest_twenty_five_source": (12,["execution.json","source_commit"],"0"*40),
    "wrong_newest_twenty_five_policy": (12,["execution.json","policy_sha256"],"0"*64),
    "wrong_newest_twenty_five_run": (12,["execution.json","run_id"],"1"),
    "changed_newest_descriptor": (3,["resume_twenty_five","modules"],[]),
})
CASES.update({
    "wrong_near_twenty_six_source": (13,["execution.json","source_commit"],"0"*40),
    "wrong_near_twenty_six_policy": (13,["execution.json","policy_sha256"],"0"*64),
    "wrong_near_twenty_six_run": (13,["execution.json","run_id"],"1"),
    "changed_near_descriptor": (3,["resume_twenty_six","modules"],[]),
})
EXTRA_CURRENT = {}
for index, module in enumerate(resume.FRESH_ORIGINAL_MODULES[1:], start=31):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_CURRENT[target] = (local,module)
    CASES.update({
        "current_"+short+"_source": (0,[target,"source_sha256"],"0"*64),
        "current_"+short+"_object": (0,[target,"object_sha256"],"0"*64),
        "current_"+short+"_replay": (0,[target,"replay","status"],"failed"),
        "current_"+short+"_full_type": (0,[local,"full_type_audit","status"],"failed"),
        "current_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
CASES.update({
    "wrong_close_thirty_source": (14,["execution.json","source_commit"],"0"*40),
    "wrong_close_thirty_policy": (14,["execution.json","policy_sha256"],"0"*64),
    "wrong_close_thirty_run": (14,["execution.json","run_id"],"1"),
    "changed_close_descriptor": (3,["resume_thirty","modules"],[]),
})
EXTRA_CLOSE = {}
for index, module in enumerate(resume.PRIOR_MODULES[26:30], start=26):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_CLOSE[target] = (local,module)
    CASES.update({
        "close_"+short+"_source": (14,[target,"source_sha256"],"0"*64),
        "close_"+short+"_object": (14,[target,"object_sha256"],"0"*64),
        "close_"+short+"_replay": (14,[target,"replay","status"],"failed"),
        "close_"+short+"_full_type": (14,[local,"full_type_audit","status"],"failed"),
        "close_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_NEAR = {}
for index, module in enumerate(resume.PRIOR_MODULES[25:26], start=25):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_NEAR[target] = (local,module)
    CASES.update({
        "near_"+short+"_source": (13,[target,"source_sha256"],"0"*64),
        "near_"+short+"_object": (13,[target,"object_sha256"],"0"*64),
        "near_"+short+"_replay": (13,[target,"replay","status"],"failed"),
        "near_"+short+"_full_type": (13,[local,"full_type_audit","status"],"failed"),
        "near_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_NEWEST = {}
for index, module in enumerate(resume.PRIOR_MODULES[24:25], start=24):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_NEWEST[target] = (local,module)
    CASES.update({
        "newest_"+short+"_source": (12,[target,"source_sha256"],"0"*64),
        "newest_"+short+"_object": (12,[target,"object_sha256"],"0"*64),
        "newest_"+short+"_replay": (12,[target,"replay","status"],"failed"),
        "newest_"+short+"_full_type": (12,[local,"full_type_audit","status"],"failed"),
        "newest_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_LATEST = {}
for index, module in enumerate(resume.PRIOR_MODULES[23:24], start=23):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_LATEST[target] = (local,module)
    CASES.update({
        "latest_"+short+"_source": (11,[target,"source_sha256"],"0"*64),
        "latest_"+short+"_object": (11,[target,"object_sha256"],"0"*64),
        "latest_"+short+"_replay": (11,[target,"replay","status"],"failed"),
        "latest_"+short+"_full_type": (11,[local,"full_type_audit","status"],"failed"),
        "latest_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_IMMEDIATE = {}
for index, module in enumerate(resume.PRIOR_MODULES[21:23], start=21):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_IMMEDIATE[target] = (local,module)
    CASES.update({
        "immediate_"+short+"_source": (10,[target,"source_sha256"],"0"*64),
        "immediate_"+short+"_object": (10,[target,"object_sha256"],"0"*64),
        "immediate_"+short+"_replay": (10,[target,"replay","status"],"failed"),
        "immediate_"+short+"_full_type": (10,[local,"full_type_audit","status"],"failed"),
        "immediate_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_RECENT = {}
for index, module in enumerate(resume.PRIOR_MODULES[16:18], start=16):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_RECENT[target] = (local,module)
    CASES.update({
        "recent_"+short+"_source": (5,[target,"source_sha256"],"0"*64),
        "recent_"+short+"_object": (5,[target,"object_sha256"],"0"*64),
        "recent_"+short+"_replay": (5,[target,"replay","status"],"failed"),
        "recent_"+short+"_full_type": (5,[local,"full_type_audit","status"],"failed"),
        "recent_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
EXTRA_EARLIER = {}
for index, module in enumerate(resume.PRIOR_MODULES[6:13], start=6):
    short = module.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    target, local = prefix+"target-0.json", prefix+"execution.json"
    EXTRA_EARLIER[target] = (local,module)
    CASES.update({
        "earlier_"+short+"_source": (6,[target,"source_sha256"],"0"*64),
        "earlier_"+short+"_object": (6,[target,"object_sha256"],"0"*64),
        "earlier_"+short+"_replay": (6,[target,"replay","status"],"failed"),
        "earlier_"+short+"_full_type": (6,[local,"full_type_audit","status"],"failed"),
        "earlier_"+short+"_object_pin": (3,["resume_thirty_three","targets",module,"object_sha256"],"0"*64),
    })
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy, prior_records,
                   recent_records, earlier_records, older_records, earliest_records, preceding_records, immediate_records, latest_records, newest_records, near_records, close_records):
            set_value((records, old_policy, runtime, policy, prior_records,
                       recent_records, earlier_records, older_records, earliest_records, preceding_records, immediate_records, latest_records, newest_records, near_records, close_records)[which],path,value)
            current = {T:(L,N), **EXTRA_CURRENT}
            close = dict(EXTRA_CLOSE)
            near = dict(EXTRA_NEAR)
            newest = dict(EXTRA_NEWEST)
            latest = dict(EXTRA_LATEST)
            immediate = dict(EXTRA_IMMEDIATE)
            preceding = {ET:(EL,EN)}
            prior = {RT:(RL,RN), T2:(L2,N2)}
            recent = {BT:(BL,BN), BT2:(BL2,BN2), **EXTRA_RECENT}
            earlier = {AT:(AL,AN), T7:(L7,N7), **EXTRA_EARLIER}
            older = {MT:(ML,MN), MT2:(ML2,MN2), MT3:(ML3,MN3), MT4:(ML4,MN4)}
            earliest = {PT:(PL,PN)}
            for index, selected, table in ((0,records,current),(14,close_records,close),
                                           (13,near_records,near),
                                           (12,newest_records,newest),
                                           (11,latest_records,latest),
                                           (10,immediate_records,immediate),
                                           (9,preceding_records,preceding),
                                           (4,prior_records,prior),
                                           (5,recent_records,recent),(6,earlier_records,earlier),
                                           (7,older_records,older),(8,earliest_records,earliest)):
                if which == index and path[0] in table:
                    local, module = table[path[0]]
                    native = selected[path[0]]
                    selected[local]["targets"][module] = copy.deepcopy(native)
                    selected[local]["actions"] = [
                        copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
        with self.assertRaises(ValueError):
            self.check(mutate)
    return test
for label, case in CASES.items():
    setattr(CompleteContractTests,"test_reject_"+label,make_test(*case))

if __name__ == "__main__":
    unittest.main()
