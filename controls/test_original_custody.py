#!/usr/bin/env python3
"""Synthetic-only custody regressions. No provider request or production approval.

This harness executes only checked collector definitions against owned temporary
fixtures. It never invokes main(), the constructor, Git, HTTP, or native tools.
Modeled request counters in fixture receipts are synthetic input, not observations.
The audit hook is an additional in-process guard, not an operating-system sandbox.
"""
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
import types
import unittest
from unittest import mock
import zipfile

SOURCE = "controls/collect_native_zip.py"
TEST = "controls/test_original_custody.py"
MANIFEST = "controls/source-manifest.json"
FORBIDDEN_ATTEMPTS = []
ROOT = Path(__file__).resolve().parent.parent


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii")
                                    + b"\0" + data).hexdigest()}


def checked(path, descriptor):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and not path.is_symlink()
         and before.st_size <= 2 * 1024**2, "Synthetic harness control is not bounded")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(2 * 1024**2 + 1)
        after = os.fstat(fd)
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
             "Synthetic harness control changed")
        need(pin(data) == descriptor, "Synthetic harness control identity differs")
        return data
    finally:
        os.close(fd)


def forbid_process_or_network(event, arguments):
    if (event.startswith("socket.") or event.startswith("subprocess.")
            or event in {"os.system", "os.exec", "os.posix_spawn",
                         "os.spawn", "os.fork", "os.forkpty"}):
        FORBIDDEN_ATTEMPTS.append(event)
        raise RuntimeError("Synthetic test forbids process and network operations")


need(sys.flags.isolated == 1 and sys.dont_write_bytecode
     and sys.flags.optimize == 0, "Run the exact harness with python3 -I -B")
manifest = json.loads((ROOT / MANIFEST).read_bytes())
need(manifest.get("activation") == "ROOT_BOUND_AFTER_INDEPENDENT_REVIEW",
     "Actual reviewed source manifest required before synthetic tests")
SOURCE_RAW = checked(ROOT / SOURCE, manifest["files"][SOURCE])
checked(ROOT / TEST, manifest["files"][TEST])
sys.addaudithook(forbid_process_or_network)
C = types.ModuleType("p196_synthetic_original_custody")
C.__file__ = str(ROOT / SOURCE)
exec(compile(SOURCE_RAW, str(ROOT / SOURCE), "exec"), C.__dict__)


def fixture_zip(sizes):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as archive:
        for number, size in enumerate(sizes):
            member = zipfile.ZipInfo("synthetic-%02d.txt" % number)
            member.create_system = 3
            member.external_attr = (stat.S_IFREG | 0o644) << 16
            member.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(member, b"A" * size, compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=1)
    return buffer.getvalue()


def fixture_input(raw, enabled=True):
    value = {
        "evidence_kind": "native-full",
        "source_candidate": "1" * 40, "source_tree": "2" * 40,
        "run_id": 11, "attempt": 1, "job_id": 22, "job_name": "synthetic",
        "controller": "3" * 40, "head_branch": "synthetic-only",
        "run_conclusion": "success", "job_conclusion": "success",
        "expected_steps": [{"name": "Synthetic fixture only", "conclusion": "success"}],
        "artifact": {"id": 33, "name": "synthetic-original-33", "bytes": len(raw),
                     "sha256": hashlib.sha256(raw).hexdigest(),
                     "created_at": "2020-01-01T00:00:00Z"},
        "prior_evidence": [{"role": "synthetic_fixture", **pin(b"synthetic")}],
        "opaque_original_backup": None,
    }
    if enabled:
        value["opaque_original_backup"] = {
            "schema": "p196.native-original-zip.same-access-backup-authorization.v1",
            "enabled": True, "repository": C.REPOSITORY,
            "original_run_id": 11, "original_attempt": 1,
            "original_artifact_id": 33, "original_artifact_bytes": len(raw),
            "original_artifact_sha256": hashlib.sha256(raw).hexdigest(),
            "destination_artifact": "p196-opaque-original-11-33",
            "access_classification": "SAME_PUBLIC_REPOSITORY_SIGNED_IN_READ_ACCESS",
            "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
            "git_export_authorized": False, "native_acceptance_authorized": False,
            "original_expires_at": time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() + 15 * 86400)),
            "retention_days": 1,
            "root_authorization_reference": "SYNTHETIC_FIXTURE_NO_PRODUCTION_AUTHORITY",
        }
    return value


def put(path, data, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    path.chmod(mode)


@contextlib.contextmanager
def fixture(raw, enabled=True, prefix=None):
    with tempfile.TemporaryDirectory(prefix="p196-synthetic-custody-test-") as temporary:
        base = Path(temporary).resolve()
        workspace, runner = base / "workspace", base / "runner"
        workspace.mkdir(mode=0o700)
        runner.mkdir(mode=0o700)
        output = runner / "p196-original-evidence-custody"
        retained = workspace / "retained"
        output.mkdir(mode=0o700)
        retained.mkdir(mode=0o700)
        value = fixture_input(raw, enabled)
        request_raw = C.encode({"schema": "SYNTHETIC_FIXTURE_NOT_PRODUCTION",
                                "synthetic_only": True, "input": value})
        manifest_raw = C.encode({"synthetic_only": True})
        put(workspace / C.REQUEST, request_raw)
        put(workspace / C.MANIFEST, manifest_raw)
        put(workspace / C.SOURCE, SOURCE_RAW)
        github_output = runner / "synthetic-github-output.txt"
        put(github_output, b"", 0o600)
        collector = C.Collector.__new__(C.Collector)
        collector.started = time.monotonic()
        collector.work_end = collector.started + 30
        collector.total_end = collector.started + 40
        collector.workspace, collector.output, collector.retained = workspace, output, retained
        collector.raw_path = output / "original-33.zip.prefix"
        stored = raw if prefix is None else prefix
        put(collector.raw_path, stored, 0o600)
        collector.request_raw, collector.manifest_raw = request_raw, manifest_raw
        collector.control_identities = {C.SOURCE: pin(SOURCE_RAW)}
        collector.zip_identity = pin(stored)
        collector.opaque_original_backup = None
        collector.original_zip_gets = collector.delivery_gets = 1
        collector.token = ""
        collector.member_rows = []
        collector.completed_zip_privacy_check = False
        collector.capture_passed = False
        env = {"GITHUB_WORKSPACE": str(workspace), "RUNNER_TEMP": str(runner),
               "GITHUB_OUTPUT": str(github_output), "GITHUB_TOKEN": ""}
        with mock.patch.dict(os.environ, env, clear=False):
            C.bind_input({"input": value})
            yield collector, value, runner, workspace, github_output


def full_capacity_request(collector, value, workspace):
    request = json.loads(collector.request_raw)
    request["input"] = copy.deepcopy(value)
    request["limits"] = {
        "expanded_bytes": C.FULL_EXPANDED, "member_bytes": C.MAX_MEMBER,
        "entries": C.MAX_ENTRIES, "regular_members": C.EXPECTED_REGULAR,
        "work_seconds": C.WORK_SECONDS, "total_seconds": C.TOTAL_SECONDS,
    }
    collector.request_raw = C.encode(request)
    (workspace / C.REQUEST).write_bytes(collector.request_raw)
    C.bind_input(request)
    return request



def frontier_capacity_request(collector, value, workspace):
    """Synthetic metadata only; the real smaller-profile binder remains exercised."""
    request = json.loads(collector.request_raw)
    request["input"] = copy.deepcopy(value)
    request["input"]["evidence_kind"] = C.FRONTIER_KIND
    request["limits"] = {
        "expanded_bytes": C.FRONTIER_EXPANDED, "member_bytes": C.MAX_MEMBER,
        "entries": C.MAX_ENTRIES, "regular_members": C.FRONTIER_REGULAR_MEMBERS,
        "work_seconds": C.WORK_SECONDS, "total_seconds": C.TOTAL_SECONDS,
    }
    collector.request_raw = C.encode(request)
    (workspace / C.REQUEST).write_bytes(collector.request_raw)
    C.bind_input(request)
    return request

class SyntheticCustodyTests(unittest.TestCase):
    def setUp(self):
        self.patches = []
        for name in ("open_once", "git", "remote_head", "publish_commit", "durable_claim"):
            patch = mock.patch.object(
                C.Collector, name,
                side_effect=AssertionError("Synthetic test attempted forbidden " + name))
            self.patches.append(patch)
            patch.start()
            self.addCleanup(patch.stop)

    def tearDown(self):
        self.assertEqual(FORBIDDEN_ATTEMPTS, [])

    def absent_public_raw(self, raw, runner, workspace):
        self.assertFalse((workspace / ".git").exists())
        for root in (workspace / "retained", runner / "p196-native-custody-backup"):
            if root.exists():
                for path in root.rglob("*"):
                    if path.is_file():
                        self.assertNotEqual(path.read_bytes(), raw)
                        self.assertFalse(path.name.endswith((".zip", ".zip.prefix", ".bin")))
        opaque = runner / C.OPAQUE_BACKUP_DIRECTORY
        self.assertFalse(opaque.is_relative_to(workspace))
        self.assertFalse(opaque.is_relative_to(runner / "p196-native-custody-backup"))

    def test_01_disabled_scope_never_stages(self):
        raw = fixture_zip([32])
        with fixture(raw, enabled=False) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            self.assertIsNone(c.opaque_original_backup)
            self.assertFalse((runner / C.OPAQUE_BACKUP_DIRECTORY).exists())
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(C.describe_opaque_backup(), 0)
            self.assertEqual(output.read_text(), "ready=false\n")
            self.absent_public_raw(raw, runner, workspace)

    def test_02_partial_download_is_ineligible(self):
        raw = fixture_zip([32])
        with fixture(raw, prefix=raw[:-1]) as (c, value, runner, workspace, output):
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_COMPLETE_ORIGINAL_REQUIRED"):
                c.stage_complete_original_backup(raw[:-1])
            self.assertFalse((runner / C.OPAQUE_BACKUP_DIRECTORY).exists())
            self.absent_public_raw(raw, runner, workspace)

    def test_03_same_length_digest_mismatch_is_ineligible(self):
        raw = fixture_zip([32])
        wrong = raw[:-1] + bytes([raw[-1] ^ 1])
        with fixture(raw, prefix=wrong) as (c, value, runner, workspace, output):
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_COMPLETE_ORIGINAL_REQUIRED"):
                c.stage_complete_original_backup(wrong)
            self.assertFalse((runner / C.OPAQUE_BACKUP_DIRECTORY).exists())
            self.absent_public_raw(wrong, runner, workspace)

    def test_04_oversized_member_stays_opaque_while_intake_rejects(self):
        raw = fixture_zip([C.MAX_MEMBER + 1])
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            with self.assertRaisesRegex(C.Stop, "^ZIP_MEMBER_BOUND$"):
                c.scan_and_retain(raw)
            self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
            self.assertFalse(c.capture_passed)
            self.assertFalse(c.completed_zip_privacy_check)
            receipt = json.loads((runner / C.OPAQUE_BACKUP_DIRECTORY / "custody.json").read_bytes())
            self.assertEqual(receipt["member_validation_status"], "UNVALIDATED_ORIGINAL_ARCHIVE")
            self.assertIsNone(receipt["actual_artifact_upload"])
            self.assertIs(receipt["native_acceptance_claimed"], False)
            self.absent_public_raw(raw, runner, workspace)

    def test_05_expanded_total_stays_opaque_while_intake_rejects(self):
        raw = fixture_zip([C.MAX_MEMBER] * 5)
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            with self.assertRaisesRegex(C.Stop, "^ZIP_EXPANDED_LIMIT$"):
                c.scan_and_retain(raw)
            self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
            self.assertFalse(c.capture_passed)
            self.absent_public_raw(raw, runner, workspace)

    def test_06_valid_small_archive_preserves_existing_validation(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            c.scan_and_retain(raw)
            self.assertTrue(c.capture_passed)
            self.assertTrue(c.completed_zip_privacy_check)
            self.assertEqual((workspace / "retained/request-1/original-33.zip").read_bytes(), raw)
            self.assertEqual(c.opaque_original_backup["member_validation_status"],
                             "UNVALIDATED_ORIGINAL_ARCHIVE")
            self.assertIsNone(c.opaque_original_backup["actual_artifact_upload"])

    def test_07_destination_scope_is_exact(self):
        value = fixture_input(fixture_zip([32]))
        value["opaque_original_backup"]["destination_artifact"] = "arbitrary-destination"
        with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_BINDING_DESTINATION_ARTIFACT"):
            C.bind_input({"input": value})

    def test_08_exact_repository_original_and_publication_scope(self):
        original = fixture_input(fixture_zip([32]))
        wrong = {"repository": "someone/else", "original_run_id": 12,
                 "original_attempt": 2, "original_artifact_id": 34,
                 "original_artifact_bytes": 1, "original_artifact_sha256": "0" * 64,
                 "git_export_authorized": True, "native_acceptance_authorized": True,
                 "access_classification": "PRIVATE"}
        for key, replacement in wrong.items():
            with self.subTest(field=key):
                value = copy.deepcopy(original)
                value["opaque_original_backup"][key] = replacement
                with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_BINDING_"):
                    C.bind_input({"input": value})

    def test_09_retention_expiry_reserves_job_delay_and_rounding(self):
        value = fixture_input(fixture_zip([32]))
        cap = value["opaque_original_backup"]
        now = 2_000_000_000
        threshold = now + 86400 + C.OPAQUE_BACKUP_EXPIRY_MARGIN
        with mock.patch.object(C.time, "time", return_value=now):
            cap["original_expires_at"] = time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime(threshold - 1))
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_RETENTION_EXCEEDS_ORIGINAL_EXPIRY"):
                C.bind_input({"input": value})
            cap["original_expires_at"] = time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime(threshold))
            C.bind_input({"input": value})
            self.assertEqual(C.OPAQUE_BACKUP["original_expires_at"], cap["original_expires_at"])

    def test_10_disabled_incomplete_and_invalid_retention_reject(self):
        original = fixture_input(fixture_zip([32]))
        for key, replacement in (("enabled", False), ("root_authorization_reference", ""),
                                 ("retention_days", 0), ("retention_days", 91),
                                 ("retention_days", True)):
            with self.subTest(field=key, value=replacement):
                value = copy.deepcopy(original)
                value["opaque_original_backup"][key] = replacement
                with self.assertRaises(C.Stop):
                    C.bind_input({"input": value})
        value = copy.deepcopy(original)
        del value["opaque_original_backup"]["original_expires_at"]
        with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_EXACT_FIELDS"):
            C.bind_input({"input": value})

    def test_11_upload_observer_checks_complete_pending_custody(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            stream = io.StringIO()
            with contextlib.redirect_stdout(stream):
                self.assertEqual(C.describe_opaque_backup(), 0)
            self.assertEqual(output.read_text(),
                             "ready=true\nartifact_name=p196-opaque-original-11-33\nretention_days=1\n")
            self.assertIn("ARTIFACT_UPLOAD_PENDING", stream.getvalue())
            self.assertNotIn(raw.hex(), stream.getvalue())
            self.absent_public_raw(raw, runner, workspace)

    def test_12_upload_observer_rejects_extra_entry_and_wrong_mode(self):
        raw = fixture_zip([32])
        for mutation in ("extra", "mode", "symlink"):
            with self.subTest(mutation=mutation):
                with fixture(raw) as (c, value, runner, workspace, output):
                    c.stage_complete_original_backup(raw)
                    destination = runner / C.OPAQUE_BACKUP_DIRECTORY
                    if mutation == "extra":
                        put(destination / "unexpected.txt", b"synthetic")
                    elif mutation == "mode":
                        (destination / "original.zip").chmod(0o644)
                    else:
                        (destination / "original.zip").unlink()
                        (destination / "original.zip").symlink_to(c.raw_path)
                    with self.assertRaises(C.Stop):
                        C.describe_opaque_backup()
                    self.assertEqual(output.read_bytes(), b"")

    def test_13_unchanged_sanitized_backup_rejects_without_raw_export(self):
        raw = fixture_zip([C.MAX_MEMBER + 1])
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            with self.assertRaisesRegex(C.Stop, "^ZIP_MEMBER_BOUND$"):
                c.scan_and_retain(raw)
            self.assertEqual(C.backup_only(), 1)
            failure = json.loads((runner / "p196-native-custody-backup/backup-failure.json").read_bytes())
            self.assertEqual(failure["error_code"], "BACKUP_ZIP_MEMBER")
            self.assertEqual(failure["status"], "BACKUP_INCOMPLETE_NO_NEW_SOURCE_OR_RUNTIME_ACCEPTANCE")
            self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
            self.absent_public_raw(raw, runner, workspace)

    def test_14_whole_original_reread_is_required_before_copy(self):
        raw = fixture_zip([32])
        wrong = raw[:-1] + bytes([raw[-1] ^ 1])
        with fixture(raw, prefix=wrong) as (c, value, runner, workspace, output):
            c.zip_identity = pin(raw)
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_ORIGINAL_REREAD"):
                c.stage_complete_original_backup(raw)
            self.assertFalse((runner / C.OPAQUE_BACKUP_DIRECTORY).exists())

    def test_15_disabled_scope_rejects_existing_opaque_area(self):
        raw = fixture_zip([32])
        with fixture(raw, enabled=False) as (c, value, runner, workspace, output):
            (runner / C.OPAQUE_BACKUP_DIRECTORY).mkdir(mode=0o700)
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_DISABLED_BUT_PRESENT"):
                C.describe_opaque_backup()
            self.assertEqual(output.read_bytes(), b"")

    def test_16_tampered_staging_receipt_cannot_authorize_upload(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            path = runner / C.OPAQUE_BACKUP_DIRECTORY / "custody.json"
            receipt = json.loads(path.read_bytes())
            receipt["capability"]["destination_artifact"] = "other"
            path.write_bytes(C.encode(receipt))
            with self.assertRaisesRegex(C.Stop, "OPAQUE_BACKUP_RECEIPT_BINDING"):
                C.describe_opaque_backup()
            self.assertEqual(output.read_bytes(), b"")


    def test_17_large_member_exact_limit_retains_crc_bytes_and_safe_backup(self):
        self.assertEqual(C.MAX_MEMBER, 16 * 1024**2)
        self.assertEqual(C.MAX_EXPANDED, 32 * 1024**2)
        raw = fixture_zip([C.MAX_MEMBER])
        self.assertLessEqual(len(raw), C.MAX_ARCHIVE)
        with fixture(raw) as (c, value, runner, workspace, output):
            c.stage_complete_original_backup(raw)
            c.scan_and_retain(raw)
            self.assertTrue(c.capture_passed)
            self.assertTrue(c.completed_zip_privacy_check)
            self.assertEqual(len(c.member_rows), 1)
            row = c.member_rows[0]
            self.assertEqual(row["member_read_status"], "COMPLETE_SIZE_CRC_HASH_READBACK")
            self.assertEqual(row["declared_bytes"], C.MAX_MEMBER)
            self.assertEqual(row["zip_mode"], "100644")
            body = workspace / "retained/request-1/members/000.body"
            expected = b"A" * C.MAX_MEMBER
            self.assertEqual(C.read_regular(body, C.MAX_MEMBER), expected)
            self.assertEqual({key: row["complete_body"][key] for key in pin(expected)},
                             pin(expected))
            with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
                self.assertEqual(row["crc32"], "%08x" % archive.infolist()[0].CRC)
            self.assertEqual(C.backup_only(), 0)
            backup = runner / "p196-native-custody-backup/retained/request-1/members/000.body"
            self.assertEqual(C.read_regular(backup, C.MAX_MEMBER), expected)
            self.assertFalse((workspace / ".git").exists())
            self.assertIsNone(c.opaque_original_backup["actual_artifact_upload"])
            self.assertEqual(c.opaque_original_backup["member_validation_status"],
                             "UNVALIDATED_ORIGINAL_ARCHIVE")

    def test_18_compressed_original_bound_remains_eight_mib(self):
        self.assertEqual(C.MAX_ARCHIVE, 8 * 1024**2)
        value = fixture_input(fixture_zip([32]), enabled=False)
        value["artifact"]["bytes"] = C.MAX_ARCHIVE
        C.bind_input({"input": value})
        self.assertEqual(C.ZIP_BYTES, C.MAX_ARCHIVE)
        value["artifact"]["bytes"] = C.MAX_ARCHIVE + 1
        with self.assertRaisesRegex(C.Stop, "^INPUT_ARTIFACT_BOUND$"):
            C.bind_input({"input": value})


    def test_19_larger_profile_is_exact_explicit_and_resets_to_legacy(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            self.assertEqual(C.ACTIVE_MAX_EXPANDED, 32 * 1024**2)
            self.assertEqual(C.ACTIVE_BACKUP_BYTES, 64 * 1024**2)
            self.assertEqual(C.ACTIVE_MIN_FREE, 256 * 1024**2)
            request = full_capacity_request(c, value, workspace)
            self.assertEqual(C.ACTIVE_MAX_EXPANDED, 64 * 1024**2)
            self.assertEqual(C.ACTIVE_BACKUP_BYTES, 128 * 1024**2)
            self.assertEqual(C.ACTIVE_MIN_FREE, 512 * 1024**2)
            self.assertEqual(C.MAX_ARCHIVE, 8 * 1024**2)
            self.assertEqual(C.MAX_MEMBER, 16 * 1024**2)
            self.assertEqual(C.MAX_ENTRIES, 128)
            self.assertEqual((C.WORK_SECONDS, C.TOTAL_SECONDS), (480, 660))
            C.bind_input({"input": value})
            self.assertEqual(C.ACTIVE_MAX_EXPANDED, C.MAX_EXPANDED)
            self.assertEqual(C.ACTIVE_BACKUP_BYTES, 2 * C.MAX_EXPANDED)
            self.assertEqual(C.ACTIVE_MIN_FREE, C.MIN_FREE)

    def test_20_larger_profile_exact_64mib_retains_every_original_and_backup(self):
        raw = fixture_zip([C.MAX_MEMBER] * 4)
        with fixture(raw) as (c, value, runner, workspace, output):
            full_capacity_request(c, value, workspace)
            c.stage_complete_original_backup(raw)
            c.scan_and_retain(raw)
            self.assertTrue(c.capture_passed)
            self.assertTrue(c.completed_zip_privacy_check)
            self.assertEqual(len(c.member_rows), 4)
            self.assertEqual(sum(row["declared_bytes"] for row in c.member_rows), C.FULL_EXPANDED)
            expected = b"A" * C.MAX_MEMBER
            expected_pin = pin(expected)
            for index, row in enumerate(c.member_rows):
                self.assertEqual({key: row["complete_body"][key] for key in expected_pin}, expected_pin)
                body = workspace / "retained/request-1/members" / ("%03d.body" % index)
                self.assertEqual(C.read_regular(body, C.MAX_MEMBER), expected)
            self.assertEqual((workspace / "retained/request-1/original-33.zip").read_bytes(), raw)
            self.assertEqual(C.backup_only(), 0)
            for index in range(4):
                body = runner / "p196-native-custody-backup/retained/request-1/members" / ("%03d.body" % index)
                self.assertEqual(C.read_regular(body, C.MAX_MEMBER), expected)
            self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
            self.assertIsNone(c.opaque_original_backup["actual_artifact_upload"])
            self.assertFalse((workspace / ".git").exists())

    def test_21_larger_profile_64mib_plus_one_rejects_but_keeps_opaque_original(self):
        raw = fixture_zip([C.MAX_MEMBER] * 4 + [1])
        with fixture(raw) as (c, value, runner, workspace, output):
            full_capacity_request(c, value, workspace)
            c.stage_complete_original_backup(raw)
            with self.assertRaisesRegex(C.Stop, "^ZIP_EXPANDED_LIMIT$"):
                c.scan_and_retain(raw)
            self.assertFalse(c.capture_passed)
            self.assertFalse(c.completed_zip_privacy_check)
            self.assertEqual(C.backup_only(), 1)
            failure = json.loads((runner / "p196-native-custody-backup/backup-failure.json").read_bytes())
            self.assertEqual(failure["error_code"], "BACKUP_ZIP_BOUND")
            self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
            self.absent_public_raw(raw, runner, workspace)

    def test_22_larger_profile_rejects_missing_opaque_and_every_changed_bound(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            request = full_capacity_request(c, value, workspace)
            changes = [
                ("expanded_bytes", C.FULL_EXPANDED - 1),
                ("expanded_bytes", C.FULL_EXPANDED + 1),
                ("member_bytes", C.MAX_MEMBER + 1),
                ("entries", C.MAX_ENTRIES + 1),
                ("regular_members", 1),
                ("work_seconds", C.WORK_SECONDS + 1),
                ("total_seconds", C.TOTAL_SECONDS + 1),
            ]
            for key, wrong in changes:
                with self.subTest(bound=key, wrong=wrong):
                    bad = copy.deepcopy(request)
                    bad["limits"][key] = wrong
                    with self.assertRaisesRegex(C.Stop, "^CAPACITY_PROFILE_EXACT$"):
                        C.bind_input(bad)
            for wrong in ("native-delta", "documentation-language"):
                with self.subTest(kind=wrong):
                    bad = copy.deepcopy(request)
                    bad["input"]["evidence_kind"] = wrong
                    with self.assertRaisesRegex(C.Stop, "^FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL$"):
                        C.bind_input(bad)
            bad = copy.deepcopy(request)
            bad["input"]["opaque_original_backup"] = None
            with self.assertRaisesRegex(C.Stop, "^FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL$"):
                C.bind_input(bad)
            bad = copy.deepcopy(request)
            bad["input"]["opaque_original_backup"]["git_export_authorized"] = True
            with self.assertRaises(C.Stop):
                C.bind_input(bad)
            C.bind_input(request)
            with mock.patch.object(C.zipfile, "ZipFile", side_effect=AssertionError("Must not parse unstaged bytes")):
                with self.assertRaisesRegex(C.Stop, "^FULL_CAPACITY_OPAQUE_NOT_STAGED$"):
                    c.scan_and_retain(raw)
            c.stage_complete_original_backup(raw)
            original = runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip"
            original.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
            with mock.patch.object(C.zipfile, "ZipFile", side_effect=AssertionError("Must not parse changed staged bytes")):
                with self.assertRaisesRegex(C.Stop, "^FULL_CAPACITY_OPAQUE_REREAD$"):
                    c.scan_and_retain(raw)
            self.assertFalse(c.capture_passed)
            self.assertFalse((workspace / ".git").exists())


    def test_23_frontier_profile_exact_binding_opaque_preparse_and_small_summary(self):
        raw = fixture_zip([32])
        with fixture(raw) as (c, value, runner, workspace, output):
            request = frontier_capacity_request(c, value, workspace)
            self.assertEqual(C.ACTIVE_MAX_EXPANDED, 8 * 1024**2)
            self.assertEqual(C.ACTIVE_REGULAR_MEMBERS, 33)
            self.assertEqual(C.ACTIVE_BACKUP_BYTES, 64 * 1024**2)
            self.assertEqual(C.ACTIVE_MIN_FREE, 256 * 1024**2)
            self.assertEqual(C.CURRENT_FENCE, 23)
            self.assertEqual(C.FRONTIER_ASSEMBLY_FENCE, 21)
            self.assertEqual(C.BRANCH,
                             "maintenance/subject-migration-evidence-custody-11-33-frontier-originals-control1")
            for key, wrong in (
                    ("expanded_bytes", C.FRONTIER_EXPANDED + 1),
                    ("expanded_bytes", C.FRONTIER_EXPANDED - 1),
                    ("member_bytes", C.MAX_MEMBER + 1),
                    ("entries", C.MAX_ENTRIES + 1),
                    ("regular_members", 34),
                    ("regular_members", None),
                    ("work_seconds", C.WORK_SECONDS + 1),
                    ("total_seconds", C.TOTAL_SECONDS + 1)):
                with self.subTest(bound=key, wrong=wrong):
                    bad = copy.deepcopy(request)
                    bad["limits"][key] = wrong
                    with self.assertRaisesRegex(C.Stop, "^FRONTIER_PROFILE_EXACT$"):
                        C.bind_input(bad)
            with self.assertRaisesRegex(C.Stop, "^FRONTIER_PROFILE_EXACT$"):
                C.bind_input({"input": request["input"]})
            bad = copy.deepcopy(request)
            bad["input"]["opaque_original_backup"] = None
            with self.assertRaisesRegex(C.Stop, "^FRONTIER_REQUIRES_OPAQUE_ORIGINAL$"):
                C.bind_input(bad)
            C.bind_input(request)
            with mock.patch.object(C.zipfile, "ZipFile",
                                   side_effect=AssertionError("Unstaged frontier ZIP must not be parsed")):
                with self.assertRaisesRegex(C.Stop, "^FULL_CAPACITY_OPAQUE_NOT_STAGED$"):
                    c.scan_and_retain(raw)
            result = {
                "status": "SYNTHETIC_CAPTURE_ONLY", "error_code": None,
                "claim_commit": "1" * 40, "original_zip_identity": pin(raw),
                "original_run": {"id": 11, "attempt": 1, "job": 22},
                "original_zip_request_initiations": 1,
                "delivery_request_initiations": 1,
                "members_completed": [{"declared_bytes": 32}],
            }
            encoded = C.frontier_terminal_summary(result, "2" * 40)
            summary = json.loads(encoded)
            self.assertLessEqual(len(encoded), 8192)
            self.assertEqual(encoded.count(b"\n"), 1)
            self.assertEqual(summary["capture_result"], pin(C.encode(result)))
            self.assertEqual(summary["data_commit"], "2" * 40)
            self.assertEqual(summary["member_count"], 1)
            self.assertEqual(summary["expanded_bytes"], 32)
            self.assertFalse(summary["native_acceptance_claimed"])
            self.assertIsNone(summary["independent_actual_acceptance"])
            self.assertNotIn("members_completed", summary)
            oversized = copy.deepcopy(result)
            oversized["error_code"] = "X" * 8193
            with self.assertRaisesRegex(C.Stop, "^TERMINAL_SUMMARY_BOUND$"):
                C.frontier_terminal_summary(oversized, "2" * 40)
            with self.assertRaisesRegex(C.Stop, "^SUMMARY_COMMIT$"):
                C.frontier_terminal_summary(result, "not-a-commit")
            self.assertEqual(C.PARENT, "e21a7af20d4d9dc9dd2721a12c7fcb6b83fa0439")
            head = "a" * 40
            event = {"created": False, "deleted": False, "forced": False,
                     "before": C.PARENT, "after": head,
                     "ref": "refs/heads/" + C.BRANCH,
                     "repository": {"full_name": C.REPOSITORY}}
            C.require_first_update_event(event, head)
            for key, wrong in (("created", True), ("created", 0),
                               ("deleted", True), ("deleted", 0),
                               ("forced", True), ("forced", 0),
                               ("before", "0" * 40), ("before", "b" * 40),
                               ("after", "b" * 40), ("ref", "refs/heads/other"),
                               ("repository", None),
                               ("repository", {"full_name": "other/repository"})):
                with self.subTest(first_update_field=key, wrong=wrong):
                    bad = copy.deepcopy(event)
                    bad[key] = wrong
                    with self.assertRaisesRegex(C.Stop, "^FIRST_UPDATE_CONTEXT$"):
                        C.require_first_update_event(bad, head)
            for key in event:
                with self.subTest(missing_first_update_field=key):
                    bad = copy.deepcopy(event)
                    del bad[key]
                    with self.assertRaisesRegex(C.Stop, "^FIRST_UPDATE_CONTEXT$"):
                        C.require_first_update_event(bad, head)
            for bad_head in (None, "", "not-a-commit", "A" * 40, C.PARENT):
                with self.subTest(first_update_head=bad_head):
                    with self.assertRaisesRegex(C.Stop, "^FIRST_UPDATE_CONTEXT$"):
                        C.require_first_update_event(event, bad_head)
            for bad_event in (None, [], "not-an-event"):
                with self.subTest(first_update_event=bad_event):
                    with self.assertRaisesRegex(C.Stop, "^FIRST_UPDATE_CONTEXT$"):
                        C.require_first_update_event(bad_event, head)
            workflow_raw = checked(ROOT / C.WORKFLOW, manifest["files"][C.WORKFLOW])
            workflow = workflow_raw.decode("utf-8")
            for predicate in (
                    "github.event_name == 'push'",
                    "github.event.created == false",
                    "github.event.deleted == false",
                    "github.event.forced == false",
                    "github.event.before == '" + C.PARENT + "'",
                    "github.event.after == github.sha",
                    "github.run_attempt == 1",
                    "github.ref == 'refs/heads/maintenance/subject-migration-evidence-custody-52253557313-18033096784-frontier-originals-control1'"):
                self.assertIn(predicate, workflow)
            self.assertNotIn("github.event.created == true", workflow)
            C.bind_input({"input": value})
            self.assertIsNone(C.ACTIVE_REGULAR_MEMBERS)
            self.assertEqual(C.ACTIVE_MAX_EXPANDED, C.MAX_EXPANDED)
            self.assertTrue(C.BRANCH.endswith("-full-originals-control1"))
            self.assertFalse((workspace / ".git").exists())

    def test_24_frontier_actual_crc_full_boundary_and_both_overflows(self):
        cases = [
            ([C.FRONTIER_EXPANDED - 32] + [1] * 32, None, None),
            ([1] * 34, "ZIP_REGULAR_MEMBER_PROFILE_BOUND",
             "BACKUP_ZIP_REGULAR_MEMBER_BOUND"),
            ([C.FRONTIER_EXPANDED + 1], "ZIP_EXPANDED_LIMIT", "BACKUP_ZIP_BOUND"),
        ]
        for sizes, scan_error, backup_error in cases:
            with self.subTest(sizes=sizes, expected_error=scan_error):
                raw = fixture_zip(sizes)
                self.assertLessEqual(len(raw), C.MAX_ARCHIVE)
                with fixture(raw) as (c, value, runner, workspace, output):
                    frontier_capacity_request(c, value, workspace)
                    c.stage_complete_original_backup(raw)
                    self.assertEqual((runner / C.OPAQUE_BACKUP_DIRECTORY / "original.zip").read_bytes(), raw)
                    if scan_error is None:
                        c.scan_and_retain(raw)
                        self.assertTrue(c.capture_passed)
                        self.assertTrue(c.completed_zip_privacy_check)
                        self.assertEqual(len(c.member_rows), 33)
                        self.assertEqual(sum(row["declared_bytes"] for row in c.member_rows),
                                         C.FRONTIER_EXPANDED)
                        self.assertEqual((workspace / "retained/request-1/original-33.zip").read_bytes(), raw)
                        for index, size in enumerate(sizes):
                            body = workspace / ("retained/request-1/members/%03d.body" % index)
                            data = C.read_regular(body, C.MAX_MEMBER)
                            self.assertEqual(data, b"A" * size)
                            self.assertEqual({k: c.member_rows[index]["complete_body"][k] for k in pin(data)},
                                             pin(data))
                        self.assertEqual(C.backup_only(), 0)
                    else:
                        with self.assertRaisesRegex(C.Stop, "^" + scan_error + "$"):
                            c.scan_and_retain(raw)
                        self.assertFalse(c.capture_passed)
                        self.assertFalse(c.completed_zip_privacy_check)
                        self.assertEqual(C.backup_only(), 1)
                        failure = json.loads((runner / "p196-native-custody-backup/backup-failure.json").read_bytes())
                        self.assertEqual(failure["error_code"], backup_error)
                        self.absent_public_raw(raw, runner, workspace)
                    self.assertFalse((workspace / ".git").exists())


    def test_25_derived_zip_parts_exact_roundtrip_bounds_and_prevalidation(self):
        # These owned binary fixtures exercise only derived byte partitioning.
        # The completed-privacy flag below models the separate validated-ZIP
        # prerequisite; this test makes no assertion that these bytes are ZIPs.
        for length in (1, C.ZIP_PART_BYTES, C.ZIP_PART_BYTES + 1, C.MAX_ARCHIVE):
            with self.subTest(decoded_bytes=length):
                raw = (bytes(range(256)) * ((length + 255) // 256))[:length]
                with fixture(raw) as (c, value, runner, workspace, output):
                    with self.assertRaisesRegex(C.Stop, "^ZIP_PARTS_COMPLETE_VALIDATED_ORIGINAL$"):
                        c.retain_zip_parts(raw)
                    original = workspace / "retained/request-1/original-33.zip"
                    put(original, raw)
                    c.completed_zip_privacy_check = True
                    descriptor = c.retain_zip_parts(raw)
                    manifest_path = workspace / descriptor["manifest"]["path"]
                    manifest_raw = C.read_regular(manifest_path, C.MAX_JSON)
                    manifest = json.loads(manifest_raw)
                    self.assertEqual({k: descriptor["manifest"][k] for k in pin(manifest_raw)},
                                     pin(manifest_raw))
                    self.assertEqual(manifest["whole_original"], pin(raw))
                    self.assertEqual(manifest["concatenated_identity"], pin(raw))
                    self.assertEqual(manifest["part_count"],
                                     (length + C.ZIP_PART_BYTES - 1) // C.ZIP_PART_BYTES)
                    self.assertLessEqual(manifest["part_count"], 8)
                    self.assertEqual(manifest["additional_original_requests"], 0)
                    joined = bytearray()
                    for index, part in enumerate(manifest["parts"]):
                        self.assertEqual(part["index"], index)
                        self.assertEqual(part["offset_bytes"], len(joined))
                        encoded = C.read_regular(workspace / part["encoded"]["path"],
                                                 2 * C.ZIP_PART_BYTES)
                        self.assertEqual(encoded.count(b"\n"), 1)
                        self.assertTrue(encoded.endswith(b"\n"))
                        decoded = C.base64.b64decode(encoded[:-1], validate=True)
                        self.assertEqual(C.base64.b64encode(decoded) + b"\n", encoded)
                        self.assertTrue(0 < len(decoded) <= C.ZIP_PART_BYTES)
                        self.assertEqual(part["decoded"], pin(decoded))
                        self.assertEqual({k: part["encoded"][k] for k in pin(encoded)},
                                         pin(encoded))
                        joined.extend(decoded)
                    self.assertEqual(bytes(joined), raw)
                    self.assertEqual(manifest["total_decoded_bytes"], length)
                    self.assertEqual(original.read_bytes(), raw)
                    with self.assertRaisesRegex(C.Stop, "^ZIP_PARTS_RAW_BOUND$"):
                        c.retain_zip_parts(b"")
                    with self.assertRaisesRegex(C.Stop, "^ZIP_PARTS_RAW_BOUND$"):
                        c.retain_zip_parts(b"X" * (C.MAX_ARCHIVE + 1))
                    self.assertFalse((workspace / ".git").exists())


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SyntheticCustodyTests)
    need(suite.countTestCases() == 25, "Exact synthetic regression count differs")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 25
                and not result.skipped and not result.expectedFailures
                and not result.unexpectedSuccesses and not FORBIDDEN_ATTEMPTS)
    print(json.dumps({"schema": "p196.synthetic-custody-regressions.v1",
                      "status": "SYNTHETIC_CHECKS_PASSED" if complete else "SYNTHETIC_CHECKS_FAILED",
                      "tests_run": result.testsRun, "errors": len(result.errors),
                      "failures": len(result.failures), "skips": len(result.skipped),
                      "forbidden_operation_attempts": FORBIDDEN_ATTEMPTS,
                      "original_provider_requests": 0, "git_calls": 0, "native_calls": 0,
                      "production_approval": False, "native_acceptance_claimed": False},
                     sort_keys=True))
    return 0 if complete else 1


if __name__ == "__main__":
    sys.exit(main())
