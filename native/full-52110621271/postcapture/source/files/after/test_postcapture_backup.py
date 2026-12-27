#!/usr/bin/env python3
"""Synthetic, no-network DATA-reader boundaries. No production approval is issued."""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import stat
import tempfile
import unittest
from unittest import mock
import warnings
import zipfile

SPEC = importlib.util.spec_from_file_location("postcapture_reader", Path(__file__).with_name("read_postcapture_backup.py"))
R = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(R)


def encoded(value):
    return R.encode(value)


def fixture():
    files = {p: b"{}\n" for p in R.REQUIRED_RECEIPTS}
    capture = encoded({"synthetic": "capture only, no original outcome"})
    inventory = encoded({"synthetic": "inventory only, no original acquisition"})
    files[R.COLLECTOR_PREFIX + "capture-result.json"] = capture
    files[R.BACKUP_PREFIX + "retained/request-1/member-inventory.json"] = inventory
    files[R.BACKUP_PREFIX + "retained/request-1/unselected.bin"] = b"SYNTHETIC-UNSELECTED-BINARY-\x00\xff"
    files[R.COLLECTOR_PREFIX + "git-delivery.json"] = encoded({
        "status": "REMOTE_EXACT_COMMIT_READBACK", "claim_commit": R.ORIGINAL_CLAIM,
        "final_commit": R.ORIGINAL_DATA, "git_push_attempts": 2, "native_acceptance_claimed": False})
    files[R.COLLECTOR_PREFIX + "data-tree-readback.json"] = encoded({
        "commit": R.ORIGINAL_DATA, "parent": R.ORIGINAL_CLAIM,
        "all_complete_local_bytes_match_Git_objects": True})
    files[R.COLLECTOR_PREFIX + "claim-tree-readback.json"] = encoded({
        "commit": R.ORIGINAL_CLAIM, "parent": R.BACKUP_CONTROLLER,
        "all_complete_local_bytes_match_Git_objects": True})
    for name in ("outer-exit.txt", "backup-exit.txt"):
        files[R.STREAM_PREFIX + name] = b"0\n"
    ref = "refs/heads/" + R.ORIGINAL_BRANCH
    command_args = [
        ["git", "push", "--porcelain", "--atomic", "origin", R.ORIGINAL_DATA + ":" + ref],
        ["git", "ls-remote", "--exit-code", "origin", ref]]
    commands = []
    for index, argv in enumerate(command_args):
        record = {"argv": argv, "exit_code": 0, "elapsed_seconds": 0.01}
        for stream in ("stdout", "stderr"):
            suffix = "commands/%03d.%s" % (index, stream)
            data = (R.ORIGINAL_DATA + "\t" + ref + "\n").encode() if index == 1 and stream == "stdout" else b""
            files[R.COLLECTOR_PREFIX + suffix] = data
            record[stream] = {"path": R.PRODUCER_OUTPUT + "/" + suffix, **R.identity(data)}
        commands.append(record)
    files[R.COLLECTOR_PREFIX + "complete-command-ledger.json"] = encoded({"commands": commands})
    rows = []
    for name, data in sorted(files.items()):
        if not name.startswith(R.BACKUP_PREFIX) or name == R.BACKUP_PREFIX + "backup-status.json":
            continue
        relative = name[len(R.BACKUP_PREFIX):]
        label, suffix = relative.split("/", 1)
        roots = {"collector": R.PRODUCER_OUTPUT,
                 "streams": R.PRODUCER_TEMP + "/p196-native-custody-streams",
                 "retained": R.PRODUCER_WORKSPACE + "/retained"}
        rows.append({"original_path": roots[label] + "/" + suffix,
                     "backup_path": R.PRODUCER_BACKUP + "/" + relative, **R.identity(data)})
    files[R.BACKUP_PREFIX + "backup-status.json"] = encoded({
        "status": "COMPLETE_BOUNDED_LOCAL_ORIGINALS_AND_STATUS_COPY",
        "private_originals_not_exported": [], "files": rows, "file_count": len(rows),
        "bytes": sum(x["bytes"] for x in rows), "native_acceptance_claimed": False,
        "http_calls": 0, "git_calls": 0})
    return files, R.identity(capture), R.identity(inventory)


def zip_bytes(files, extra=()):
    stream = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_STORED) as archive:
            for name, data in sorted(files.items()):
                archive.writestr(name, data)
            for name, data in extra:
                archive.writestr(name, data)
    return stream.getvalue()


@contextlib.contextmanager
def fixture_pins(capture, inventory):
    with mock.patch.object(R, "ORIGINAL_CAPTURE_PIN", capture), \
         mock.patch.object(R, "ORIGINAL_INVENTORY_PIN", inventory):
        yield


def census(raw):
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        return R.archive_census(archive, len(raw))


def selected(files):
    return {p: b for p, b in files.items() if R.selected_receipt(p)}


def observed(files):
    return {p: R.identity(b) for p, b in files.items()}


@contextlib.contextmanager
def synthetic_reader(raw):
    with tempfile.TemporaryDirectory(prefix="p196-synthetic-postcapture-") as temporary:
        reader = R.Collector.__new__(R.Collector)
        reader.retained = Path(temporary) / "retained"
        reader.retained.mkdir()
        reader.remaining = lambda final=False: 60.0
        reader.zip_identity = R.identity(raw)
        reader.member_rows = []
        reader.token = ""
        reader.completed_zip_privacy_check = False
        reader.capture_passed = False
        yield reader



def input_fixture():
    return {"input": {
        "evidence_kind": "collector-backup-postcapture",
        "source_candidate": R.BACKUP_CONTROLLER, "source_tree": R.BACKUP_CONTROLLER_TREE,
        "run_id": R.BACKUP_RUN, "attempt": R.BACKUP_ATTEMPT, "job_id": R.BACKUP_JOB,
        "job_name": "collect", "controller": R.BACKUP_CONTROLLER,
        "head_branch": R.ORIGINAL_BRANCH, "run_conclusion": "success", "job_conclusion": "success",
        "expected_steps": [{"name": "SYNTHETIC_NOT_PROVIDER_METADATA", "conclusion": "success"}],
        "artifact": {"id": R.BACKUP_ARTIFACT, "name": R.BACKUP_ARTIFACT_NAME,
            "bytes": R.BACKUP_ARCHIVE_BYTES, "sha256": R.BACKUP_ARCHIVE_SHA256,
            "created_at": "2000-01-01T00:00:00Z"},
        "prior_evidence": [
            {"role": "original-capture", **R.ORIGINAL_CAPTURE_PIN},
            {"role": "original-member-inventory", **R.ORIGINAL_INVENTORY_PIN}],
        "opaque_original_backup": None}}

class PostcaptureBoundaries(unittest.TestCase):
    def test_exact_roles_use_actual_post_backup_exit_location(self):
        self.assertTrue(R.selected_receipt(R.STREAM_PREFIX + "backup-exit.txt"))
        self.assertFalse(R.selected_receipt(R.BACKUP_PREFIX + "streams/backup-exit.txt"))
        self.assertFalse(R.selected_receipt(R.BACKUP_PREFIX + "retained/request-1/original-17954219453.zip"))
        self.assertFalse(R.selected_receipt(R.COLLECTOR_PREFIX + "commands/000.stdout.extra"))

    def test_duplicate_json_keys_reject(self):
        with self.assertRaisesRegex(R.Stop, "JSON_DUPLICATE_KEY"):
            R.strict_object(b'{"status":1,"status":2}')

    def test_nonfinite_json_rejects(self):
        with self.assertRaisesRegex(R.Stop, "JSON_NONFINITE"):
            R.strict_object(b'{"value":NaN}')

    def test_complete_scan_exports_receipts_but_not_unselected_bytes(self):
        files, capture, inventory = fixture()
        raw = zip_bytes(files)
        with fixture_pins(capture, inventory), synthetic_reader(raw) as reader:
            reader.scan_and_retain(raw)
            self.assertTrue(reader.capture_passed)
            result = json.loads((reader.retained / "request-1/selected-validation.json").read_bytes())
            self.assertFalse(result["native_acceptance_claimed"])
            manifest = json.loads((reader.retained / "request-1/member-inventory.json").read_bytes())
            self.assertEqual(manifest["regular_members"], len(files))
            self.assertFalse(manifest["raw_zip_exported_to_Git"])
            self.assertFalse(manifest["nonselected_bodies_exported"])
            bodies = list((reader.retained / "request-1/members").glob("*.body"))
            self.assertEqual(len(bodies), len(selected(files)))
            self.assertTrue(all(b"SYNTHETIC-UNSELECTED-BINARY" not in p.read_bytes() for p in bodies))
            self.assertFalse(list(reader.retained.rglob("*.zip")))

    def test_parent_traversal_rejects(self):
        files, _, _ = fixture()
        with self.assertRaisesRegex(R.Stop, "ZIP_MEMBER_PATH_OR_DUPLICATE"):
            census(zip_bytes(files, [(R.BACKUP_PREFIX + "../escape", b"x")]))

    def test_case_alias_and_duplicate_names_reject(self):
        files, _, _ = fixture()
        first = sorted(files)[0]
        for alias in (first, first.upper()):
            with self.subTest(alias=alias), self.assertRaises(R.Stop):
                census(zip_bytes(files, [(alias, b"x")]))

    def test_file_parent_collision_rejects(self):
        files, _, _ = fixture()
        with self.assertRaisesRegex(R.Stop, "ZIP_FILE_PARENT_COLLISION"):
            census(zip_bytes(files, [(R.BACKUP_PREFIX + "collector", b"x")]))

    def test_symlink_member_rejects(self):
        files, _, _ = fixture()
        info = zipfile.ZipInfo(R.BACKUP_PREFIX + "link")
        info.create_system = 3
        info.external_attr = (stat.S_IFLNK | 0o777) << 16
        with self.assertRaisesRegex(R.Stop, "ZIP_SYMLINK_OR_SPECIAL"):
            census(zip_bytes(files, [(info, b"target")]))

    def test_expanded_budget_rejects_before_member_reads(self):
        files, _, _ = fixture()
        with mock.patch.object(R, "MAX_EXPANDED", 1), self.assertRaisesRegex(R.Stop, "ZIP_EXPANDED_LIMIT"):
            census(zip_bytes(files))

    def test_entry_budget_rejects(self):
        files, _, _ = fixture()
        with mock.patch.object(R, "MAX_ENTRIES", 1), self.assertRaisesRegex(R.Stop, "ZIP_ENTRY_LIMIT"):
            census(zip_bytes(files))

    def test_selected_member_budget_rejects(self):
        files, _, _ = fixture()
        files[R.STREAM_PREFIX + "collector.stdout"] = b"x" * (R.MAX_SELECTED_MEMBER + 1)
        raw = zip_bytes(files)
        with synthetic_reader(raw) as reader, self.assertRaisesRegex(R.Stop, "SELECTED_MEMBER_BOUND"):
            reader.scan_and_retain(raw)

    def test_unselected_crc_is_checked(self):
        files, _, _ = fixture()
        raw = bytearray(zip_bytes(files))
        offset = raw.index(b"SYNTHETIC-UNSELECTED-BINARY-")
        raw[offset] ^= 1
        with synthetic_reader(bytes(raw)) as reader, self.assertRaises((R.Stop, zipfile.BadZipFile)):
            reader.scan_and_retain(bytes(raw))

    def test_selected_private_token_rejects_before_body_export(self):
        files, _, _ = fixture()
        files[R.STREAM_PREFIX + "collector.stdout"] = b"ghp_" + b"a" * 32
        raw = zip_bytes(files)
        with synthetic_reader(raw) as reader, self.assertRaisesRegex(R.Stop, "PRIVATE_URL_OR_TOKEN_DETECTED"):
            reader.scan_and_retain(raw)

    def test_nonzero_original_outer_exit_is_not_acceptance(self):
        files, capture, inventory = fixture()
        files[R.STREAM_PREFIX + "outer-exit.txt"] = b"124\n"
        with fixture_pins(capture, inventory), self.assertRaisesRegex(R.Stop, "ORIGINAL_REAL_HOST_RETURNS"):
            R.validate_receipts(selected(files), observed(files))

    def test_command_stream_whole_identity_required(self):
        files, capture, inventory = fixture()
        files[R.COLLECTOR_PREFIX + "commands/000.stdout"] = b"altered"
        with fixture_pins(capture, inventory), self.assertRaisesRegex(R.Stop, "COMMAND_STREAM_FULL_IDENTITY"):
            R.validate_receipts(selected(files), observed(files))

    def test_postpush_exact_remote_readback_required(self):
        files, capture, inventory = fixture()
        path = R.COLLECTOR_PREFIX + "commands/001.stdout"
        files[path] = b"wrong-ref\n"
        ledger = json.loads(files[R.COLLECTOR_PREFIX + "complete-command-ledger.json"])
        ledger["commands"][1]["stdout"].update(R.identity(files[path]))
        files[R.COLLECTOR_PREFIX + "complete-command-ledger.json"] = encoded(ledger)
        with fixture_pins(capture, inventory), self.assertRaisesRegex(R.Stop, "ORIGINAL_POSTPUSH_REMOTE_READBACK"):
            R.validate_receipts(selected(files), observed(files))

    def test_backup_census_cannot_drop_a_file(self):
        files, capture, inventory = fixture()
        path = R.BACKUP_PREFIX + "backup-status.json"
        backup = json.loads(files[path])
        dropped = backup["files"].pop()
        backup["file_count"] -= 1
        backup["bytes"] -= dropped["bytes"]
        files[path] = encoded(backup)
        with fixture_pins(capture, inventory), self.assertRaisesRegex(R.Stop, "BACKUP_COMPLETE_FILE_CENSUS"):
            R.validate_receipts(selected(files), observed(files))

    def test_disabled_request_stops_before_any_git_operation(self):
        reader = R.Collector.__new__(R.Collector)
        reader.request = {"schema": "p196.collector-backup-postcapture.request.v1", "enabled": False}
        reader.manifest = {}
        reader.git = mock.Mock(side_effect=AssertionError("No Git in disabled synthetic fixture"))
        with self.assertRaisesRegex(R.Stop, "REQUEST_DISABLED_OR_SCHEMA"):
            reader.validate_inputs()
        reader.git.assert_not_called()

    def test_original_producer_artifact_is_ineligible(self):
        request = input_fixture()
        request["input"]["artifact"]["id"] = 17954219453
        with mock.patch.object(R, "OPAQUE_BACKUP", None), \
             mock.patch.object(R, "opaque_backup_contract", return_value={"synthetic": True}), \
             self.assertRaisesRegex(R.Stop, "FIXED_BACKUP_SUBJECT"):
            R.bind_input(request)

    def test_complete_backup_authorization_is_mandatory(self):
        with mock.patch.object(R, "OPAQUE_BACKUP", None), \
             self.assertRaisesRegex(R.Stop, "EXACT_COMPLETE_BACKUP_RETENTION_AUTHORIZATION_REQUIRED"):
            R.bind_input(input_fixture())

    def test_raw_backup_bound_excludes_all_raw_names_and_rejects_other_overflow(self):
        raw_names = (f"original-{R.BACKUP_ARTIFACT}.zip",
                     f"original-{R.BACKUP_ARTIFACT}.zip.prefix",
                     "failed-original-prefix.bin")
        self.assertGreater(R.BACKUP_ARCHIVE_BYTES, R.MAX_MEMBER)
        cases = [(name, R.MAX_MEMBER + 1, 0) for name in raw_names]
        cases += [(name, R.BACKUP_ARCHIVE_BYTES + 1, 1) for name in raw_names]
        cases += [("ordinary.body", R.MAX_MEMBER + 1, 1)]
        for name, size, expected_exit in cases:
            with self.subTest(name=name, size=size), tempfile.TemporaryDirectory(
                    prefix="p196-synthetic-backup-bound-") as temporary:
                base = Path(temporary)
                runner, workspace = base / "runner", base / "workspace"
                runner.mkdir()
                (workspace / "controls").mkdir(parents=True)
                (workspace / R.REQUEST).write_bytes(b"{}\n")
                output = runner / "p196-original-evidence-custody"
                output.mkdir()
                with (output / name).open("wb") as stream:
                    stream.truncate(size)
                environment = {"RUNNER_TEMP": str(runner),
                               "GITHUB_WORKSPACE": str(workspace), "GITHUB_TOKEN": ""}
                with mock.patch.dict(R.os.environ, environment), \
                     mock.patch.object(R, "bind_input", return_value=None), \
                     mock.patch.object(R, "ARTIFACT_ID", R.BACKUP_ARTIFACT), \
                     mock.patch.object(R, "ZIP_BYTES", R.BACKUP_ARCHIVE_BYTES):
                    self.assertEqual(R.backup_only(), expected_exit)
                destination = runner / "p196-native-custody-backup"
                self.assertFalse(any(p.name == name for p in destination.rglob("*")))
                if expected_exit == 0:
                    status = json.loads((destination / "backup-status.json").read_bytes())
                    self.assertEqual(status["status"],
                                     "COMPLETE_SAFE_EXPORT_WITH_PRIVATE_ORIGINALS_WITHHELD")
                    self.assertEqual(status["files"], [])
                    self.assertEqual(status["private_originals_not_exported"][0]["bytes"], size)
                    self.assertEqual(status["private_originals_not_exported"][0]["status"],
                                     "RAW_ARCHIVE_EXCLUDED_FROM_SANITIZED_BACKUP")
                else:
                    failure = json.loads((destination / "backup-failure.json").read_bytes())
                    self.assertEqual(failure["error_code"], "BACKUP_FILE_TYPE_SIZE")



if __name__ == "__main__":
    with mock.patch("urllib.request.OpenerDirector.open", side_effect=AssertionError("SYNTHETIC_NETWORK_FORBIDDEN")), \
         mock.patch("subprocess.Popen", side_effect=AssertionError("SYNTHETIC_SUBPROCESS_FORBIDDEN")):
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(PostcaptureBoundaries)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        print(json.dumps({"schema": "p196.postcapture.synthetic-test-result.v1",
                          "synthetic_only": True, "production_approval": False,
                          "tests_run": result.testsRun, "errors": len(result.errors),
                          "failures": len(result.failures), "network_calls": 0,
                          "native_acceptance": False}, sort_keys=True))
        raise SystemExit(0 if result.wasSuccessful() else 1)
