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


# Exact production guards are extracted from the authenticated source. No copied
# predicate is substituted for validate_inputs; the owned locals below have no I/O.
REAL_PUBLISH_COMMIT = C.Collector.publish_commit


def actual_activation_guard(label, **local_values):
    tree = C.ast.parse(SOURCE_RAW.decode("utf-8"), filename=SOURCE)
    collector = next(node for node in tree.body
                     if isinstance(node, C.ast.ClassDef) and node.name == "Collector")
    method = next(node for node in collector.body
                  if isinstance(node, C.ast.FunctionDef) and node.name == "validate_inputs")
    selected = [node for node in method.body
                if isinstance(node, C.ast.Expr) and isinstance(node.value, C.ast.Call)
                and isinstance(node.value.func, C.ast.Name) and node.value.func.id == "require"
                and len(node.value.args) == 2
                and isinstance(node.value.args[1], C.ast.Constant)
                and node.value.args[1].value == label]
    need(len(selected) == 1, "Exact activation guard is missing or ambiguous")
    code = compile(C.ast.Module(body=selected, type_ignores=[]), SOURCE, "exec")
    exec(code, C.__dict__, local_values)


@contextlib.contextmanager
def owned_claim_race(race):
    """Execute the unchanged publication body with owned files and fake Git only."""
    with tempfile.TemporaryDirectory(prefix="p196-owned-claim-race-") as temporary:
        root = Path(temporary).resolve()
        workspace, output = root / "workspace", root / "output"
        workspace.mkdir(mode=0o700)
        output.mkdir(mode=0o700)
        old, new, claim, tree = C.PARENT, "a" * 40, "b" * 40, "c" * 40
        paths = sorted(C.CONTROL_PATHS | {"retained/request-1/intent.json"})
        bodies = {path: ("OWNED_SYNTHETIC_RACE:" + path + "\n").encode() for path in paths}
        for path, body in bodies.items():
            put(workspace / path, body)
        state = {"head": old, "old": old, "new": new, "claim": claim,
                 "calls": [], "checkpoints": [], "original_requests": 0,
                 "parents": {new: old, claim: old}}
        collector = types.SimpleNamespace(
            workspace=workspace, output=output, token="", git_push_attempts=0)

        def fake_git(argv, **options):
            state["calls"].append(list(argv))
            command = argv[0]
            if command == "read-tree":
                need(argv == ["read-tree", old], "Race fixture read-tree changed")
                return b""
            if command == "add":
                need(argv == ["add", "--", "retained/request-1/intent.json"],
                     "Race fixture claim path changed")
                return b""
            if command == "write-tree":
                return (tree + "\n").encode()
            if command == "commit-tree":
                need(argv == ["commit-tree", tree, "-p", old], "Race fixture parent changed")
                return (claim + "\n").encode()
            if command == "cat-file":
                need(argv == ["cat-file", "commit", claim], "Race fixture commit read changed")
                return ("tree " + tree + "\nparent " + old + "\n\nowned claim\n").encode()
            if command == "diff-tree":
                return b"retained/request-1/intent.json\0"
            if command == "ls-tree":
                return b"".join(("100644 blob " + C.identity(bodies[path])["git_blob"]
                                 + "\t" + path).encode() + b"\0" for path in paths)
            if command == "push":
                need(argv == ["push", "--porcelain", "--atomic", "origin",
                              claim + ":refs/heads/" + C.BRANCH],
                     "Race fixture requires the actual nonforce atomic push")
                if race == "update_between_last_check_and_push":
                    state["head"] = new
                C.require(state["head"] == old, "SYNTHETIC_NONFASTFORWARD")
                state["head"] = claim
                return b"owned synthetic push accepted\n"
            raise AssertionError("Unexpected fake Git command: " + command)

        def root_update():
            C.require(state["head"] == old, "SYNTHETIC_ROOT_EXPECTED_HEAD")
            state["head"] = new

        collector.git = fake_git
        collector.remote_head = lambda final=False: state["head"]
        collector.checkpoint = lambda name, value: state["checkpoints"].append((name, value))
        yield collector, state, root_update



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

        # Exercise the exact production authorization predicate with owned data.
        # These synthetic values issue no real Root authority or original call.
        authorization = {
            "authorizer_task": "/root",
            "action": "TRANSFER_SINGLE_SUPPLEMENTAL_TERMINAL_ARCHIVE_DATA_ONLY",
            "original_zip_prior_acquisitions": 1,
            "maximum_original_zip_acquisitions": 2,
            "supplemental_transfer": copy.deepcopy(C.SUPPLEMENTAL_TRANSFER_CONTEXT),
            "current_executor": C.CURRENT_EXECUTOR,
            "current_fence": C.CURRENT_FENCE,
            "reference": "OWNED_SYNTHETIC_SCOPE_NOT_A_GENUINE_GRANT",
        }
        actual_activation_guard("ROOT_AUTHORIZATION", authorization=authorization)
        for field, wrong in (
                ("action", "COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"),
                ("original_zip_prior_acquisitions", 0),
                ("original_zip_prior_acquisitions", True),
                ("maximum_original_zip_acquisitions", 1),
                ("maximum_original_zip_acquisitions", 3),
                ("maximum_original_zip_acquisitions", True),
                ("current_executor", "someone-else"),
                ("current_fence", C.CURRENT_FENCE - 1),
                ("reference", ""), ("supplemental_transfer", None)):
            with self.subTest(supplemental_authorization=field, wrong=wrong):
                changed = copy.deepcopy(authorization)
                changed[field] = wrong
                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):
                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)
        for field, wrong in (
                ("prior_budget_closed", False),
                ("original_ZIP_prior_acquisitions", 0),
                ("original_LOG_prior_acquisitions", 0),
                ("maximum_supplemental_ZIP_acquisitions", 2),
                ("maximum_supplemental_LOG_acquisitions", 1),
                ("cumulative_maximum_original_ZIP_acquisitions", 1),
                ("cumulative_maximum_original_LOG_acquisitions", 0),
                ("reuse_of_prior_authority", True),
                ("reset_of_prior_budget", True),
                ("automatic_retry", True), ("native_acceptance", True),
                ("artifact_id", 1), ("run_id", 1), ("attempt", 2),
                ("closed_prior_intent", None), ("closed_prior_acquisition", None),
                ("original_ZIP_prior_acquisitions", True)):
            with self.subTest(cumulative_scope=field, wrong=wrong):
                changed = copy.deepcopy(authorization)
                changed["supplemental_transfer"][field] = wrong
                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):
                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)
        for field in ("closed_prior_intent", "closed_prior_acquisition"):
            changed = copy.deepcopy(authorization)
            changed["supplemental_transfer"][field]["sha256"] = "0" * 64
            with self.subTest(closed_history=field):
                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):
                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)

        self.assertEqual(C.PARENT, "682d49d01b369983335b0ed353319161e884b9f0")
        branch = "maintenance/subject-migration-evidence-custody-52441574576-18129955145-full-originals-control1"
        head = "a" * 40
        event = {"created": False, "deleted": False, "forced": False,
                 "before": C.PARENT, "after": head, "ref": "refs/heads/" + branch,
                 "repository": {"full_name": C.REPOSITORY}}
        with mock.patch.object(C, "BRANCH", branch):
            actual_activation_guard("EXPECTED_HEAD_UPDATE_CONTEXT",
                                    self=types.SimpleNamespace(head=head), event=event)
            for field, wrong in (
                    ("created", True), ("created", 0), ("deleted", True),
                    ("forced", True), ("before", None), ("before", "d" * 40),
                    ("after", "e" * 40), ("ref", "refs/heads/other"),
                    ("repository", {"full_name": "someone/else"})):
                with self.subTest(update_field=field, wrong=wrong):
                    changed = copy.deepcopy(event)
                    changed[field] = wrong
                    with self.assertRaisesRegex(C.Stop, "^EXPECTED_HEAD_UPDATE_CONTEXT$"):
                        actual_activation_guard("EXPECTED_HEAD_UPDATE_CONTEXT",
                                                self=types.SimpleNamespace(head=head), event=changed)
            missing = copy.deepcopy(event)
            del missing["before"]
            with self.assertRaisesRegex(C.Stop, "^EXPECTED_HEAD_UPDATE_CONTEXT$"):
                actual_activation_guard("EXPECTED_HEAD_UPDATE_CONTEXT",
                                        self=types.SimpleNamespace(head=head), event=missing)
            for wrong_head in ("", "a" * 39, "A" * 40):
                changed = copy.deepcopy(event)
                changed["after"] = wrong_head
                with self.assertRaisesRegex(C.Stop, "^EXPECTED_HEAD_UPDATE_CONTEXT$"):
                    actual_activation_guard("EXPECTED_HEAD_UPDATE_CONTEXT",
                                            self=types.SimpleNamespace(head=wrong_head), event=changed)
            actual_activation_guard("ISOLATED_CONTROL_PARENT", parents=[C.PARENT])
            for parents in ([], ["967017e7d603d287f13bd6fe2b1be6b1aba20c4b"],
                            [C.PARENT, "f" * 40]):
                with self.subTest(parents=parents):
                    with self.assertRaisesRegex(C.Stop, "^ISOLATED_CONTROL_PARENT$"):
                        actual_activation_guard("ISOLATED_CONTROL_PARENT", parents=parents)
            with owned_claim_race("old_claim_wins") as (collector, state, root_update):
                self.assertEqual(REAL_PUBLISH_COMMIT(
                    collector, C.PARENT, "owned claim", claim_only=True), state["claim"])
                with self.assertRaisesRegex(C.Stop, "^SYNTHETIC_ROOT_EXPECTED_HEAD$"):
                    root_update()
                self.assertEqual(state["head"], state["claim"])
                self.assertEqual(state["parents"][state["new"]], C.PARENT)
                self.assertEqual(state["original_requests"], 0)
            with owned_claim_race("update_wins_before_claim") as (collector, state, root_update):
                root_update()
                with self.assertRaisesRegex(C.Stop, "^REMOTE_EXPECTED_HEAD_CHANGED$"):
                    REAL_PUBLISH_COMMIT(collector, C.PARENT, "owned claim", claim_only=True)
                self.assertEqual(collector.git_push_attempts, 0)
                self.assertEqual(state["head"], state["new"])
                self.assertEqual(state["original_requests"], 0)
            with owned_claim_race("update_between_last_check_and_push") as (collector, state, root_update):
                with self.assertRaisesRegex(C.Stop, "^SYNTHETIC_NONFASTFORWARD$"):
                    REAL_PUBLISH_COMMIT(collector, C.PARENT, "owned claim", claim_only=True)
                self.assertEqual(collector.git_push_attempts, 1)
                self.assertEqual(state["head"], state["new"])
                self.assertEqual(state["original_requests"], 0)
        tree = C.ast.parse(SOURCE_RAW.decode("utf-8"), filename=SOURCE)
        main_node = next(node for node in tree.body
                         if isinstance(node, C.ast.FunctionDef) and node.name == "main")
        ordered = {}
        for node in C.ast.walk(main_node):
            if (isinstance(node, C.ast.Call) and isinstance(node.func, C.ast.Attribute)
                    and isinstance(node.func.value, C.ast.Name)
                    and node.func.value.id == "collector"
                    and node.func.attr in {"validate_inputs", "durable_claim",
                                           "fresh_metadata", "download_original"}):
                need(node.func.attr not in ordered, "Acquisition ordering is ambiguous")
                ordered[node.func.attr] = node.lineno
        self.assertEqual(set(ordered),
                         {"validate_inputs", "durable_claim", "fresh_metadata", "download_original"})
        self.assertLess(ordered["validate_inputs"], ordered["durable_claim"])
        self.assertLess(ordered["durable_claim"], ordered["fresh_metadata"])
        self.assertLess(ordered["fresh_metadata"], ordered["download_original"])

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


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SyntheticCustodyTests)
    need(suite.countTestCases() == 22, "Exact synthetic regression count differs")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    complete = (result.wasSuccessful() and result.testsRun == 22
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
