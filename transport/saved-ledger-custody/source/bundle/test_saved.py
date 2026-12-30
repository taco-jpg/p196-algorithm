"""Fourteen owned saved-artifact custody cases. No real network, Git process or producer execution."""
import copy
from contextlib import contextmanager
import datetime as dt
import gzip
import io
import json
from pathlib import Path
import tempfile
import types
import unittest
from unittest import mock
import zipfile

M = None
TOKEN = "owned-synthetic-job-token-123456789"

def authority():
    return {"enabled": True, "scope": "one-saved-artifact-and-fresh-recovery-custody",
            "nonce": "d" * 40, "issued_at": "2026-12-30T18:00:00Z", "expires_at": "2026-12-30T21:00:00Z",
            "activation_limit": 1, "owner_agent_id": 1,
            "ownership": {"agent_id": 1, "fences": {"assembly": 1, "transport": 1, "organization": 1},
                          "receipt": M.pin(b"owned synthetic ownership\n")},
            "main_before": {"commit": "a" * 40, "tree": "b" * 40},
            "publication_base": {"ref": "refs/heads/organization/physical-reorganization-validation",
                                 "commit": "e" * 40, "tree": "f" * 40},
            "custody_ref": M.PREFIX + "d" * 40, "custody_expected_old": None, "custody_push_limit": 1,
            "saved_artifact_requests": 1, "original_producer_artifact_requests": 0,
            "original_log_requests": 0, "native_commands": 0, "main_updates": 0,
            "validation_ref_updates": 0, "existing_ref_rewrites": 0}

def context():
    value = {"schema": M.SCHEMA + ".Root-controls", "status": "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW",
             "configuration": M.CONFIG_PIN, "saved_target": copy.deepcopy(M.CONFIG["saved_target"]),
             "consumed_original": copy.deepcopy(M.CONFIG["consumed_original"]),
             "authority": authority(), "candidate": None, "canonical_gate_acceptance": None,
             "native_acceptance": None}
    for role in ("source", "Root_source_adoption", "Root_input_admission", "independent_review"):
        value[role] = M.pin(("owned synthetic " + role + "\n").encode("ascii"))
    env = {"GITHUB_REPOSITORY": M.CONFIG["repository"], "GITHUB_REPOSITORY_ID": str(M.CONFIG["repository_id"]),
           "GITHUB_ACTOR_ID": str(M.CONFIG["actor_id"]), "GITHUB_RUN_ATTEMPT": "1",
           "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main", "GITHUB_SHA": "c" * 40,
           "GITHUB_WORKFLOW_SHA": "c" * 40, "GITHUB_RUN_ID": "999999",
           "GITHUB_WORKFLOW_REF": M.CONFIG["repository"] + "/" + M.CONFIG["workflow_path"] + "@refs/heads/main"}
    event = {"ref": "refs/heads/main", "before": "a" * 40, "after": "c" * 40,
             "created": False, "deleted": False, "forced": False, "head_commit": {"id": "c" * 40},
             "repository": {"id": M.CONFIG["repository_id"], "full_name": M.CONFIG["repository"]},
             "sender": {"id": M.CONFIG["actor_id"]}}
    return value, env, event, M.utc("2026-12-30T19:00:00Z")

def make_zip(files):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_STORED) as out:
        for path, raw in files.items():
            out.writestr(path, raw)
    return stream.getvalue()

@contextmanager
def outer_fixture(extra=None, omit=None):
    with tempfile.TemporaryDirectory(prefix="owned-saved-custody-") as temporary:
        root = Path(temporary)
        here, original, history = root / "wire", root / "original", root / "history"
        for p in (here, original, history):
            p.mkdir()
        nested = make_zip({"owned.txt": b"owned original only\n"})
        manifest, receipt = copy.deepcopy(M.FAILED_MANIFEST), copy.deepcopy(M.FAILED_RECEIPT)
        manifest["archive_identity"] = M.pin(nested)
        manifest_raw, receipt_raw = M.encoded(manifest), M.encoded(receipt)
        (here / "failed-manifest.json").write_bytes(manifest_raw)
        (here / "failed-receipt.json").write_bytes(receipt_raw)
        files = {M.OUTER_PREFIX + "original.zip": nested,
                 M.OUTER_PREFIX + "manifest.json": manifest_raw,
                 M.OUTER_PREFIX + "receipt.json": receipt_raw,
                 "p196-evidence-transfer-52817457326-1/relay.py": b"owned inert code\n"}
        files.update(extra or {})
        if omit is not None:
            files.pop(omit)
        raw = make_zip(files); path = root / "saved.zip"; path.write_bytes(raw)
        config = copy.deepcopy(M.CONFIG)
        config["failed_manifest"], config["failed_receipt"] = M.pin(manifest_raw), M.pin(receipt_raw)
        with mock.patch.object(M, "HERE", here), mock.patch.object(M, "CONFIG", config), \
             mock.patch.object(M, "FAILED_MANIFEST", manifest), mock.patch.object(M, "FAILED_RECEIPT", receipt):
            M.outer_profile()
            with mock.patch.object(M.O, "TARGET", dict(M.O.TARGET, archive={"bytes": len(raw), "sha256": M.pin(raw)["sha256"]})):
                yield root, path, original, history, files, raw

def phase_fixture(root, name="25-isolated-baseline", passed=False):
    prefix = "p196-ledger-integration-evidence/phases/"
    stdout, stderr = b"owned stdout\n", b"owned baseline absent\n"
    result = {"label": name, "exit_code": 0 if passed else 128, "failure": None if passed else "EXIT_CODE",
              "spawn_outcome": "PROCESS_RETURNED", "stream_complete": True, "overflow": False,
              "cleanup": {"complete": True, "survivors": [], "errors": []},
              "status": "PASS" if passed else "FAILED",
              "streams": {kind: {"path": "/owned/phases/" + name + "." + kind, "identity": M.pin(raw)}
                          for kind, raw in (("stdout", stdout), ("stderr", stderr))}}
    rows = {}
    for kind, raw in (("stdout", stdout), ("stderr", stderr), ("result.json", M.encoded(result))):
        path = prefix + name + "." + kind
        (root / ("report-%03d.bin" % M.REPORTS.index(path))).write_bytes(raw)
        rows[path] = {"path": path, "identity": M.pin(raw)}
    return rows, result

class SavedCustodyTests(unittest.TestCase):
    def test_01_exact_saved_target_and_failed_original_are_separate(self):
        control, env, event, now = context()
        accepted = M.selection_scope(control, env, event, now)
        self.assertEqual(accepted["run_id"], 999999)
        self.assertNotEqual(control["saved_target"]["artifact_id"], control["consumed_original"]["artifact_id"])
        self.assertIsNone(control["candidate"])

    def test_02_changed_target_and_consumed_original_requests_refuse(self):
        control, env, event, now = context()
        control["saved_target"]["artifact_id"] = control["consumed_original"]["artifact_id"]
        with self.assertRaisesRegex(M.G.Refusal, "EXACT_CONTROL"):
            M.selection_scope(control, env, event, now)
        a = authority(); a["original_producer_artifact_requests"] = 1
        with self.assertRaisesRegex(M.G.Refusal, "EXACT_RECOVERY_ONLY_AUTHORITY"):
            M.fresh_scope(a, now)

    def test_03_expiry_attempt_and_existing_ref_cannot_be_reset(self):
        control, env, event, now = context()
        env["GITHUB_RUN_ATTEMPT"] = "2"
        with self.assertRaisesRegex(M.G.Refusal, "EXACT_EVENT_ENVIRONMENT"):
            M.selection_scope(control, env, event, now)
        with self.assertRaisesRegex(M.G.Refusal, "CURRENT_AUTHORITY_WINDOW"):
            M.fresh_scope(authority(), M.utc("2026-12-31T19:00:00Z"))
        a = authority(); a["custody_expected_old"] = "a" * 40
        with self.assertRaisesRegex(M.G.Refusal, "CREATION_ONLY_CUSTODY_REF"):
            M.fresh_scope(a, now)

    def test_04_only_new_saved_endpoint_and_one_delivery_with_no_auth_leak(self):
        M.outer_profile()
        class Response:
            code = 200
            headers = {}
            def close(self):
                pass
        class Network:
            def __init__(self):
                self.requests = []
            def open(self, request, timeout):
                self.requests.append(request)
                return Response()
        with tempfile.TemporaryDirectory() as folder:
            net = Network()
            relay = M.O.Relay(TOKEN, {}, Path(folder), opener=net)
            with self.assertRaisesRegex(M.O.Stop, "REQUEST_SCOPE"):
                relay.once("GET", M.R.ZIP_URL, "archive_gets")
            relay.once("GET", M.O.ZIP_URL, "archive_gets")
            with self.assertRaisesRegex(M.O.Stop, "REQUEST_COUNT"):
                relay.once("GET", M.O.ZIP_URL, "archive_gets")
            signed = "https://productionresultssa0.blob.core.windows.net/owned/one?sig=owned"
            relay.once("GET", signed, "signed_delivery_gets")
            self.assertFalse(any(k.lower() == "authorization" for k, v in net.requests[-1].header_items()))
            with self.assertRaisesRegex(M.O.Stop, "REQUEST_COUNT"):
                relay.once("POST", M.O.BLOB_URL, "blob_posts", b"{}")
            self.assertEqual(relay.counts["blob_posts"], 0)

    def test_05_complete_outer_inventory_and_exact_nested_bytes(self):
        with outer_fixture() as (root, path, original, history, files, raw):
            value = M.inspect_saved(path, original, history, lambda: True)
            self.assertTrue(value["complete"])
            self.assertEqual(len(value["members"]), len(files))
            self.assertTrue(all(row["complete_CRC_checked"] for row in value["members"]))
            self.assertEqual((original / "original.zip").read_bytes(), files[M.OUTER_PREFIX + "original.zip"])

    def test_06_outer_traversal_and_missing_original_refuse(self):
        with outer_fixture(extra={"p196-ledger-recovery-output/../escape": b"x"}) as (_, path, original, history, _, _):
            with self.assertRaisesRegex(M.O.Stop, "ZIP_MEMBER_ROOT_OR_TRAVERSAL"):
                M.inspect_saved(path, original, history, lambda: True)
        with outer_fixture(omit=M.OUTER_PREFIX + "original.zip") as (_, path, original, history, _, _):
            with self.assertRaisesRegex(M.G.Refusal, "SAVED_REQUIRED_ORIGINAL_AND_TERMINALS"):
                M.inspect_saved(path, original, history, lambda: True)

    def test_07_streamed_member_hash_CRC_and_exact_size_reject_changes(self):
        raw = make_zip({"owned.txt": b"owned original\n"})
        with zipfile.ZipFile(io.BytesIO(raw), "r") as z:
            p = M.stream_member(z, z.getinfo("owned.txt"), None, M.pin(b"owned original\n"), lambda: True)
            self.assertEqual(p, M.pin(b"owned original\n"))
        with zipfile.ZipFile(io.BytesIO(raw), "r") as z:
            with self.assertRaisesRegex(M.G.Refusal, "COMPLETE_MEMBER_IDENTITY"):
                M.stream_member(z, z.getinfo("owned.txt"), None, M.pin(b"changed\n"), lambda: True)
        damaged = bytearray(raw); pos = raw.index(b"owned original"); damaged[pos] ^= 1
        with zipfile.ZipFile(io.BytesIO(damaged), "r") as z:
            with self.assertRaises(zipfile.BadZipFile):
                M.stream_member(z, z.getinfo("owned.txt"), None, None, lambda: True)

    def test_08_prior_unknown_POST_and_no_candidate_are_literal(self):
        result = M.prior_failure_scope(copy.deepcopy(M.FAILED_MANIFEST), copy.deepcopy(M.FAILED_RECEIPT))
        self.assertEqual(result["outputs"], M.CONFIG["output_pins"])
        for field, value in (("candidate", {"commit": "a" * 40}), ("complete", True)):
            bad = copy.deepcopy(M.FAILED_MANIFEST); bad[field] = value
            with self.assertRaises(M.G.Refusal):
                M.prior_failure_scope(bad, M.FAILED_RECEIPT)
        bad = copy.deepcopy(M.FAILED_MANIFEST); bad["publication"][-1]["acknowledged"] = True
        with self.assertRaisesRegex(M.G.Refusal, "UNKNOWN_POST_REMAINS_UNKNOWN"):
            M.prior_failure_scope(bad, M.FAILED_RECEIPT)

    def test_09_original_success_and_failed_baseline_have_whole_streams(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder); rows, result = phase_fixture(root)
            value = M.phase_join("25-isolated-baseline", root, rows, False)
            self.assertEqual(value["exit_code"], 128)
            success_rows, success = phase_fixture(root, "22-post14d-integration", True)
            accepted = M.phase_join("22-post14d-integration", root, success_rows, True)
            self.assertEqual(accepted["status"], "PASS")
            self.assertEqual(accepted["exit_code"], 0)
            self.assertEqual(M.R.LIMITS["report_bytes"], 1572864)
            with self.assertRaisesRegex(M.G.Refusal, "ORIGINAL_PROCESS_TRUE_OUTCOME"):
                M.phase_join("25-isolated-baseline", root, rows, True)
            path = "p196-ledger-integration-evidence/phases/25-isolated-baseline.stderr"
            (root / ("report-%03d.bin" % M.REPORTS.index(path))).write_bytes(b"changed\n")
            with self.assertRaisesRegex(M.G.Refusal, "WHOLE_ORIGINAL_PHASE_MEMBER"):
                M.phase_join("25-isolated-baseline", root, rows, False)

    def test_10_complete_gzip_inverse_and_ordered_bounded_parts(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); path = root / "saved.zip"; dest = root / "parts"; dest.mkdir()
            raw = bytes(range(256)) * 4; path.write_bytes(raw)
            config, limits = copy.deepcopy(M.CONFIG), dict(M.LIMITS)
            config["saved_target"]["archive"] = {"bytes": len(raw), "sha256": M.pin(raw)["sha256"]}
            limits.update(gzip_part_bytes=23, gzip_parts=64, gzip_bytes=4096)
            with mock.patch.object(M, "CONFIG", config), mock.patch.object(M, "LIMITS", limits):
                result = M.split_gzip(path, dest, lambda: True)
            compressed = b"".join((dest / row["path"].split("/")[-1]).read_bytes() for row in result["parts"])
            self.assertEqual(M.pin(compressed), result["compressed_identity"])
            self.assertEqual(gzip.decompress(compressed), raw)
            self.assertEqual([row["offset"] for row in result["parts"]],
                             list(range(0, len(compressed), 23)))
            self.assertTrue(result["whole_inverse_verified"])

    def test_11_custody_domain_cannot_admit_active_paths_or_oversized_blobs(self):
        rows = [{"path": "outputs/one.json", "identity": M.pin(b"owned\n")}]
        self.assertEqual(M.custody_domain(rows), 6)
        for path in (".github/workflows/run.yml", "../escape", "lean/P196/Bad.lean"):
            with self.assertRaises(M.G.Refusal):
                M.custody_domain([{"path": path, "identity": M.pin(b"owned\n")}])
        with self.assertRaisesRegex(M.G.Refusal, "CUSTODY_ONLY_PATHS"):
            M.custody_domain(rows + rows)
        bad = M.pin(b"owned\n"); bad["bytes"] = M.LIMITS["custody_blob_bytes"] + 1
        with self.assertRaisesRegex(M.G.Refusal, "PIN_VALUE"):
            M.custody_domain([{"path": "outputs/one.json", "identity": bad}])

    def test_12_parent_object_and_complete_commit_identity_are_required(self):
        tree, parent = "a" * 40, "b" * 40
        raw = ("tree " + tree + "\nparent " + parent +
               "\nauthor Owned <owned@example.invalid> 0 +0000\ncommitter Owned <owned@example.invalid> 0 +0000\n\nowned\n").encode("ascii")
        sha = M.hashlib.sha1(b"commit " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        self.assertTrue(M.verify_commit(raw, sha, tree, parent))
        with self.assertRaisesRegex(M.G.Refusal, "EXACT_ORDERED_PARENT"):
            M.verify_commit(raw, sha, tree, "c" * 40)
        with self.assertRaisesRegex(M.G.Refusal, "COMMIT_OBJECT_HASH"):
            M.verify_commit(raw + b"x", sha, tree, parent)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); repo = root / "objects"; repo.mkdir()
            binary = b"100644 owned.txt\0" + bytes(range(255, 235, -1))
            with self.assertRaises(UnicodeDecodeError):
                binary.decode("utf-8")
            object_sha = M.hashlib.sha1(b"tree " + str(len(binary)).encode("ascii") + b"\0" + binary).hexdigest()
            destination = root / "custody-root.raw"
            calls = []
            def fake_run(argv, **kwargs):
                calls.append(argv)
                if argv[-3:] == ["cat-file", "-s", object_sha]:
                    return types.SimpleNamespace(returncode=0, stdout=(str(len(binary)) + "\n").encode("ascii"))
                self.assertEqual(argv[-3:], ["cat-file", "tree", object_sha])
                self.assertNotEqual(kwargs["stdout"], M.subprocess.PIPE)
                kwargs["stdout"].write(binary)
                return types.SimpleNamespace(returncode=0)
            printed = io.StringIO()
            with mock.patch.object(M.subprocess, "run", side_effect=fake_run), \
                 mock.patch.object(M.shutil, "which", return_value=M.PYTHON), \
                 mock.patch.object(M.resource, "setrlimit"), mock.patch("sys.stdout", printed):
                code = M.raw_tree_input(types.SimpleNamespace(repo=str(repo), out=str(destination), object=object_sha))
            self.assertEqual(code, 0)
            self.assertEqual(destination.read_bytes(), binary)
            receipt = M.parsed(printed.getvalue().split(" ", 1)[1].encode("ascii"))
            self.assertEqual(receipt["identity"], M.pin(binary))
            self.assertFalse(receipt["binary_stdout_emitted"])
            self.assertEqual(len(calls), 2)

    def test_13_pack_bounds_and_creation_only_publication(self):
        self.assertTrue(M.publication_fit(10, 20))
        for size, pack in ((M.LIMITS["custody_new_bytes"] + 1, 20), (10, M.LIMITS["pack_bytes"] + 1)):
            with self.assertRaises(M.G.Refusal):
                M.publication_fit(size, pack)
        a = authority(); a["custody_ref"] = "refs/heads/main"
        with self.assertRaisesRegex(M.G.Refusal, "CREATION_ONLY_CUSTODY_REF"):
            M.fresh_scope(a, M.utc("2026-12-30T19:00:00Z"))

    def test_14_unknown_push_stays_consumed_and_success_requires_exact_readback(self):
        commit, ref = "a" * 40, M.PREFIX + "d" * 40
        result = M.push_outcome({"status": "FAILED", "exit_code": 128}, commit, ref, None)
        self.assertEqual(result["status"], "PUSH_FAILED_OR_UNKNOWN_NO_RETRY")
        self.assertEqual(result["push_attempts"], 1)
        with self.assertRaisesRegex(M.G.Refusal, "UNKNOWN_PUSH_NO_RETRY"):
            M.push_outcome({"status": "FAILED", "exit_code": 128}, commit, ref, b"")
        with self.assertRaisesRegex(M.G.Refusal, "EXACT_NEW_REF_READBACK"):
            M.push_outcome({"status": "PASS", "exit_code": 0}, commit, ref, b"")
        accepted = M.push_outcome({"status": "PASS", "exit_code": 0}, commit, ref,
                                 (commit + "\t" + ref + "\n").encode("ascii"))
        self.assertEqual(accepted["status"], "PUBLISHED_RECOVERY_CUSTODY")
