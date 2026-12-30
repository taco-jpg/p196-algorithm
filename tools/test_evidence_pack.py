"""Offline contract tests for the future evidence CLI."""

import hashlib
import io
import json
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import evidence_pack as ep


class EvidencePackTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.root = self.base / "input"
        self.package = self.base / "pack"
        self.objects = self.package / "objects"
        self.manifest = self.package / "manifest.json"
        self.restored = self.base / "restored"
        (self.root / "data").mkdir(parents=True)
        self.binary = b"\x00\xff\r\nabc123"
        self.receipt = b"sample audit\r\n"
        (self.root / "data/sample.bin").write_bytes(self.binary)
        (self.root / "audit.txt").write_bytes(self.receipt)
        self.args = ["--root", self.root, "--source-ref", "HEAD", "--release-tag", "tiny-v1",
                     "--command", "example --seed 196", "--toolchain", "synthetic v1",
                     "--receipt", "audit.txt", "data/sample.bin"]

    def cli(self, *args, fail=False):
        output = io.StringIO()
        with redirect_stdout(output), redirect_stderr(io.StringIO()):
            if fail:
                with self.assertRaises(SystemExit) as error:
                    ep.main(list(map(str, args)))
                self.assertEqual(error.exception.code, 2)
                self.assertEqual(output.getvalue(), "")
                return
            ep.main(list(map(str, args)))
        return json.loads(output.getvalue())

    def pack(self):
        result = self.cli("pack", self.package, *self.args)
        self.assertTrue(result["payload_verified"])
        self.assertEqual(result["manifest_sha256"], hashlib.sha256(self.manifest.read_bytes()).hexdigest())
        return json.loads(self.manifest.read_text())

    def reject_restore(self):
        self.cli("restore", self.manifest, self.restored, "--objects", self.objects, fail=True)
        self.assertFalse(self.restored.exists())

    def test_round_trip_source_pin_receipt_and_chunk_reuse(self):
        (self.root / "same").write_bytes(self.binary)
        (self.root / "empty").touch()
        self.args.extend(["same", "empty"])
        with patch.object(ep, "CHUNK", 4), patch.object(ep, "BLOCK", 3):
            manifest = self.pack()
            self.assertEqual(manifest["source_commit"], subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=ep.ROOT, text=True).strip())
            self.assertEqual(manifest["source_ref"], "HEAD")
            self.assertEqual(manifest["command"], "example --seed 196")
            self.assertEqual(len(list(self.objects.iterdir())), 3)
            self.assertFalse(self.cli("check", self.manifest)["payload_verified"])
            self.assertTrue(self.cli("verify", self.manifest, "--objects", self.objects)["payload_verified"])
            self.cli("restore", self.manifest, self.restored, "--objects", self.objects)
            for path in ("data/sample.bin", "same", "empty", "audit.txt"):
                self.assertEqual((self.root / path).read_bytes(), (self.restored / path).read_bytes())
            self.cli("pack", self.base / "again", *self.args)
            self.assertEqual(self.manifest.read_bytes(), (self.base / "again/manifest.json").read_bytes())

    def test_pack_accepts_payloads_before_or_after_options(self):
        options = self.args[:-1]
        for index, arguments in enumerate([
                ["data/sample.bin", *options],
                [*options, "data/sample.bin"]]):
            with self.subTest(order=index):
                destination = self.base / ("ordered-" + str(index))
                result = self.cli("pack", destination, *arguments)
                self.assertTrue(result["payload_verified"])
                manifest = json.loads((destination / "manifest.json").read_text())
                self.assertEqual([row["path"] for row in manifest["files"]],
                                 ["data/sample.bin"])

    def test_pack_unknown_option_fails_before_source_lookup(self):
        with patch.object(ep.subprocess, "check_output") as source_lookup:
            self.cli("pack", self.package, *self.args,
                     "--unrecognized-option", "value", fail=True)
        source_lookup.assert_not_called()
        self.assertFalse(self.package.exists())

    def test_explicit_empty_markers_restore_without_asset(self):
        (self.root / "native.started.json").touch()
        (self.root / "stderr.log").touch()
        self.args.extend(["--empty-marker", "native.started.json",
                          "--empty-marker", "stderr.log"])
        manifest = self.pack()
        markers = [row for row in manifest["files"] if row["bytes"] == 0]
        self.assertEqual([row["path"] for row in markers],
                         ["native.started.json", "stderr.log"])
        self.assertTrue(all(row["sha256"] == ep.EMPTY and row["chunks"] == []
                            for row in markers))
        self.assertEqual(len(list(self.objects.iterdir())), 1)
        self.cli("restore", self.manifest, self.restored, "--objects", self.objects)
        for row in markers:
            self.assertEqual((self.restored / row["path"]).read_bytes(), b"")
        self.assertFalse((self.restored / "missing.log").exists())

    def test_explicit_empty_marker_must_exist_and_be_empty(self):
        for name in ("missing.log", "audit.txt", "data/sample.bin"):
            self.cli("pack", self.package, *self.args, "--empty-marker", name, fail=True)
            self.assertFalse(self.package.exists())
        (self.root / "marker").touch()
        (self.root / "link").symlink_to(self.root / "marker")
        self.cli("pack", self.package, *self.args, "--empty-marker", "link", fail=True)
        self.cli("pack", self.package, *self.args, "--empty-marker", "marker",
                 "--empty-marker", "marker", fail=True)
        self.assertFalse(self.package.exists())

    def test_only_empty_markers_still_require_observation_receipt(self):
        (self.root / "empty").touch()
        self.args.remove("data/sample.bin")
        self.args.extend(["--empty-marker", "empty"])
        manifest = self.pack()
        self.assertEqual(manifest["files"], [
            dict(path="empty", bytes=0, sha256=ep.EMPTY, chunks=[])])
        self.assertEqual(list(self.objects.iterdir()), [])
        self.cli("restore", self.manifest, self.restored, "--objects", self.objects)
        self.assertEqual((self.restored / "empty").read_bytes(), b"")
        self.assertEqual((self.restored / "audit.txt").read_bytes(), self.receipt)
        (self.root / "other-marker").touch()
        self.cli("pack", self.base / "other-pack", *self.args[:-4],
                 "--receipt", "empty", "--empty-marker", "other-marker", fail=True)
        self.cli("pack", self.base / "other-pack", *self.args[:-4],
                 "--empty-marker", "empty", fail=True)

    def test_corrupt_short_long_missing_and_symlinked_assets(self):
        self.pack()
        asset, = self.objects.iterdir()
        for content in (b"x" * len(self.binary), self.binary[:-1], self.binary + b"x"):
            asset.write_bytes(content)
            self.reject_restore()
        asset.unlink()
        self.reject_restore()
        asset.symlink_to(self.root / "data/sample.bin")
        self.reject_restore()

    def test_valid_chunks_in_wrong_order_fail_whole_file_hash(self):
        with patch.object(ep, "CHUNK", 5):
            manifest = self.pack()
        manifest["files"][0]["chunks"].reverse()
        self.manifest.write_text(json.dumps(manifest))
        self.reject_restore()

    def test_bad_manifest_never_contacts_github(self):
        self.pack()
        raw = self.manifest.read_text()
        with patch("urllib.request.build_opener") as opener:
            for key, value in (("source_commit", "main"), ("release_tag", "../other"),
                               ("source_ref", "HEAD~1"), ("schema", "v2"),
                               ("repository", "other/project"), ("command", "")):
                self.manifest.write_text(json.dumps({**json.loads(raw), key: value}))
                self.cli("verify", self.manifest, "--github", fail=True)
            self.manifest.write_text('{"schema": "duplicate",' + raw[1:])
            self.cli("check", self.manifest, fail=True)
            opener.assert_not_called()

    def test_paths_hashes_and_receipts(self):
        self.pack()
        raw = self.manifest.read_text()
        for key, value in (("path", "../outside"), ("path", "a\\b"), ("path", "/absolute"),
                           ("path", "audit.txt"), ("path", "audit.txt/bad"), ("path", ".git/config"),
                           ("bytes", True), ("sha256", "0" * 64), ("chunks", [])):
            manifest = json.loads(raw)
            manifest["files"][0][key] = value
            self.manifest.write_text(json.dumps(manifest))
            self.cli("check", self.manifest, fail=True)
        manifest = json.loads(raw)
        manifest["receipts"][0]["base64"] = "YQ=="
        self.manifest.write_text(json.dumps(manifest))
        self.reject_restore()

    def test_inputs_and_existing_destinations_are_protected(self):
        (self.root / "link").symlink_to(self.root / "data", target_is_directory=True)
        self.cli("pack", self.package, *self.args, "link/sample.bin", fail=True)
        self.assertFalse(self.package.exists())
        self.cli("pack", ep.ROOT / "forbidden-stage", *self.args, fail=True)
        self.pack()
        self.cli("pack", self.package, *self.args, fail=True)
        self.cli("restore", self.manifest, self.root, "--objects", self.objects, fail=True)
        self.assertEqual((self.root / "data/sample.bin").read_bytes(), self.binary)

    def test_immutable_project_release_and_asset(self):
        manifest = self.pack()
        name = "sha256-" + manifest["files"][0]["sha256"]
        tag = manifest["release_tag"]
        release = {"tag_name": tag, "draft": False, "immutable": True}
        with patch("urllib.request.build_opener") as build:
            op = build.return_value.open
            for key, value in (("draft", True), ("immutable", False), ("tag_name", "other")):
                op.return_value = io.BytesIO(json.dumps({**release, key: value}).encode())
                self.cli("restore", self.manifest, self.restored, "--github", fail=True)
                self.assertFalse(self.restored.exists())
            op.reset_mock()
            op.side_effect = [io.BytesIO(json.dumps(release).encode()), io.BytesIO(self.binary)]
            result = self.cli("restore", self.manifest, self.restored, "--github")
            self.assertEqual(result["source"], "github")
            self.assertEqual([c.args[0] for c in op.call_args_list], [
                f"https://api.github.com/repos/{ep.REPO}/releases/tags/{tag}",
                f"https://github.com/{ep.REPO}/releases/download/{tag}/{name}"])
            self.assertEqual((self.restored / "data/sample.bin").read_bytes(), self.binary)
        for url in ("http://release-assets.githubusercontent.com/a", "https://example.org/a"):
            with self.assertRaises(ValueError):
                ep.AssetRedirects().redirect_request(None, None, 302, "", {}, url)

    def test_inherited_git_directory_cannot_redirect_source(self):
        foreign = self.base / "other"
        env = ep.git_environment()
        subprocess.run(["git", "init", "-q", str(foreign)], env=env, check=True)
        subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                        "commit", "-q", "--allow-empty", "-m", "fixture"], cwd=foreign, env=env, check=True)
        expected = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ep.ROOT,
                                           env=env, text=True).strip()
        with patch.dict("os.environ", {"GIT_DIR": str(foreign / ".git"),
                                       "GIT_WORK_TREE": str(foreign),
                                       "GIT_OBJECT_DIRECTORY": str(foreign / ".git/objects"),
                                       "GIT_INDEX_FILE": str(foreign / ".git/index")}):
            self.assertEqual(self.pack()["source_commit"], expected)

    def test_oversize_receipt_rejected_before_copying_payload(self):
        (self.root / "audit.txt").write_bytes(b"x" * (ep.MAX_RECEIPT + 1))
        self.cli("pack", self.package, *self.args, fail=True)
        self.assertFalse(self.package.exists())
