#!/usr/bin/env python3
"""Forty owned offline receiver cases. No original endpoints or native work."""
from __future__ import annotations
import argparse
import base64
import copy
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import struct
import tempfile
import sys
import unittest
from unittest import mock
import urllib.error
import zipfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import inspect_snapshot_data as I
import snapshot_zip as Z
import recover_snapshot_data as P
import test_durable_build_progress as O
D = I.D
HERE = Path(__file__).resolve().parent
TOKEN = "owned-test-token-never-sent-to-a-network"


def control():
    return {"schema": P.SCHEMA + ".Root-INPUT.v1",
            "status": "ROOT_AUTHORIZED_SINGLE_DATA_RECOVERY_AND_NEW_REF", "owner_agent_id": "879",
            "source_approval": D.identity(b"owned source approval"), "configuration": D.identity(P.CONFIG_RAW),
            "original": P.TARGET, "current_ownership": None, "native_input_authority": None,
            "native_acceptance": False, "activation_parent": {"commit": "1" * 40, "tree": "2" * 40},
            "activation_ref": "refs/heads/main", "actor": "owned-fixture", "actor_id": "123",
            "acquisition": {"schema": P.SCHEMA + ".acquisition-authority.v1", "artifact_metadata_gets": 1,
                            "original_ZIP_gets": 1, "signed_storage_gets": 1, "automatic_retry": False,
                            "original_prior_requests": 0, "native_execution": False,
                            "not_before": "2099-01-01T00:00:00Z", "expires": "2099-01-01T02:00:00Z"},
            "publication": {"schema": P.SCHEMA + ".publication-authority.v1",
                            "ref": "refs/heads/organization/strong-snapshot-data-owned-fixture",
                            "expected_ref": None, "mode": "CREATE_NEW_REF_ONLY",
                            "ordered_parents": [{"commit": "3" * 40, "tree": P.tree_sha([])}],
                            "author": {"name": "Owned fixture", "email": "owned@example.invalid",
                                       "date": "2099-01-01T01:00:00Z"},
                            "message": "Owned DATA snapshot 18310324554 fixture"},
            "owned_fixture_only": True}


def artifact_metadata():
    return {"id": P.TARGET["artifact_id"], "name": P.TARGET["artifact_name"],
            "size_in_bytes": P.TARGET["archive"]["bytes"], "expired": False,
            "digest": "sha256:" + P.TARGET["archive"]["sha256"], "url": P.ARTIFACT_URL,
            "archive_download_url": P.ZIP_URL,
            "workflow_run": {"id": P.TARGET["run_id"], "head_sha": P.TARGET["head"], "head_branch": "main",
                             "repository_id": P.CONFIG["repository_id"], "head_repository_id": P.CONFIG["repository_id"]}}


def current_event(c):
    env = {"GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REF": c["activation_ref"],
           "GITHUB_JOB": "recover", "GITHUB_REPOSITORY": P.CONFIG["repository"],
           "GITHUB_REPOSITORY_ID": str(P.CONFIG["repository_id"]),
           "GITHUB_REPOSITORY_OWNER_ID": str(P.CONFIG["repository_owner_id"]),
           "GITHUB_ACTOR": c["actor"], "GITHUB_ACTOR_ID": c["actor_id"],
           "GITHUB_WORKFLOW": P.CONFIG["workflow_name"], "GITHUB_SHA": "4" * 40,
           "GITHUB_WORKFLOW_SHA": "4" * 40, "GITHUB_RUN_ID": "987654321",
           "GITHUB_WORKFLOW_REF": P.CONFIG["repository"] + "/" + P.CONFIG["workflow_path"] + "@" + c["activation_ref"]}
    event = {"before": c["activation_parent"]["commit"], "after": env["GITHUB_SHA"], "ref": c["activation_ref"],
             "deleted": False, "forced": False, "created": False,
             "repository": {"full_name": P.CONFIG["repository"], "id": P.CONFIG["repository_id"]},
             "sender": {"id": int(c["actor_id"])}}
    return event, env


class Response(io.BytesIO):
    def __init__(self, body=b"", code=200, headers=None):
        super().__init__(body)
        self.code = code
        self.headers = {"Content-Length": str(len(body)), **(headers or {})}


class QueueOpener:
    def __init__(self, responses):
        self.responses, self.requests = list(responses), []

    def open(self, req, timeout):
        self.requests.append((req, timeout))
        if not self.responses:
            raise AssertionError("unexpected owned request")
        value = self.responses.pop(0)
        if isinstance(value, BaseException):
            raise value
        return value


class GitOpener:
    def __init__(self, c):
        self.c, self.blobs, self.trees, self.commits, self.ref = c, {}, {}, {}, None
        self.requests, self.corrupt, self.ref_conflict = [], None, False
        self.fail_blob = False

    def open(self, req, timeout):
        self.requests.append((req, timeout))
        url, method = req.full_url, req.get_method()
        data = D.parse(req.data) if req.data else None
        parent = self.c["publication"]["ordered_parents"][0]
        ref_url = P.API + "/git/ref/" + self.c["publication"]["ref"][5:]
        if method == "GET" and url == P.COMMIT_URL + "/" + parent["commit"]:
            value, code = {"sha": parent["commit"], "tree": {"sha": parent["tree"]}, "parents": []}, 200
        elif method == "GET" and url == P.TREE_URL + "/" + parent["tree"]:
            value, code = {"sha": parent["tree"], "truncated": False, "tree": []}, 200
        elif method == "GET" and url == ref_url:
            value, code = ({"message": "Not Found"}, 404) if self.ref is None else (
                {"ref": self.c["publication"]["ref"], "object": {"type": "commit", "sha": self.ref}}, 200)
        elif method == "POST" and url == P.BLOB_URL:
            if self.fail_blob:
                return Response(D.canonical({"message": "owned injected failure"}), 503)
            raw = base64.b64decode(data["content"], validate=True)
            key = D.identity(raw)["git_blob"]
            self.blobs[key] = raw
            value, code = {"sha": key if self.corrupt != "blob-post" else "0" * 40}, 201
        elif method == "GET" and url.startswith(P.BLOB_URL + "/"):
            key = url.rsplit("/", 1)[-1]
            raw = self.blobs[key]
            value, code = {"sha": key, "size": len(raw), "encoding": "base64",
                           "content": base64.b64encode(raw if self.corrupt != "blob-read" else raw + b"x").decode()}, 200
        elif method == "POST" and url == P.TREE_URL:
            rows = data["tree"]
            key = P.tree_sha(rows)
            values = [dict(r, **({"size": len(self.blobs[r["sha"]])} if r["type"] == "blob" else {}))
                      for r in rows]
            self.trees[key] = values
            value, code = {"sha": key, "truncated": False, "tree": values}, 201
        elif method == "GET" and url.startswith(P.TREE_URL + "/"):
            key = url.rsplit("/", 1)[-1]
            values = copy.deepcopy(self.trees[key])
            if self.corrupt == "tree-size":
                for row in values:
                    if row["type"] == "blob":
                        row["size"] += 1
            value, code = {"sha": key, "truncated": False, "tree": values}, 200
        elif method == "POST" and url == P.COMMIT_URL:
            key = hashlib.sha1(b"owned complete commit" + D.canonical(data)).hexdigest()
            self.commits[key] = {"sha": key, "tree": {"sha": data["tree"]},
                                 "parents": [{"sha": x} for x in data["parents"]],
                                 "message": data["message"], "author": data["author"], "committer": data["committer"]}
            value, code = self.commits[key], 201
        elif method == "GET" and url.startswith(P.COMMIT_URL + "/"):
            value, code = self.commits[url.rsplit("/", 1)[-1]], 200
        elif method == "POST" and url == P.REF_URL:
            if self.ref_conflict or self.ref is not None:
                value, code = {"message": "Reference already exists"}, 422
            else:
                self.ref = data["sha"]
                value, code = {"ref": data["ref"], "object": {"type": "commit", "sha": self.ref}}, 201
        else:
            raise AssertionError("unrecognized owned API request")
        return Response(D.canonical(value), code)


def inner_fixture(directory, mutate=None):
    f = O.fixture(directory, "timed-out")
    native = D.parse(f["sources"]["evidence/canonical-verification.json"].read_bytes())
    native.update(returncode=-9, runner_exit_code=124)
    O.alter_member(f, "evidence/canonical-verification.json", D.canonical(native))
    if mutate:
        mutate(f)
    archive = Path(directory) / "snapshot"
    index, raw_index = D.archive_write(archive, f["manifest"], f["sources"], f["stats"])
    D.write_new(archive / "build-progress.index.json", raw_index)
    capture = {"schema": D.SCHEMA + ".capture.v1", "status": "COMPLETE_DURABLE_BUILD_CAPTURE",
               "producer": index["producer"], "candidate": index["candidate"], "binding": index["binding"],
               "compressed": index["compressed"], "parts": index["parts"],
               "snapshot_index": D.identity(raw_index), "snapshot_manifest": index["manifest"],
               "member_count": len(f["manifest"]["entries"]),
               "member_bytes": sum(x["bytes"] for x in f["manifest"]["entries"]),
               "authority": f["authority"], "native_attempt_status": "timed-out", "native_attempt_returncode": -9,
               "native_input_admission": "SEPARATE_TYPED_CONSUMER_REQUIRED",
               "inherited_replay_acceptance": False, "native_acceptance": False, "owned_fixture_only": True}
    phase = D.identity(f["sources"]["evidence/canonical-verification.json"].read_bytes())
    return archive, D.canonical(capture), phase


def tiny_capture():
    members = {"build-progress.part-0000.bin": b"owned payload with no Lean meaning\n",
               "build-progress.index.json": b'{"owned_fixture_only":true}\n'}
    capture = {"parts": [{"name": n, **D.identity(raw)} for n, raw in members.items() if ".part-" in n],
               "snapshot_index": D.identity(members["build-progress.index.json"])}
    return members, capture


def make_zip(path, members, method=zipfile.ZIP_STORED, descriptor=False, force64=False):
    if descriptor:
        class NonSeeking(io.BytesIO):
            def seekable(self):
                return False
            def seek(self, *_):
                raise OSError("owned nonseekable fixture")
        target = NonSeeking()
    else:
        target = io.BytesIO()
    with zipfile.ZipFile(target, "w", compression=method, allowZip64=True) as z:
        z.comment = b"owned exact trailing comment"
        for name, raw in members.items():
            info = zipfile.ZipInfo(name, (2020, 1, 2, 3, 4, 6))
            info.compress_type = method
            info.external_attr = (stat.S_IFREG | 0o644) << 16
            if force64:
                with z.open(info, "w", force_zip64=True) as out:
                    out.write(raw)
            else:
                z.writestr(info, raw)
    path.write_bytes(target.getvalue())
    return D.identity(target.getvalue())


class OwnedReceiverCases(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)

    def tearDown(self):
        D.DEADLINE = None
        self.temp.cleanup()

    def rejects(self, action, pattern=None):
        with self.assertRaises((ValueError, OSError, KeyError, zipfile.BadZipFile)):
            action()

    def source(self, mutate=None):
        d = self.root / ("inner-%d" % len(list(self.root.iterdir())))
        d.mkdir()
        return inner_fixture(d, mutate)

    def inspect(self, values):
        archive, raw, phase = values
        return I.inspect_data(archive, raw, D.identity(raw), phase)

    def outer(self, method=zipfile.ZIP_STORED, descriptor=False, force64=False):
        members, capture = tiny_capture()
        z = self.root / "original.zip"
        identity = make_zip(z, members, method, descriptor, force64)
        out = self.root / "snapshot"
        receipt = Z.extract_exact(z, out, capture, identity)
        return z, out, receipt, capture

    def network(self, opener):
        out = self.root / ("evidence-%d" % len(list(self.root.iterdir())))
        out.mkdir()
        return P.Network(TOKEN, out, control(), opener=opener, sleeper=lambda _x: None)

    def publication(self, server):
        net = self.network(server)
        work = self.root / ("publish-%d" % len(list(self.root.iterdir())))
        work.mkdir()
        source = work / "original-small"
        source.write_bytes(b"owned exact payload")
        pub = P.Publisher(net, work)
        catalog = {"original_zip_complete_before_mutations": True, "inner_inspection_complete": True,
                   "Root_snapshot_DATA": None, "native_acceptance": False, "owned_fixture_only": True}
        return pub, {"snapshot/part.bin": source, "records/duplicate.bin": source}, catalog, source

    def test01_literal_reader_and_no_private_restore_call(self):
        actual = D.identity((HERE / "durable_build_progress.py").read_bytes())
        self.assertEqual(actual, P.CONFIG["literal_reader"])
        values = self.source()
        with mock.patch.object(D, "archive_read", side_effect=AssertionError("forbidden private or Root DATA route")), \
             mock.patch.object(D, "private_output", side_effect=AssertionError("forbidden private output")):
            receipt, _, _ = self.inspect(values)
        self.assertFalse(receipt["private_restore"])
        self.assertIsNone(receipt["Root_snapshot_DATA"])

    def test02_complete_literal_inner_member_and_failure_join(self):
        values = self.source()
        capture_path = self.root / "owned-capture.json"
        capture_path.write_bytes(values[1])
        evidence = self.root / "child-evidence"
        evidence.mkdir()
        receipt, raw, retained = P.run_inspection(values[0], capture_path, D.identity(values[1]), values[2],
                                                 self.root / "child-output", evidence)
        phase = D.parse((evidence / "inspection-phase.json").read_bytes())
        self.assertEqual(phase["child_limits"], D.LIMITS)
        self.assertNotIn("GH_TOKEN", phase["child_environment_keys"])
        self.assertEqual(receipt["snapshot_manifest"], D.identity(raw))
        self.assertEqual(len(retained), 9)
        self.assertEqual(receipt["fresh_replays_required"], 7492)
        self.assertEqual(receipt["literal_audits_required"], 5)
        self.assertFalse(receipt["native_acceptance"])
        self.assertEqual(receipt["member_count"], len(receipt["observed_members"]))

    def test03_wrong_capture_whole_pin_refuses(self):
        a, raw, phase = self.source()
        self.rejects(lambda: I.inspect_data(a, raw, D.identity(raw + b" "), phase))

    def test04_wrong_original_phase_whole_pin_refuses(self):
        a, raw, phase = self.source()
        self.rejects(lambda: I.inspect_data(a, raw, D.identity(raw), dict(phase, sha256="0" * 64)))

    def test05_wrong_capture_complete_census_refuses(self):
        a, raw, phase = self.source()
        capture = D.parse(raw)
        capture["member_bytes"] += 1
        raw = D.canonical(capture)
        self.rejects(lambda: I.inspect_data(a, raw, D.identity(raw), phase))

    def test06_wrong_capture_part_tuple_refuses(self):
        a, raw, phase = self.source()
        capture = D.parse(raw)
        capture["parts"][0]["sha256"] = "0" * 64
        raw = D.canonical(capture)
        self.rejects(lambda: I.inspect_data(a, raw, D.identity(raw), phase))

    def test07_changed_inner_part_bytes_refuse(self):
        values = self.source()
        part = next(values[0].glob("*.bin"))
        raw = part.read_bytes()
        part.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
        with self.assertRaises(zlib.error):
            self.inspect(values)

    def test08_successful_original_cannot_replace_exact_timeout(self):
        def change(f):
            path = "evidence/canonical-verification.json"
            native = D.parse(f["sources"][path].read_bytes())
            native.update(status="passed", returncode=0, runner_exit_code=0)
            O.alter_member(f, path, D.canonical(native))
        self.rejects(lambda: self.inspect(self.source(change)))

    def test09_original_authority_member_cannot_be_relabelled(self):
        def change(f):
            path = "evidence/compiler-policy-authorization.json"
            raw = D.parse(f["sources"][path].read_bytes())
            raw["cache_restore_allowed"] = True
            O.alter_member(f, path, D.canonical(raw))
        self.rejects(lambda: self.inspect(self.source(change)))

    def test10_weaker_policy_refuses_before_inner_credit(self):
        def change(f):
            f["manifest"]["compiler_policy"]["compiler_argv_prefix"] = ["-j8"]
        self.rejects(lambda: self.inspect(self.source(change)))

    def test11_unbound_root_input_refuses(self):
        c = control()
        c["acquisition"] = None
        raw = D.canonical(c)
        self.rejects(lambda: P.input_scope(raw, D.identity(raw), c["source_approval"], P.timestamp("2099-01-01T01:00:00Z")))

    def test12_boolean_counts_and_nonnull_existing_ref_refuse(self):
        for mutate in (lambda c: c["acquisition"].update(original_ZIP_gets=True),
                       lambda c: c["publication"].update(expected_ref="0" * 40)):
            c = control()
            mutate(c)
            raw = D.canonical(c)
            self.rejects(lambda: P.input_scope(raw, D.identity(raw), c["source_approval"], P.timestamp("2099-01-01T01:00:00Z")))

    def test13_expired_and_oversized_grants_refuse(self):
        c = control()
        raw = D.canonical(c)
        self.rejects(lambda: P.input_scope(raw, D.identity(raw), c["source_approval"], P.timestamp("2099-01-01T03:00:00Z")))
        c["acquisition"]["expires"] = "2099-01-02T02:00:00Z"
        raw = D.canonical(c)
        self.rejects(lambda: P.input_scope(raw, D.identity(raw), c["source_approval"], P.timestamp("2099-01-01T01:00:00Z")))

    def test14_current_event_parent_attempt_and_source_are_exact(self):
        c = control()
        event, env = current_event(c)
        self.assertEqual(P.event_scope(c, event, env)["attempt"], 1)
        for mutate in (lambda e, v: e.update(before="0" * 40),
                       lambda e, v: v.update(GITHUB_RUN_ATTEMPT="2"),
                       lambda e, v: v.update(GITHUB_SHA=P.TARGET["head"])):
            e, v = copy.deepcopy(event), dict(env)
            mutate(e, v)
            self.rejects(lambda: P.event_scope(c, e, v))

    def test15_exact_single_artifact_metadata_refuses_other_identity(self):
        self.assertEqual(P.verify_artifact(artifact_metadata())["id"], P.TARGET["artifact_id"])
        for field, value in (("id", 1), ("digest", "sha256:" + "0" * 64), ("expired", True), ("size_in_bytes", 1)):
            bad = artifact_metadata()
            bad[field] = value
            self.rejects(lambda: P.verify_artifact(bad))

    def test16_signed_storage_origin_and_no_automatic_redirect(self):
        ok = "https://owned.blob.core.windows.net/container/object?sig=owned"
        self.assertEqual(P.delivery_url(ok), ok)
        for url in ("http://owned.blob.core.windows.net/x", "https://evil.test/x",
                    "https://owned.blob.core.windows.net.evil.test/x",
                    "https://user@owned.blob.core.windows.net/x", ok + "#fragment"):
            self.rejects(lambda: P.delivery_url(url))
        self.assertIsNone(P.NoRedirect().redirect_request(None, None, 302, "", {}, ok))

    def test17_failed_dispatch_still_consumes_once_only_allowance(self):
        opener = QueueOpener([OSError("owned transport lost")])
        net = self.network(opener)
        self.rejects(lambda: net.once("GET", P.ARTIFACT_URL, "artifact_metadata"))
        self.rejects(lambda: net.once("GET", P.ARTIFACT_URL, "artifact_metadata"))
        self.assertEqual(len(opener.requests), 1)
        self.assertEqual(net.counts["artifact_metadata"], 1)

    def test18_signed_request_strips_token_and_original_request_keeps_it(self):
        opener = QueueOpener([Response(b"{}"), Response(b"owned")])
        net = self.network(opener)
        r, _ = net.once("GET", P.ARTIFACT_URL, "artifact_metadata")
        r.close()
        r, _ = net.once("GET", "https://owned.blob.core.windows.net/x", "storage")
        r.close()
        self.assertEqual(opener.requests[0][0].get_header("Authorization"), "Bearer " + TOKEN)
        self.assertIsNone(opener.requests[1][0].get_header("Authorization"))
        self.assertEqual(net.counts["storage"], 1)

    def test19_wrong_archive_hash_retains_complete_received_bytes(self):
        payload = b"owned entire archive bytes"
        opener = QueueOpener([Response(b"", 302, {"Location": "https://owned.blob.core.windows.net/x"}), Response(payload)])
        net = self.network(opener)
        target = dict(P.TARGET, archive={"bytes": len(payload), "sha256": "0" * 64})
        with mock.patch.object(P, "TARGET", target):
            self.rejects(net.archive)
        self.assertEqual((net.output / "original.zip").read_bytes(), payload)
        self.assertEqual(net.counts["zip_redirect"], 1)
        self.assertEqual(net.counts["storage"], 1)
        self.assertEqual(net.counts["blob_posts"], 0)

    def test20_complete_original_fsynced_before_mutations(self):
        payload = b"owned exact bytes"
        opener = QueueOpener([Response(b"", 302, {"Location": "https://owned.blob.core.windows.net/x"}), Response(payload)])
        net = self.network(opener)
        target = dict(P.TARGET, archive={k: D.identity(payload)[k] for k in ("bytes", "sha256")})
        with mock.patch.object(P, "TARGET", target):
            path, pin = net.archive()
        self.assertEqual(pin, D.identity(payload))
        receipt = D.parse((net.output / "original-zip-receipt.json").read_bytes())
        self.assertTrue(receipt["fsynced_before_any_Git_POST"])
        self.assertEqual(path.read_bytes(), payload)

    def test21_stored_zip_has_complete_layout_byte_inverse(self):
        path, out, outer, _ = self.outer()
        layout, files = Z.represent_zip(path, out, self.root / "repr", outer)
        self.assertEqual(layout["representation"], "exact-stored-members-and-layout")
        files.pop("archive/zip-layout.json")
        self.assertEqual(Z.replay_layout(layout, files), D.identity(path.read_bytes()))
        self.assertLess(layout["files"]["archive/zip-overhead.bin"]["bytes"], path.stat().st_size)

    def test22_deflated_zip_uses_original_raw_parts_without_loss(self):
        path, out, outer, _ = self.outer(zipfile.ZIP_DEFLATED)
        layout, files = Z.represent_zip(path, out, self.root / "repr", outer)
        self.assertEqual(layout["representation"], "exact-original-zip-parts")
        self.assertNotIn("snapshot/build-progress.part-0000.bin", files)
        files.pop("archive/zip-layout.json")
        self.assertEqual(Z.replay_layout(layout, files), D.identity(path.read_bytes()))

    def test23_stored_data_descriptors_are_preserved_in_overhead(self):
        path, out, outer, _ = self.outer(descriptor=True)
        self.assertTrue(all(r["flags"] & 8 for r in outer["members"]))
        layout, files = Z.represent_zip(path, out, self.root / "repr", outer)
        files.pop("archive/zip-layout.json")
        self.assertEqual(Z.replay_layout(layout, files), D.identity(path.read_bytes()))

    def test24_zip64_local_size_fields_keep_exact_inverse(self):
        path, out, outer, _ = self.outer(force64=True)
        layout, files = Z.represent_zip(path, out, self.root / "repr", outer)
        files.pop("archive/zip-layout.json")
        self.assertEqual(Z.replay_layout(layout, files), D.identity(path.read_bytes()))

    def test25_duplicate_member_refuses(self):
        members, capture = tiny_capture()
        path = self.root / "duplicate.zip"
        make_zip(path, members)
        with zipfile.ZipFile(path, "a") as z:
            z.writestr(next(iter(members)), b"duplicate")
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(path.read_bytes())))

    def test26_missing_and_extra_outer_members_refuse(self):
        members, capture = tiny_capture()
        for i, altered in enumerate((dict(list(members.items())[:1]), dict(members, extra=b"x"))):
            path = self.root / ("bad%d.zip" % i)
            make_zip(path, altered)
            self.rejects(lambda: Z.extract_exact(path, self.root / ("out%d" % i), capture, D.identity(path.read_bytes())))

    def test27_symlink_and_traversal_members_refuse(self):
        members, capture = tiny_capture()
        path = self.root / "symlink.zip"
        with zipfile.ZipFile(path, "w") as z:
            for name, raw in members.items():
                info = zipfile.ZipInfo(name)
                info.create_system = 3
                info.external_attr = (stat.S_IFLNK | 0o777) << 16
                z.writestr(info, raw)
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(path.read_bytes())))
        path2 = self.root / "traversal.zip"
        make_zip(path2, {"../" + k: v for k, v in members.items()})
        self.rejects(lambda: Z.extract_exact(path2, self.root / "out2", capture, D.identity(path2.read_bytes())))

    def test28_encrypted_outer_flags_refuse(self):
        members, capture = tiny_capture()
        path = self.root / "encrypted.zip"
        make_zip(path, members)
        raw = bytearray(path.read_bytes())
        for sig, at in ((b"PK\x03\x04", 6), (b"PK\x01\x02", 8)):
            pos = raw.find(sig)
            struct.pack_into("<H", raw, pos + at, struct.unpack_from("<H", raw, pos + at)[0] | 1)
        path.write_bytes(raw)
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(bytes(raw))))

    def test29_outer_crc_failure_refuses_complete_custody(self):
        members, capture = tiny_capture()
        path = self.root / "crc.zip"
        make_zip(path, members)
        raw = bytearray(path.read_bytes())
        raw[14:18] = b"\0" * 4
        central = raw.find(b"PK\x01\x02")
        raw[central + 16:central + 20] = b"\0" * 4
        path.write_bytes(raw)
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(bytes(raw))))

    def test30_truncated_or_incomplete_central_directory_refuses(self):
        members, capture = tiny_capture()
        path = self.root / "truncated.zip"
        make_zip(path, members)
        path.write_bytes(path.read_bytes()[:-1])
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(path.read_bytes())))

    def test31_rebound_outer_zip_cannot_change_capture_part(self):
        members, capture = tiny_capture()
        members["build-progress.part-0000.bin"] = b"changed"
        path = self.root / "changed.zip"
        make_zip(path, members)
        self.rejects(lambda: Z.extract_exact(path, self.root / "out", capture, D.identity(path.read_bytes())))

    def test32_layout_gap_wrong_source_and_wrong_hash_refuse(self):
        path, out, outer, _ = self.outer()
        layout, files = Z.represent_zip(path, out, self.root / "repr", outer)
        files.pop("archive/zip-layout.json")
        for mutate in (lambda x: x["segments"][0].update(offset=1),
                       lambda x: x["segments"][0].update(source_offset=1000000),
                       lambda x: x["original"].update(sha256="0" * 64)):
            bad = copy.deepcopy(layout)
            mutate(bad)
            self.rejects(lambda: Z.replay_layout(bad, files))

    def test33_stored_overhead_and_whole_disk_caps_refuse(self):
        path, out, outer, _ = self.outer()
        with mock.patch.object(Z, "MAX_OVERHEAD", 0):
            self.rejects(lambda: Z.represent_zip(path, out, self.root / "repr", outer))
        with mock.patch.dict(P.LIMITS, {"disk_bytes": 1}):
            self.rejects(lambda: P.disk_census(self.root))

    def test34_publication_failure_keeps_complete_original(self):
        server = GitOpener(control())
        server.fail_blob = True
        pub, files, catalog, source = self.publication(server)
        original = pub.net.output / "original.zip"
        original.write_bytes(b"owned complete preserved original")
        self.rejects(lambda: pub.publish(files, catalog))
        self.assertEqual(original.read_bytes(), b"owned complete preserved original")
        self.assertIsNone(pub.actual_commit)
        self.assertEqual(pub.net.counts["ref_posts"], 0)

    def test35_blob_post_and_readback_corruption_refuse(self):
        for mode in ("blob-post", "blob-read"):
            server = GitOpener(control())
            server.corrupt = mode
            pub, _, _, source = self.publication(server)
            self.rejects(lambda: pub.blob(source, D.identity(source.read_bytes())))
            self.assertEqual(pub.net.counts["ref_posts"], 0)

    def test36_wrong_actual_tree_size_refuses(self):
        server = GitOpener(control())
        server.corrupt = "tree-size"
        pub, files, catalog, _ = self.publication(server)
        self.rejects(lambda: pub.publish(files, catalog))
        self.assertEqual(pub.net.counts["ref_posts"], 0)

    def test37_complete_creation_only_git_custody_and_deduplication(self):
        server = GitOpener(control())
        pub, files, catalog, _ = self.publication(server)
        before = P.preflight(pub.net)
        result = pub.publish(files, catalog)
        self.assertTrue(before["before_original_acquisition"])
        self.assertEqual(result["ref"], control()["publication"]["ref"])
        self.assertEqual(result["ordered_parents"], ["3" * 40])
        self.assertEqual(result["all_files"]["snapshot/part.bin"], result["all_files"]["records/duplicate.bin"])
        self.assertEqual(pub.net.counts["blob_posts"], 2)
        self.assertEqual(pub.net.counts["ref_posts"], 1)
        self.assertEqual(pub.net.counts["artifact_metadata"], 0)
        self.assertFalse(result["native_acceptance"])
        self.assertTrue(all(req.get_method() in ("GET", "POST") for req, _ in server.requests))

    def test38_existing_ref_stops_before_original_acquisition(self):
        server = GitOpener(control())
        server.ref = "a" * 40
        net = self.network(server)
        self.rejects(lambda: P.preflight(net))
        self.assertEqual(net.counts["artifact_metadata"], 0)
        self.assertEqual(net.counts["zip_redirect"], 0)
        self.assertEqual(net.counts["ref_posts"], 0)

    def test39_new_ref_race_never_overwrites(self):
        server = GitOpener(control())
        server.ref_conflict = True
        pub, files, catalog, _ = self.publication(server)
        P.preflight(pub.net)
        self.rejects(lambda: pub.publish(files, catalog))
        self.assertIsNotNone(pub.actual_commit)
        self.assertIsNone(pub.actual_ref)
        self.assertEqual(pub.net.counts["ref_posts"], 1)
        self.assertTrue(all(req.get_method() != "PATCH" for req, _ in server.requests))

    def test40_complete_case_domain_and_fixed_input_provenance(self):
        originals, capture = P.fixed_inputs(HERE)
        self.assertEqual(len(capture["parts"]), 83)
        self.assertEqual(capture["member_count"], 17191)
        old = {"schema": D.SCHEMA + ".owned-tests.v1", "status": "PASS", "expected": 32, "run": 32,
               "failed": 0, "exact_case_domain": True, "network_requests": 0, "original_artifact_requests": 0,
               "native_execution": False, "native_acceptance": False,
               "cases": [{"name": "test%02d_owned" % i, "status": "PASS"} for i in range(1, 33)]}
        helper, tests = D.identity((HERE / "recover_snapshot_data.py").read_bytes()), D.identity(Path(__file__).read_bytes())
        new = {"schema": P.SCHEMA + ".owned-tests.v1", "status": "PASS", "expected": 40, "run": 40,
               "failed": 0, "skipped": 0, "exact_case_domain": True, "original_endpoint_requests": 0,
               "network_requests": 0, "native_execution": False, "native_acceptance": False,
               "helper": helper, "tests": tests,
               "cases": [{"name": "test%02d_owned" % i, "status": "PASS"} for i in range(1, 41)]}
        self.assertEqual(P.check_reports(D.canonical(old), D.canonical(new), helper, tests)["total"], 72)
        new["cases"][-1] = new["cases"][0]
        self.rejects(lambda: P.check_reports(D.canonical(old), D.canonical(new), helper, tests))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    expected = sorted(n for n in dir(OwnedReceiverCases) if n.startswith("test"))
    result = unittest.TextTestRunner(verbosity=2, resultclass=O.RecordingResult).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(OwnedReceiverCases))
    names = sorted(r["name"] for r in result.records)
    good = result.wasSuccessful() and not result.skipped and names == expected and len(expected) == 40
    report = {"schema": P.SCHEMA + ".owned-tests.v1", "status": "PASS" if good else "FAIL",
              "expected": 40, "run": result.testsRun, "failed": len(result.failures) + len(result.errors),
              "skipped": len(result.skipped), "cases": result.records, "exact_case_domain": names == expected,
              "helper": D.identity((HERE / "recover_snapshot_data.py").read_bytes()),
              "tests": D.identity(Path(__file__).read_bytes()),
              "producer": {"run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                           "head": os.environ.get("GITHUB_SHA")},
              "network_requests": 0, "original_endpoint_requests": 0, "native_execution": False,
              "native_acceptance": False}
    args.evidence.mkdir(parents=True, exist_ok=True)
    D.write_new(args.evidence / "snapshot-receiver-cases.json", D.canonical(report))
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
