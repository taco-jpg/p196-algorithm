#!/usr/bin/env python3
"""Twenty bounded synthetic checks for the frozen Native218 custody reader."""
import argparse
import base64
import contextlib
import copy
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import resource
import signal
import socket
import stat
import sys
import tempfile
import time
import unittest
from unittest import mock
import urllib.error
import zipfile

STAGE = Path(__file__).resolve().parent
CONTROLLER_PIN = {
    "git_blob": "5d36405c1190883070642c699dbe45db73c25226",
    "bytes": 66936,
    "sha256": "232faf23b16d5373e2f8a34c459f44519c07badd8113e02470967a4b875dd907",
}
REQUIRED_TESTS = 20
BOUND_NAMES = {
    "SELECTION.json", "ORIGINAL_RESULT.json", "ORIGINAL_RESTORATION.json",
    "INLINE_AUTHENTICATION.json", "INLINE_OUTCOME_AUTHENTICATION.json",
    "INLINE_RECORDS.json", "INLINE_RETENTION.json", "INLINE_PUBLICATION.json",
    "ORIGINAL_INPUTS.json", "ORIGINAL_WORKFLOW.yml.txt",
}

def identity(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }

def encoded_json(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

class FakeResponse:
    def __init__(self, data=b"", status=200, error_after_first=False):
        self.stream = io.BytesIO(data)
        self.status = status
        self.reads = 0
        self.error_after_first = error_after_first
    def read(self, limit=-1):
        self.reads += 1
        if self.error_after_first and self.reads > 1:
            raise urllib.error.URLError("invented partial transport failure")
        return self.stream.read(limit)
    def __enter__(self):
        return self
    def __exit__(self, *args):
        self.stream.close()
        return False

class MetadataArchive:
    def __init__(self, infos, payloads=None):
        self.infos = infos
        self.payloads = {} if payloads is None else payloads
        self.opened = []
    def infolist(self):
        return list(self.infos)
    def open(self, info, mode="r"):
        if mode != "r":
            raise AssertionError("fixture archive is read-only")
        self.opened.append(info.filename)
        return io.BytesIO(self.payloads[info.filename])
    def __enter__(self):
        return self
    def __exit__(self, *args):
        return False

class ReaderFixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = (STAGE / "controller.py").read_bytes()
        if identity(source) != CONTROLLER_PIN:
            raise AssertionError("frozen reader source identity")
        spec = importlib.util.spec_from_file_location("native218_custody_reader_fixture", STAGE / "controller.py")
        if spec is None or spec.loader is None:
            raise AssertionError("reader import specification")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        with mock.patch("urllib.request.build_opener", side_effect=AssertionError("import network forbidden")), \
             mock.patch("urllib.request.urlopen", side_effect=AssertionError("import network forbidden")), \
             mock.patch("socket.create_connection", side_effect=AssertionError("import network forbidden")):
            spec.loader.exec_module(module)
        cls.module = module
        cls.original_limits = copy.deepcopy(module.LIMITS)
        cls.original_original = copy.deepcopy(module.ORIGINAL)
        cls.original_file = module.__file__
        cls.config = json.loads((STAGE / "INPUTS.json").read_bytes())
        if cls.config["controller"] != CONTROLLER_PIN or cls.config["required_synthetic_tests"] != REQUIRED_TESTS:
            raise AssertionError("frozen controller/configuration fixture interface")
        if set(cls.config["bindings"]) != BOUND_NAMES:
            raise AssertionError("exact ten staged metadata files")
        cls.raw_bindings = {}
        cls.bindings = {}
        for name in sorted(BOUND_NAMES):
            raw = (STAGE / name).read_bytes()
            if identity(raw) != cls.config["bindings"][name]:
                raise AssertionError("staged metadata pin: " + name)
            cls.raw_bindings[name] = raw
            cls.bindings[name] = raw if name.endswith(".txt") else module.strict_json(raw)

    def setUp(self):
        self.m = self.module
        self.temp = tempfile.TemporaryDirectory(prefix="native218-custody-fixture-",
                                                dir=os.environ.get("RUNNER_TEMP") or None)
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.m.ROOT = STAGE
        self.m.__file__ = self.original_file
        self.m.CFG = copy.deepcopy(self.config)
        self.m.BINDINGS = copy.deepcopy(self.bindings)
        self.m.PLAN = {}
        self.m.LIMITS = copy.deepcopy(self.original_limits)
        self.m.ORIGINAL = copy.deepcopy(self.original_original)
        self.m.DEADLINE = None
        self.m.LAST_POST = 0.0
        self.m.API_CALLS = []
        self.m.TREE_CACHE = {}
        self.m.LOG_BYTES = 0
        self.reset_io("initial")
        self.environment = {
            "GH_TOKEN": "synthetic-fixture-token",
            "GITHUB_SHA": "a" * 40,
            "GITHUB_RUN_ID": "90000000000",
            "GITHUB_RUN_ATTEMPT": "1",
            "GITHUB_REPOSITORY": self.m.REPOSITORY,
            "GITHUB_EVENT_NAME": "push",
            "GITHUB_REF": "refs/heads/" + self.m.READER_BRANCH,
            "GITHUB_WORKFLOW_REF": self.m.REPOSITORY + "/" + self.m.WORKFLOW
                                   + "@refs/heads/" + self.m.READER_BRANCH,
        }
        for patcher in (
            mock.patch.dict(os.environ, self.environment),
            mock.patch("urllib.request.build_opener", side_effect=AssertionError("real network forbidden")),
            mock.patch("urllib.request.urlopen", side_effect=AssertionError("real network forbidden")),
            mock.patch("socket.create_connection", side_effect=AssertionError("real network forbidden")),
        ):
            patcher.start()
            self.addCleanup(patcher.stop)

    def reset_io(self, name):
        self.m.OUT = self.base / name
        self.m.OUT.mkdir()
        self.m.STATE = {
            "original_artifact_acquisitions": 0, "original_zip_opens": 0,
            "reference_create_attempts": 0, "selected_member_reads_started": [],
            "completed_selected_objects": [], "new_compiler_invocations": 0,
            "old_source_compiles": 0, "old_proof_replays": 0,
            "old_kernel_object_keys_recomputed": 0, "object_installations": 0,
            "canonical_acceptance": False, "ledger_changed": False,
        }
        self.m.API_CALLS = []
        self.m.LOG_BYTES = 0

    def selected_metadata(self):
        return [{**copy.deepcopy(row), "archive_path": row["archive_relative_envelope_path"]}
                for row in self.bindings["SELECTION.json"]["selected"]]

    def info(self, name, size):
        value = zipfile.ZipInfo(name)
        value.external_attr = (stat.S_IFREG | 0o644) << 16
        value.compress_type = zipfile.ZIP_STORED
        value.file_size = size
        value.compress_size = size
        value.flag_bits = 0
        value.CRC = 12345
        return value

    def invented_envelope(self, module="P196.W20ScalarT240.SyntheticEnvelope", raw=b"synthetic original bytes"):
        compressed = gzip.compress(raw, mtime=0)
        value = {
            "schema": "p196-cp114-original-official-object-v1",
            "module": module, "source": identity(b"synthetic source\n"),
            "original_object": identity(raw), "encoding": "gzip+base64",
            "compressed_bytes": len(compressed),
            "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
            "data": base64.b64encode(compressed).decode("ascii"),
            "execution": {"returncode": 0, "termination": None,
                          "elapsed_seconds": 0.125, "command": ["synthetic-not-executed"]},
            "old_object_recompiled": False, "canonical_acceptance": False,
            "inherited_research_distribution_qualification_preserved": True,
        }
        data = encoded_json(value)
        row = {"module": module, "source": copy.deepcopy(value["source"]),
               "execution": copy.deepcopy(value["execution"]),
               "original_object": copy.deepcopy(value["original_object"]),
               "declared_envelope_bytes": len(data),
               "archive_path": "p196-z4579-phase27-source-evidence/subjects/" + module + "/ORIGINAL_OBJECT.json",
               "axioms": [{"declaration": "Synthetic.example", "axioms": []}]}
        return value, data, row, raw

    def invented_selection(self):
        rows, payloads, infos = [], {}, []
        for number in range(139):
            module = self.m.PRIORITY_MODULE if number == 0 else "P196.W20ScalarT240.Synthetic" + str(number).zfill(3)
            _, data, row, _ = self.invented_envelope(module, ("invented raw " + str(number)).encode())
            rows.append(row)
            payloads[row["archive_path"]] = data
            infos.append(self.info(row["archive_path"], len(data)))
        return rows, payloads, infos

    def context_fixture(self):
        workspace = self.base / "synthetic-workspace"
        gate = workspace / "gate"
        gate.mkdir(parents=True)
        self.m.ROOT = gate
        self.m.__file__ = str(gate / "controller.py")
        (gate / "controller.py").write_bytes(b"synthetic reader file; not executed\n")
        (gate / "tests.py").write_bytes(b"synthetic fixture file; not executed\n")
        bindings = {}
        for name in sorted(BOUND_NAMES):
            raw = b"synthetic workflow\n" if name.endswith(".txt") else b"{}\n"
            (gate / name).write_bytes(raw)
            bindings[name] = identity(raw)
        template = b"bootstrap INPUTS_SHA256_PLACEHOLDER\n"
        cfg = {
            "schema": "p196-native218-missing139-custody-inputs-v1", "ready": True,
            "repository": self.m.REPOSITORY, "branch": self.m.READER_BRANCH,
            "workflow": self.m.WORKFLOW, "original": copy.deepcopy(self.m.ORIGINAL),
            "limits": copy.deepcopy(self.m.LIMITS),
            "publication": {
                "branch": self.m.PUBLICATION_BRANCH, "parent": self.m.PUBLICATION_PARENT,
                "parent_tree": self.m.PUBLICATION_PARENT_TREE, "owned_prefix": self.m.PUBLICATION_PREFIX,
                "original_envelopes": 139, "priority_raw_objects": 1,
                "priority_module": self.m.PRIORITY_MODULE, "create_once": True, "skip_ci": True,
            },
            "ownership": {"original_artifact_acquisitions_before_activation": 0,
                          "original_job_log_requests_before_activation": 1,
                          "first_artifact_intake_owner": "runtime_setup"},
            "controller": identity((gate / "controller.py").read_bytes()),
            "tests": identity((gate / "tests.py").read_bytes()),
            "required_synthetic_tests": 20, "bindings": bindings,
            "workflow_shape_sha256": hashlib.sha256(template).hexdigest(),
        }
        raw = encoded_json(cfg)
        (gate / "INPUTS.json").write_bytes(raw)
        workflow = workspace / self.m.WORKFLOW
        workflow.parent.mkdir(parents=True)
        workflow.write_bytes(template.replace(b"INPUTS_SHA256_PLACEHOLDER",
                                             hashlib.sha256(raw).hexdigest().encode()))
        self.m.CFG = cfg
        return workspace, gate, cfg

    def publication_fixture(self, name):
        self.reset_io(name)
        gate = self.base / (name + "-gate")
        gate.mkdir()
        self.m.ROOT = gate
        for filename in ("SELECTION.json", "ORIGINAL_RESULT.json", "INLINE_AUTHENTICATION.json",
                         "INLINE_OUTCOME_AUTHENTICATION.json", "INLINE_PUBLICATION.json",
                         "INPUTS.json", "tests.py"):
            (gate / filename).write_bytes(b"synthetic frozen copy\n")
        completed = []
        for number in range(139):
            module = self.m.PRIORITY_MODULE if number == 0 else "P196.W20ScalarT240.Publish" + str(number).zfill(3)
            completed.append({"module": module,
                              "publication_path": "envelopes/" + module + ".ORIGINAL_OBJECT.json",
                              "original_envelope": identity(("invented envelope " + str(number)).encode())})
        self.m.STATE.update(original_artifact_acquisitions=1, original_zip_opens=1,
                            completed_selected_objects=completed,
                            priority_original={"publication_path": "priority/" + self.m.PRIORITY_MODULE + ".olean.bin",
                                               "object": identity(b"invented priority raw")})
        for filename in ("ORIGINAL_RUN.json", "ORIGINAL_JOB.json", "ORIGINAL_ARTIFACT.json",
                         "ORIGINAL_ACQUISITION_LATCH.json", "ACTIVATION_BOUNDARY.json",
                         "ZIP_DIRECTORY.json", "AUTHENTICATION.json", "PRIORITY_ORIGINAL_AUTHENTICATION.json"):
            (self.m.OUT / filename).write_bytes(b"{}\n")
        return {"object_count": 139}

    def test_01_strict_json_and_exact_full_identity(self):
        m = self.m
        self.assertEqual(m.strict_json(b'{"x":1,"nested":{"y":2}}'), {"x": 1, "nested": {"y": 2}})
        for raw in (b'{"x":1,"x":2}', b'{"nested":{"x":1,"x":2}}'):
            with self.subTest(raw=raw), self.assertRaises(RuntimeError):
                m.strict_json(raw)
        data = b"synthetic identity\n"
        expected = identity(data)
        self.assertEqual(m.pin_bytes(data), expected)
        self.assertEqual(m.full_pin(expected), expected)
        self.assertEqual(m.verify_bytes(data, expected, "fixture"), expected)
        bad_pins = [
            {**expected, "extra": 0}, {k: v for k, v in expected.items() if k != "sha256"},
            {**expected, "bytes": True}, {**expected, "bytes": -1},
            {**expected, "git_blob": "g" * 40}, {**expected, "sha256": "A" * 64},
        ]
        for bad in bad_pins:
            with self.subTest(pin=bad), self.assertRaises(RuntimeError):
                m.full_pin(bad)
        for field, value in (("bytes", len(data) + 1), ("git_blob", "0" * 40), ("sha256", "0" * 64)):
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                m.verify_bytes(data, {**expected, field: value}, "fixture")

    def test_02_confined_paths_and_create_new_bytes(self):
        m = self.m
        self.assertEqual(m.relative("selected/Synthetic.ORIGINAL_OBJECT.json"),
                         "selected/Synthetic.ORIGINAL_OBJECT.json")
        for path in ("", "/", "../x", "a/../x", "a//x", "./x", "a/", "a\\x", "a:x", "a\0x"):
            with self.subTest(path=path), self.assertRaises(RuntimeError):
                m.relative(path)
        outside = self.base / "outside"
        outside.mkdir()
        (m.OUT / "escape").symlink_to(outside, target_is_directory=True)
        with self.assertRaises(RuntimeError):
            m.output_path("escape/file.bin")
        raw = b"invented immutable bytes"
        self.assertEqual(m.write_new("nested/file.bin", raw), identity(raw))
        self.assertEqual((m.OUT / "nested/file.bin").read_bytes(), raw)
        with self.assertRaises(FileExistsError):
            m.write_new("nested/file.bin", b"replacement forbidden")
        self.assertEqual((m.OUT / "nested/file.bin").read_bytes(), raw)

    def test_03_exact_zip_directory_selection_without_payload_reads(self):
        m = self.m
        selected = self.selected_metadata()
        infos = [self.info(r["archive_path"], r["declared_envelope_bytes"]) for r in selected]
        infos.append(self.info("p196-z4579-phase27-source-control/synthetic.txt", 3))
        archive = MetadataArchive(infos)
        m.STATE["original_zip"] = identity(b"synthetic ZIP metadata fixture")
        by_name, record = m.inspect_directory(archive, selected)
        self.assertEqual(len(by_name), 140)
        self.assertEqual(record["member_count"], 140)
        self.assertEqual(record["declared_total_bytes"], 99932354)
        self.assertTrue(all(not r["payload_hash_computed_in_this_directory_record"]
                            for r in record["files"]))
        self.assertEqual(archive.opened, [])
        self.assertEqual(set(r["archive_path"] for r in selected),
                         set(by_name) - {"p196-z4579-phase27-source-control/synthetic.txt"})

    def test_04_zip_metadata_rejects_unsafe_or_unbounded_members(self):
        m = self.m
        selected = self.selected_metadata()
        original = [self.info(r["archive_path"], r["declared_envelope_bytes"]) for r in selected]
        def field(name, value):
            return lambda rows: setattr(rows[0], name, value)
        mutations = [
            ("duplicate", lambda rows: rows.append(copy.copy(rows[0]))),
            ("traversal", field("filename", "../escape")),
            ("outside", field("filename", "unowned/entry")),
            ("control", field("filename", "p196-z4579-phase27-source-control/a\nb")),
            ("directory", field("external_attr", (stat.S_IFDIR | 0o755) << 16)),
            ("symlink", field("external_attr", (stat.S_IFLNK | 0o777) << 16)),
            ("encrypted", field("flag_bits", 1)),
            ("compression", field("compress_type", zipfile.ZIP_BZIP2)),
            ("negative-size", field("file_size", -1)),
            ("oversized-member", field("file_size", m.LIMITS["member_bytes"] + 1)),
            ("compressed-bound", field("compress_size", m.ORIGINAL["artifact_bytes"] + 1)),
            ("selected-size", field("file_size", original[0].file_size + 1)),
            ("missing-selected", lambda rows: rows.pop()),
        ]
        m.STATE["original_zip"] = identity(b"synthetic archive")
        for label, mutate in mutations:
            infos = [copy.copy(row) for row in original]
            mutate(infos)
            with self.subTest(label=label), self.assertRaises(RuntimeError):
                m.inspect_directory(MetadataArchive(infos), selected)
        with mock.patch.dict(m.LIMITS, {"zip_members": 138}), self.assertRaises(RuntimeError):
            m.inspect_directory(MetadataArchive(original), selected)
        with mock.patch.dict(m.LIMITS, {"total_declared_uncompressed_bytes": 99932350}), \
             self.assertRaises(RuntimeError):
            m.inspect_directory(MetadataArchive(original), selected)
        with self.assertRaises(RuntimeError):
            m.inspect_directory(MetadataArchive(original), selected[:-1])

    def test_05_exact_actual139_selection_and19_inline_exclusions(self):
        m = self.m
        selected = m.bind_selection()
        self.assertEqual(len(selected), 139)
        self.assertEqual(selected[0]["module"], m.PRIORITY_MODULE)
        self.assertEqual(selected[0]["original_object"]["git_blob"], "72b44a63ada94d1a010504deac987aabcefda269")
        self.assertEqual(sum(r["declared_envelope_bytes"] for r in selected), 99932351)
        self.assertEqual(sum(r["original_object"]["bytes"] for r in selected), 324162736)
        inline = {r["module"] for r in self.bindings["SELECTION.json"]["excluded_inline"]}
        self.assertEqual(len(inline), 19)
        self.assertFalse(inline.intersection(r["module"] for r in selected))
        self.assertEqual([r["module"] for r in selected],
                         [r["module"] for r in self.bindings["SELECTION.json"]["selected"]])
        self.assertTrue(all(r["envelope_git_blob"] is None and r["envelope_sha256"] is None for r in selected))
        self.assertEqual(m.STATE["selection_authenticated"]["original_failures"], 5)
        self.assertEqual(m.STATE["selection_authenticated"]["original_blocks"], 55)
        self.assertEqual(m.STATE["selection_authenticated"]["new_original_artifact_requests"], 0)

    def test_06_selection_rejects_widening_reordering_or_invented_identity(self):
        m = self.m
        def setrow(field, value):
            return lambda b: b["SELECTION.json"]["selected"][0].__setitem__(field, value)
        mutations = [
            ("widen", lambda b: b["SELECTION.json"]["selected"].append(
                copy.deepcopy(b["SELECTION.json"]["selected"][-1]))),
            ("narrow", lambda b: b["SELECTION.json"]["selected"].pop()),
            ("reorder", lambda b: b["SELECTION.json"]["selected"].reverse()),
            ("selection-index", setrow("selection_index", 1)),
            ("original-index", setrow("original_result_subject_index", 0)),
            ("invented-git", setrow("envelope_git_blob", "0" * 40)),
            ("invented-sha", setrow("envelope_sha256", "0" * 64)),
            ("path", setrow("archive_relative_envelope_path", "p196-z4579-phase27-source-evidence/other.json")),
            ("size", setrow("declared_envelope_bytes", 122175)),
            ("cost", lambda b: b["SELECTION.json"]["selected"][0]["execution"].__setitem__("elapsed_seconds", 0)),
            ("source", lambda b: b["SELECTION.json"]["selected"][0]["source"].__setitem__("git_blob", "0" * 40)),
            ("object", lambda b: b["SELECTION.json"]["selected"][0]["original_object"].__setitem__("sha256", "0" * 64)),
            ("inline-widen", lambda b: b["SELECTION.json"]["excluded_inline"][0].__setitem__("read_from_artifact", True)),
            ("inline-missing", lambda b: b["SELECTION.json"]["excluded_inline"].pop()),
        ]
        for label, mutate in mutations:
            m.BINDINGS = copy.deepcopy(self.bindings)
            mutate(m.BINDINGS)
            with self.subTest(label=label), self.assertRaises(RuntimeError):
                m.bind_selection()

    def test_07_selection_authentication_chain_and_failure_history(self):
        m = self.m
        def mutate_retention(b):
            row = next(r for r in b["INLINE_RETENTION.json"]["files"] if r["path"] == "RESULT.original.json")
            row["bytes"] += 1
        def remove_inline_record(b):
            rows = b["INLINE_RECORDS.json"]["records"]
            number = next(i for i, r in enumerate(rows) if r["kind"] == "original_object_envelope")
            rows.pop(number)
        mutations = [
            ("controller", lambda b: b["INLINE_OUTCOME_AUTHENTICATION.json"]["source_binding"]["controller"].__setitem__("bytes", 1)),
            ("inline-index", lambda b: b["INLINE_OUTCOME_AUTHENTICATION.json"]["inline_index"].__setitem__("sha256", "0" * 64)),
            ("publication-commit", lambda b: b["INLINE_PUBLICATION.json"].__setitem__("commit", "0" * 40)),
            ("publication-boundary", lambda b: b["INLINE_PUBLICATION.json"].__setitem__("modified_paths", 1)),
            ("retention", mutate_retention),
            ("inline-failure", lambda b: b["INLINE_AUTHENTICATION.json"].__setitem__("failures", 1)),
            ("inline-record", remove_inline_record),
            ("old-recompile", lambda b: b["ORIGINAL_RESULT.json"].__setitem__("old_source_compiles", 1)),
            ("failed-history", lambda b: b["SELECTION.json"]["excluded_failed_or_blocked"].pop()),
        ]
        for label, mutate in mutations:
            m.BINDINGS = copy.deepcopy(self.bindings)
            mutate(m.BINDINGS)
            with self.subTest(label=label), self.assertRaises(RuntimeError):
                m.bind_selection()
        m.BINDINGS = copy.deepcopy(self.bindings)
        m.CFG = copy.deepcopy(self.config)
        m.CFG["bindings"]["ORIGINAL_RESULT.json"]["sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            m.bind_selection()

    def test_08_frozen_context_identity_limits_and_rerun_boundary(self):
        m = self.m
        workspace, gate, cfg = self.context_fixture()
        with mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": str(workspace)}):
            m.validate_context()
            self.assertEqual(set(m.BINDINGS), BOUND_NAMES)
            for field, value in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_EVENT_NAME", "workflow_dispatch"),
                                 ("GITHUB_REPOSITORY", "other/repo"), ("GITHUB_REF", "refs/heads/main"),
                                 ("GITHUB_SHA", "not-a-sha"), ("GITHUB_RUN_ID", str(m.ORIGINAL["run_id"]))):
                with self.subTest(field=field), mock.patch.dict(os.environ, {field: value}), \
                     self.assertRaises(RuntimeError):
                    m.validate_context()
            for field, value in (("ready", False), ("required_synthetic_tests", 19)):
                m.CFG = copy.deepcopy(cfg)
                m.CFG[field] = value
                with self.subTest(field=field), self.assertRaises(RuntimeError):
                    m.validate_context()
            m.CFG = copy.deepcopy(cfg)
            m.CFG["limits"]["zip_members"] += 1
            with self.assertRaises(RuntimeError):
                m.validate_context()
            m.CFG = copy.deepcopy(cfg)
            for filename in ("controller.py", "tests.py", "SELECTION.json"):
                path = gate / filename
                before = path.read_bytes()
                path.write_bytes(before + b" ")
                with self.subTest(filename=filename), self.assertRaises(RuntimeError):
                    m.validate_context()
                path.write_bytes(before)
            m.validate_context()

    def test_09_invented_envelope_roundtrip_full_provenance(self):
        value, data, selected, raw = self.invented_envelope()
        checked, decoded = self.m.authenticate_envelope(data, selected)
        self.assertEqual(decoded, raw)
        self.assertEqual(checked["original_envelope"], identity(data))
        self.assertEqual(checked["original_object"], identity(raw))
        self.assertEqual(checked["source"], value["source"])
        self.assertEqual(checked["execution"], value["execution"])
        self.assertEqual(checked["original_axioms"], selected["axioms"])
        self.assertTrue(checked["bounded_gzip_verified"])
        self.assertTrue(checked["raw_object_identity_verified"])
        self.assertFalse(checked["raw_object_installed"])
        self.assertFalse(checked["canonical_acceptance"])

    def test_10_envelope_provenance_flags_size_and_compressed_identity(self):
        m = self.m
        value, data, selected, _ = self.invented_envelope()
        mutations = [
            ("schema", lambda v: v.__setitem__("schema", "other")),
            ("module", lambda v: v.__setitem__("module", "P196.W20ScalarT240.Other")),
            ("source", lambda v: v["source"].__setitem__("sha256", "0" * 64)),
            ("execution", lambda v: v["execution"].__setitem__("elapsed_seconds", 8.0)),
            ("object", lambda v: v["original_object"].__setitem__("git_blob", "0" * 40)),
            ("encoding", lambda v: v.__setitem__("encoding", "base64")),
            ("recompiled", lambda v: v.__setitem__("old_object_recompiled", True)),
            ("accepted", lambda v: v.__setitem__("canonical_acceptance", True)),
            ("qualification", lambda v: v.__setitem__("inherited_research_distribution_qualification_preserved", False)),
            ("integer-false", lambda v: v.__setitem__("canonical_acceptance", 0)),
            ("extra-field", lambda v: v.__setitem__("extra", 0)),
            ("missing-field", lambda v: v.pop("execution")),
            ("compressed-length", lambda v: v.__setitem__("compressed_bytes", v["compressed_bytes"] + 1)),
            ("compressed-digest", lambda v: v.__setitem__("compressed_sha256", "0" * 64)),
            ("zero-compressed-length", lambda v: v.__setitem__("compressed_bytes", 0)),
            ("noncanonical-base64", lambda v: v.__setitem__("data", v["data"] + "\n")),
        ]
        for label, mutate in mutations:
            altered = copy.deepcopy(value)
            mutate(altered)
            raw = encoded_json(altered)
            row = {**selected, "declared_envelope_bytes": len(raw)}
            with self.subTest(label=label), self.assertRaises((RuntimeError, ValueError)):
                m.authenticate_envelope(raw, row)
        with self.assertRaises(RuntimeError):
            m.authenticate_envelope(data, {**selected, "declared_envelope_bytes": len(data) + 1})
        with mock.patch.dict(m.LIMITS, {"envelope_bytes": len(data) - 1}), self.assertRaises(RuntimeError):
            m.authenticate_envelope(data, selected)
        _, empty_data, empty_row, _ = self.invented_envelope(raw=b"")
        with self.assertRaises(RuntimeError):
            m.authenticate_envelope(empty_data, empty_row)

    def test_11_bounded_gzip_raw_pin_overflow_truncation_and_concatenation(self):
        m = self.m
        raw = b"synthetic bounded raw content " * 13
        compressed = gzip.compress(raw, mtime=0)
        expected = identity(raw)
        self.assertEqual(m.bounded_gzip(compressed, expected), raw)
        for field, value in (("bytes", len(raw) - 1), ("bytes", len(raw) + 1),
                             ("git_blob", "0" * 40), ("sha256", "0" * 64)):
            with self.subTest(field=field, value=value), self.assertRaises(RuntimeError):
                m.bounded_gzip(compressed, {**expected, field: value})
        with self.assertRaises(RuntimeError):
            m.bounded_gzip(compressed + gzip.compress(b"x", mtime=0), expected)
        with self.assertRaises((EOFError, gzip.BadGzipFile)):
            m.bounded_gzip(compressed[:-8], expected)
        with self.assertRaises(gzip.BadGzipFile):
            m.bounded_gzip(b"not a gzip stream", expected)

    def test_12_first_acquisition_latch_one_stream_and_exact_readback(self):
        m = self.m
        raw = b"synthetic ZIP transport; no archive is opened"
        m.ORIGINAL = {**self.original_original, "artifact_bytes": len(raw),
                      "artifact_sha256": hashlib.sha256(raw).hexdigest()}
        opener = mock.Mock()
        opener.open.return_value = FakeResponse(raw)
        with mock.patch.object(m.urllib.request, "build_opener", return_value=opener), \
             contextlib.redirect_stdout(io.StringIO()):
            path = m.acquire_once()
            self.assertEqual(path.read_bytes(), raw)
            self.assertEqual(m.STATE["original_artifact_acquisitions"], 1)
            self.assertEqual(m.STATE["original_zip"], identity(raw))
            self.assertEqual(m.STATE["download_bytes_observed"], len(raw))
            latch = m.strict_json((m.OUT / "ORIGINAL_ACQUISITION_LATCH.json").read_bytes())
            self.assertEqual(latch["original_artifact_acquisitions"], 1)
            self.assertEqual(latch["original"], m.ORIGINAL)
            with self.assertRaises(RuntimeError):
                m.acquire_once()
        self.assertEqual(opener.open.call_count, 1)
        request = opener.open.call_args.args[0]
        self.assertEqual(request.full_url, "https://api.github.com/repos/" + m.REPOSITORY
                         + "/actions/artifacts/" + str(m.ORIGINAL["artifact_id"]) + "/zip")

    def test_13_failed_acquisition_keeps_latch_partial_bytes_and_no_retry(self):
        m = self.m
        cases = ("transport-before", "http", "partial", "wrong-whole-hash", "overflow")
        for label in cases:
            self.reset_io("download-" + label)
            raw = b"synthetic complete archive"
            m.ORIGINAL = {**self.original_original, "artifact_bytes": len(raw),
                          "artifact_sha256": hashlib.sha256(raw).hexdigest()}
            opener = mock.Mock()
            if label == "transport-before":
                opener.open.side_effect = urllib.error.URLError("invented failure")
            elif label == "http":
                opener.open.side_effect = urllib.error.HTTPError("https://invalid.example", 429,
                                                                 "invented refusal", {}, None)
            elif label == "partial":
                opener.open.return_value = FakeResponse(b"partial", error_after_first=True)
            elif label == "wrong-whole-hash":
                opener.open.return_value = FakeResponse(raw)
                m.ORIGINAL["artifact_sha256"] = "0" * 64
            else:
                opener.open.return_value = FakeResponse(raw)
            limits = {"archive_bytes": 7} if label == "overflow" else {}
            with self.subTest(label=label), mock.patch.dict(m.LIMITS, limits), \
                 mock.patch.object(m.urllib.request, "build_opener", return_value=opener), \
                 contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(RuntimeError):
                    m.acquire_once()
                self.assertEqual(m.STATE["original_artifact_acquisitions"], 1)
                self.assertTrue((m.OUT / "ORIGINAL_ACQUISITION_LATCH.json").is_file())
                if label == "partial":
                    self.assertEqual((m.OUT / "original.zip").read_bytes(), b"partial")
                    self.assertEqual(m.STATE["download_bytes_observed"], 7)
                if label == "wrong-whole-hash":
                    self.assertEqual((m.OUT / "original.zip").read_bytes(), raw)
                if label == "overflow":
                    self.assertEqual((m.OUT / "original.zip").read_bytes(), raw[:8])
                with self.assertRaises(RuntimeError):
                    m.acquire_once()
            self.assertEqual(opener.open.call_count, 1)

    def test_14_api_operation_allowlist_http_errors_and_no_retry(self):
        m = self.m
        opener = mock.Mock()
        opener.open.return_value = FakeResponse(b'{"ok":true}')
        with mock.patch.object(m.urllib.request, "build_opener", return_value=opener):
            self.assertEqual(m.api_json("/git/commits/" + "1" * 40), {"ok": True})
        self.assertEqual(opener.open.call_count, 1)
        post_opener = mock.Mock()
        post_opener.open.return_value = FakeResponse(b'{"created":true}', status=201)
        m.LAST_POST = time.monotonic()
        with mock.patch.object(m.urllib.request, "build_opener", return_value=post_opener), \
             mock.patch.object(m.time, "sleep"):
            self.assertEqual(m.api_json("/git/blobs", "POST", {"encoding": "base64", "content": "eA=="}),
                             {"created": True})
        self.assertEqual(post_opener.open.call_count, 1)
        self.assertEqual(post_opener.open.call_args.args[0].get_method(), "POST")
        self.assertEqual(json.loads(post_opener.open.call_args.args[0].data),
                         {"encoding": "base64", "content": "eA=="})
        with mock.patch.object(m.urllib.request, "build_opener", side_effect=AssertionError("denied before I/O")):
            for path, method, body, absent in (
                ("/git/ref/heads/main", "GET", None, False),
                ("/git/refs", "PATCH", {}, False),
                ("/git/refs", "DELETE", {}, False),
                ("/actions/artifacts/" + str(m.ORIGINAL["artifact_id"]) + "/zip", "GET", None, False),
                ("/actions/runs/1", "GET", None, False),
                ("/git/commits/" + "1" * 40, "GET", None, True),
                ("/git/blobs", "POST", None, False),
                ("https://other.example", "GET", None, False),
            ):
                with self.subTest(path=path, method=method), self.assertRaises(RuntimeError):
                    m.api_json(path, method, body, absent)
        for label, error in (
            ("http", urllib.error.HTTPError("https://invalid.example", 429, "invented", {}, None)),
            ("transport", urllib.error.URLError("invented")),
        ):
            fake = mock.Mock()
            fake.open.side_effect = error
            with self.subTest(label=label), mock.patch.object(m.urllib.request, "build_opener", return_value=fake), \
                 self.assertRaises(RuntimeError):
                m.api_json("/git/commits/" + "1" * 40)
            self.assertEqual(fake.open.call_count, 1)
        fake = mock.Mock()
        fake.open.side_effect = urllib.error.HTTPError("https://invalid.example", 404, "invented", {}, None)
        with mock.patch.object(m.urllib.request, "build_opener", return_value=fake):
            self.assertIsNone(m.api_json("/git/ref/heads/" + m.PUBLICATION_BRANCH, absent_ok=True))
        self.assertEqual(fake.open.call_count, 1)

    def test_15_git_blob_complete_readback_and_corruption_rejection(self):
        m = self.m
        raw = b"invented publication blob"
        pin = identity(raw)
        valid = {"sha": pin["git_blob"], "size": len(raw), "encoding": "base64",
                 "content": base64.b64encode(raw).decode()}
        calls = []
        def good(path, method="GET", body=None, absent_ok=False):
            calls.append((path, method, copy.deepcopy(body), absent_ok))
            if method == "POST":
                self.assertEqual(path, "/git/blobs")
                self.assertEqual(body, {"content": base64.b64encode(raw).decode(), "encoding": "base64"})
                return {"sha": pin["git_blob"]}
            self.assertEqual(path, "/git/blobs/" + pin["git_blob"])
            return {**valid, "content": valid["content"][:4] + "\n " + valid["content"][4:]}
        with mock.patch.object(m, "api_json", side_effect=good):
            self.assertEqual(m.git_blob_publish(raw), pin)
        self.assertEqual(len(calls), 2)
        for field, value in (("sha", "0" * 40), ("size", len(raw) + 1), ("encoding", "utf-8"),
                             ("content", base64.b64encode(b"changed").decode()), ("content", "***")):
            altered = {**valid, field: value}
            with self.subTest(field=field), mock.patch.object(m, "api_json",
                    side_effect=[{"sha": pin["git_blob"]}, altered]), self.assertRaises((RuntimeError, ValueError)):
                m.git_blob_publish(raw)
        with mock.patch.object(m, "api_json", return_value={"sha": "0" * 40}) as api, \
             self.assertRaises(RuntimeError):
            m.git_blob_publish(raw)
        self.assertEqual(api.call_count, 1)
        with mock.patch.dict(m.LIMITS, {"envelope_bytes": len(raw) - 1}), \
             mock.patch.object(m, "api_json", side_effect=AssertionError("bound before write")), \
             self.assertRaises(RuntimeError):
                m.git_blob_publish(raw)

    def test_16_complete_raw_trees_exact_delta_and_absent_prefix(self):
        m = self.m
        leaf_pin = identity(b"synthetic leaf")
        leaf = {"path": "leaf.bin", "type": "blob", "mode": "100644",
                "sha": leaf_pin["git_blob"], "size": leaf_pin["bytes"]}
        tree_id = "1" * 40
        valid = {"sha": tree_id, "truncated": False, "tree": [leaf]}
        with mock.patch.object(m, "api_json", return_value=valid) as api:
            self.assertEqual(m.git_tree(tree_id)["leaf.bin"], leaf)
            self.assertEqual(m.git_tree(tree_id)["leaf.bin"], leaf)
        self.assertEqual(api.call_count, 1)
        bads = [
            {**valid, "truncated": True}, {**valid, "sha": "2" * 40},
            {**valid, "tree": [leaf, leaf]},
            {**valid, "tree": [{**leaf, "path": "a/b"}]},
        ]
        for bad in bads:
            m.TREE_CACHE = {}
            with mock.patch.object(m, "api_json", return_value=bad), self.assertRaises(RuntimeError):
                m.git_tree(tree_id)
        before, after, old_sub, new_sub = ("1" * 40, "2" * 40, "3" * 40, "4" * 40)
        added_pin = identity(b"new synthetic leaf")
        added = {"path": "new.bin", "type": "blob", "mode": "100644",
                 "sha": added_pin["git_blob"], "size": added_pin["bytes"]}
        tables = {
            before: {"keep.bin": {**leaf, "path": "keep.bin"},
                     "owned": {"path": "owned", "type": "tree", "mode": "040000", "sha": old_sub}},
            after: {"keep.bin": {**leaf, "path": "keep.bin"},
                    "owned": {"path": "owned", "type": "tree", "mode": "040000", "sha": new_sub}},
            old_sub: {"old.bin": {**leaf, "path": "old.bin"}},
            new_sub: {"old.bin": {**leaf, "path": "old.bin"}, "new.bin": added},
        }
        expected = [{"path": "owned/new.bin", "status": "added", **added_pin}]
        with mock.patch.object(m, "git_tree", side_effect=lambda sha: tables[sha]):
            delta = m.check_tree_delta(before, after, expected)
            self.assertEqual(len(delta["changes"]), 1)
            self.assertEqual(delta["changes"][0]["path"], "owned/new.bin")
            m.require_absent_prefix(before, "owned/fresh-prefix")
            with self.assertRaises(RuntimeError):
                m.require_absent_prefix(before, "owned/old.bin")
            with self.assertRaises(RuntimeError):
                m.require_absent_prefix(before, "owned")
        mutations = [
            lambda t: t[new_sub]["new.bin"].__setitem__("mode", "100755"),
            lambda t: t[new_sub]["new.bin"].__setitem__("size", added_pin["bytes"] + 1),
            lambda t: t[new_sub]["new.bin"].__setitem__("sha", "0" * 40),
            lambda t: t[after]["keep.bin"].__setitem__("sha", "0" * 40),
            lambda t: t[new_sub].pop("new.bin"),
        ]
        for mutate in mutations:
            altered = copy.deepcopy(tables)
            mutate(altered)
            with mock.patch.object(m, "git_tree", side_effect=lambda sha, t=altered: t[sha]), \
                 self.assertRaises(RuntimeError):
                m.check_tree_delta(before, after, expected)
        with self.assertRaises(RuntimeError):
            m.check_tree_delta(before, after, expected + expected)
        changed_tables = copy.deepcopy(tables)
        replacement = identity(b"replacement synthetic old leaf")
        changed_tables[new_sub]["old.bin"].update(sha=replacement["git_blob"], size=replacement["bytes"])
        changed_expected = expected + [{"path": "owned/old.bin", "status": "modified",
                                        **replacement, "before_git_blob": "0" * 40}]
        with mock.patch.object(m, "git_tree", side_effect=lambda sha: changed_tables[sha]):
            with self.assertRaises(RuntimeError):
                m.check_tree_delta(before, after, changed_expected)
            changed_expected[-1]["before_git_blob"] = leaf_pin["git_blob"]
            self.assertEqual(len(m.check_tree_delta(before, after, changed_expected)["changes"]), 2)

    def test_17_incomplete_publication_existing_ref_and_lease_refused(self):
        m = self.m
        base = {"original_artifact_acquisitions": 1, "original_zip_opens": 1,
                "reference_create_attempts": 0, "completed_selected_objects": [{} for _ in range(139)]}
        for label, change, authentication in (
            ("count", {}, {"object_count": 138}),
            ("partial", {"completed_selected_objects": [{} for _ in range(138)]}, {"object_count": 139}),
            ("acquisition", {"original_artifact_acquisitions": 0}, {"object_count": 139}),
            ("zip", {"original_zip_opens": 0}, {"object_count": 139}),
            ("ref-retry", {"reference_create_attempts": 1}, {"object_count": 139}),
        ):
            m.STATE = {**copy.deepcopy(base), **change}
            with self.subTest(label=label), \
                 mock.patch.object(m, "api_json", side_effect=AssertionError("refused before API")), \
                 self.assertRaises(RuntimeError):
                m.publish_complete(authentication)
        m.STATE = copy.deepcopy(base)
        with mock.patch.object(m, "api_json", return_value={"object": {"sha": "0" * 40}}) as api, \
             self.assertRaises(RuntimeError):
            m.publish_complete({"object_count": 139})
        self.assertEqual(api.call_count, 1)
        m.STATE = copy.deepcopy(base)
        with mock.patch.object(m, "api_json",
                side_effect=[{"object": {"sha": os.environ["GITHUB_SHA"]}}, {"object": {"sha": "f" * 40}}]) as api, \
             self.assertRaises(RuntimeError):
            m.publish_complete({"object_count": 139})
        self.assertEqual(api.call_count, 2)
        authentication = self.publication_fixture("publication-unowned-path")
        m.STATE["completed_selected_objects"][0]["publication_path"] = "../escape.json"
        with mock.patch.object(m, "api_json",
                side_effect=[{"object": {"sha": os.environ["GITHUB_SHA"]}}, None]) as api, \
             mock.patch.object(m, "git_blob_publish", side_effect=identity), \
             self.assertRaises(RuntimeError):
            m.publish_complete(authentication)
        self.assertEqual(api.call_count, 2)
        self.assertEqual(m.STATE["reference_create_attempts"], 0)

    def test_18_exact158_leaf_publication_fixed_ref_and_unknown_create_latch(self):
        m = self.m
        for mode in ("success", "unknown-create"):
            authentication = self.publication_fixture("publication-" + mode)
            state = {"ref": None, "commit_body": None, "tree_body": None, "calls": [], "boundary": None}
            tree_sha, commit_sha = "b" * 40, "c" * 40
            def api(path, method="GET", body=None, absent_ok=False):
                state["calls"].append((path, method, copy.deepcopy(body), absent_ok))
                if method == "GET" and path == "/git/ref/heads/" + m.READER_BRANCH:
                    return {"object": {"sha": os.environ["GITHUB_SHA"]}}
                if method == "GET" and path == "/git/ref/heads/" + m.PUBLICATION_BRANCH:
                    return copy.deepcopy(state["ref"])
                if method == "POST" and path == "/git/trees":
                    self.assertEqual(body["base_tree"], m.PUBLICATION_PARENT_TREE)
                    self.assertEqual(len(body["tree"]), 158)
                    self.assertEqual(len({r["path"] for r in body["tree"]}), 158)
                    self.assertTrue(all(r["path"].startswith(m.PUBLICATION_PREFIX + "/")
                                        and r["mode"] == "100644" and r["type"] == "blob"
                                        for r in body["tree"]))
                    state["tree_body"] = copy.deepcopy(body)
                    return {"sha": tree_sha}
                if method == "POST" and path == "/git/commits":
                    self.assertEqual(body["tree"], tree_sha)
                    self.assertEqual(body["parents"], [m.PUBLICATION_PARENT])
                    self.assertIn("[skip ci]", body["message"])
                    state["commit_body"] = copy.deepcopy(body)
                    return {"sha": commit_sha}
                if method == "GET" and path == "/git/commits/" + commit_sha:
                    return {"sha": commit_sha, "tree": {"sha": tree_sha},
                            "parents": [{"sha": m.PUBLICATION_PARENT}],
                            "message": state["commit_body"]["message"]}
                if method == "POST" and path == "/git/refs":
                    self.assertEqual(body, {"ref": "refs/heads/" + m.PUBLICATION_BRANCH, "sha": commit_sha})
                    if mode == "unknown-create":
                        raise RuntimeError("invented transport outcome unknown; no retry")
                    state["ref"] = {"ref": body["ref"], "object": {"type": "commit", "sha": commit_sha}}
                    return copy.deepcopy(state["ref"])
                raise AssertionError("unexpected synthetic publication API: " + method + " " + path)
            def boundary(before, after, expected):
                self.assertEqual((before, after), (m.PUBLICATION_PARENT_TREE, tree_sha))
                self.assertEqual(len(expected), 158)
                self.assertTrue(all(r["status"] == "added" and
                                    r["path"].startswith(m.PUBLICATION_PREFIX + "/") for r in expected))
                self.assertEqual(len({r["path"] for r in expected}), 158)
                state["boundary"] = copy.deepcopy(expected)
                return {"walks": [], "changes": copy.deepcopy(expected)}
            with self.subTest(mode=mode), mock.patch.object(m, "api_json", side_effect=api), \
                 mock.patch.object(m, "git_blob_publish", side_effect=identity), \
                 mock.patch.object(m, "check_tree_delta", side_effect=boundary), \
                 contextlib.redirect_stdout(io.StringIO()):
                if mode == "success":
                    receipt = m.publish_complete(authentication)
                    self.assertEqual(receipt["status"], "PUBLISHED_CREATE_ONCE_EXACT_REFERENCE_READBACK")
                    self.assertEqual(receipt["added_paths"], 158)
                    self.assertEqual(receipt["modified_paths"], 0)
                    self.assertEqual(receipt["deleted_paths"], 0)
                    self.assertEqual(receipt["force_or_update_requests"], 0)
                    self.assertEqual(receipt["reference_create_requests"], 1)
                    self.assertEqual(receipt["standalone_priority_raw_objects"], 1)
                else:
                    with self.assertRaises(RuntimeError):
                        m.publish_complete(authentication)
                    self.assertNotIn("publication", m.STATE)
                    self.assertTrue((m.OUT / "PUBLICATION_BOUNDARY.json").is_file())
                self.assertEqual(m.STATE["reference_create_attempts"], 1)
                count = len(state["calls"])
                with self.assertRaises(RuntimeError):
                    m.publish_complete(authentication)
                self.assertEqual(len(state["calls"]), count)
            posts = [(p, b) for p, method, b, _ in state["calls"] if method == "POST"]
            self.assertEqual([p for p, _ in posts], ["/git/trees", "/git/commits", "/git/refs"])
            self.assertEqual(sum(p == "/git/refs" for p, _ in posts), 1)
            manifest = m.strict_json((m.OUT / "MANIFEST.json").read_bytes())
            self.assertEqual(manifest["files_before_self"], 157)
            self.assertEqual(manifest["total_files_including_self"], 158)
            self.assertEqual(sum(r["kind"] == "exact-original-envelope" for r in manifest["files"]), 139)
            self.assertTrue(all(r["path"] != "original.zip" for r in manifest["files"]))

    def test_19_phase27_raw_survives_later_envelope_failure(self):
        m = self.m
        selected, payloads, infos = self.invented_selection()
        second = selected[1]["archive_path"]
        altered = m.strict_json(payloads[second])
        altered["source"]["git_blob"] = "0" * 40
        payloads[second] = encoded_json(altered)
        self.assertEqual(len(payloads[second]), selected[1]["declared_envelope_bytes"])
        archive = MetadataArchive(infos, payloads)
        m.STATE["original_artifact_acquisitions"] = 1
        m.STATE["original_zip"] = identity(b"synthetic mocked ZIP")
        publications = []
        def publish(data):
            publications.append(data)
            return identity(data)
        with mock.patch.object(m.zipfile, "ZipFile", return_value=archive) as opened, \
             mock.patch.object(m, "git_blob_publish", side_effect=publish), \
             contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(RuntimeError):
                m.extract_and_preserve(m.OUT / "invented.zip", selected)
            self.assertEqual(m.STATE["original_zip_opens"], 1)
            self.assertEqual(len(m.STATE["completed_selected_objects"]), 1)
            self.assertEqual(m.STATE["selected_member_reads_started"],
                             [selected[0]["archive_path"], selected[1]["archive_path"]])
            raw_path = m.OUT / ("priority/" + m.PRIORITY_MODULE + ".olean.bin")
            self.assertEqual(raw_path.read_bytes(), b"invented raw 0")
            self.assertEqual(m.STATE["priority_original"]["standalone_git_blob_readback"], identity(b"invented raw 0"))
            self.assertFalse(m.STATE["priority_original"]["raw_object_installed"])
            self.assertTrue(m.STATE["priority_original"]["scope_completion_independent"])
            self.assertEqual(publications[0], b"invented raw 0")
            self.assertEqual(publications[1], payloads[selected[0]["archive_path"]])
            self.assertEqual(len(publications), 2)
            second_saved = m.OUT / ("selected/" + selected[1]["module"] + ".ORIGINAL_OBJECT.json")
            self.assertEqual(second_saved.read_bytes(), payloads[second])
            progress = m.strict_json((m.OUT / "SELECTED_PROGRESS.json").read_bytes())
            self.assertEqual(progress["completed_objects"], 1)
            self.assertEqual(progress["expected_objects"], 139)
            self.assertEqual(progress["status"], "INCOMPLETE_UNTIL_ALL_139_VERIFIED")
            with self.assertRaises(RuntimeError):
                m.extract_and_preserve(m.OUT / "invented.zip", selected)
        self.assertEqual(opened.call_count, 1)
        self.assertEqual(archive.opened, [selected[0]["archive_path"], selected[1]["archive_path"]])

    def test_20_priority_order_corruption_and_member_overflow_are_retained(self):
        m = self.m
        for label in ("wrong-order", "priority-provenance", "overflow", "truncated"):
            self.reset_io("extract-" + label)
            selected, payloads, infos = self.invented_selection()
            first_path = selected[0]["archive_path"]
            if label == "wrong-order":
                selected[0], selected[1] = selected[1], selected[0]
            elif label == "priority-provenance":
                bad = m.strict_json(payloads[first_path])
                bad["source"]["git_blob"] = "0" * 40
                payloads[first_path] = encoded_json(bad)
            elif label == "overflow":
                payloads[first_path] += b"x"
            else:
                payloads[first_path] = payloads[first_path][:-1]
            archive = MetadataArchive(infos, payloads)
            m.STATE["original_artifact_acquisitions"] = 1
            m.STATE["original_zip"] = identity(b"synthetic mocked ZIP")
            with self.subTest(label=label), mock.patch.object(m.zipfile, "ZipFile", return_value=archive) as opened, \
                 mock.patch.object(m, "git_blob_publish", side_effect=AssertionError("invalid priority cannot publish")), \
                 contextlib.redirect_stdout(io.StringIO()), self.assertRaises(RuntimeError):
                m.extract_and_preserve(m.OUT / "invented.zip", selected)
            self.assertEqual(opened.call_count, 1)
            self.assertEqual(m.STATE["original_zip_opens"], 1)
            self.assertEqual(m.STATE["completed_selected_objects"], [])
            self.assertNotIn("priority_original", m.STATE)
            self.assertFalse((m.OUT / "priority").exists())
            self.assertEqual(len(archive.opened), 0 if label == "wrong-order" else 1)
            if label == "priority-provenance":
                saved = m.OUT / ("selected/" + m.PRIORITY_MODULE + ".ORIGINAL_OBJECT.json")
                self.assertEqual(saved.read_bytes(), payloads[first_path])

class StopOnTimeoutResult(unittest.TextTestResult):
    def addError(self, test, err):
        super().addError(test, err)
        if isinstance(err[1], TimeoutError):
            self.stop()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    def expired(signum, frame):
        raise TimeoutError("synthetic suite 120-second wall bound")
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(120)
    started = time.monotonic()
    output = io.StringIO()
    result = None
    report = {
        "schema": "p196-native218-missing139-custody-synthetic-fixtures-v1",
        "status": "SETUP_STARTED", "required_tests": REQUIRED_TESTS,
        "controller": CONTROLLER_PIN,
        "limits": {"address_space_bytes": 2147483648, "cpu_seconds": 120, "wall_seconds": 120},
        "real_network_permitted": False, "invented_payloads_only": True,
        "original_artifact_requests": 0, "original_job_log_requests": 0,
        "original_payload_decodes": 0, "subject_invocations": 0,
        "real_Git_mutations": 0,
    }
    try:
        names = unittest.defaultTestLoader.getTestCaseNames(ReaderFixtures)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ReaderFixtures)
        report["test_names"] = names
        report["collected_tests"] = suite.countTestCases()
        if len(names) != REQUIRED_TESTS or suite.countTestCases() != REQUIRED_TESTS:
            raise RuntimeError("exact20 synthetic cases required")
        result = unittest.TextTestRunner(stream=output, verbosity=2,
                                        resultclass=StopOnTimeoutResult).run(suite)
        passed = (result.wasSuccessful() and result.testsRun == REQUIRED_TESTS
                  and not result.skipped and not result.expectedFailures
                  and not result.unexpectedSuccesses)
        report.update(
            status="PASS" if passed else "FAIL",
            tests_run=result.testsRun, failures=len(result.failures), errors=len(result.errors),
            skipped=len(result.skipped), expected_failures=len(result.expectedFailures),
            unexpected_successes=len(result.unexpectedSuccesses),
        )
    except BaseException as exc:
        report.update(status="FAIL", setup_error_type=type(exc).__name__, setup_error=str(exc),
                      tests_run=0 if result is None else result.testsRun)
    finally:
        signal.alarm(0)
        report["elapsed_seconds"] = time.monotonic() - started
        report["complete_unittest_output"] = output.getvalue()
        destination = Path(args.report)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(encoded_json(report))
        print(output.getvalue(), end="")
        print("P196_NATIVE218_CUSTODY_SYNTHETIC20=" + report["status"], flush=True)
    return 0 if report["status"] == "PASS" else 1

if __name__ == "__main__":
    raise SystemExit(main())
