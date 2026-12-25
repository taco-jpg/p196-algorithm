"""Sixteen bounded foundation191 fixtures over already retained Git bytes.

Actual original authentication is read-only. Negative cases mutate isolated
copies. Installation-control cases use an intercepted in-memory cache with
synthetic old outputs. No archive, native tool, real cache or ledger write is
performed; only logs and confined path-test files use RUNNER_TEMP.
"""
from __future__ import annotations
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import resource
import runpy
import sys
import tempfile
import time
import unittest
from unittest import mock

HELPER_SHA256 = "09daaf0a55a4323a4781cff11d06c40d7b92886f1e23877f72db69eb42b2e659"
BASE_SHA256 = "e0f5884c84b27f2900acfe9d0d02425e3df7b3694518f3ba359306d0c2847470"
EXPECTED_TESTS = 16
MEMORY_LIMIT = 2147483648
WALL_LIMIT = 120
LEDGER = ".lake/kernel-replay-ok.json"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def byte_metadata(raw):
    return {"bytes": len(raw), "sha256": digest(raw),
            "archive_type": "regular", "source_mode": 420,
            "dereferenced_source_symlink": False}


class Foundation191Fixtures(unittest.TestCase):
    original_retained_bytes_authenticated = False
    live_changes_detected = False
    synthetic_install_cases = 0

    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ["GATE_ROOT"])
        cls.temp = checked_temp_root()
        inputs_raw = (cls.root / "INPUTS.json").read_bytes()
        require(digest(inputs_raw) == os.environ["INPUTS_SHA256"],
                "Fixture current INPUTS bytes differ")
        cls.cfg = json.loads(inputs_raw)
        helper_raw = (cls.root / "gate/foundation191.py").read_bytes()
        require(digest(helper_raw) == HELPER_SHA256
                and cls.cfg["support_files"]["gate/foundation191.py"]["sha256"] == HELPER_SHA256
                and digest((cls.root / "gate/foundation157.py").read_bytes()) == BASE_SHA256,
                "Exact reviewed foundation191/157 helper source differs")
        require(digest(Path(__file__).read_bytes())
                == cls.cfg["support_files"]["gate/test_foundation191.py"]["sha256"],
                "Fixture source is not the configured source")
        contract = cls.cfg["foundation191_fixture_contract"]
        require(contract["tests"] == EXPECTED_TESTS
                and contract["process_virtual_memory_limit_bytes"] == MEMORY_LIMIT
                and contract["command_wall_limit_seconds"] == WALL_LIMIT,
                "Fixture count or resource contract differs")
        cls.f = runpy.run_path(str(cls.root / "gate/foundation191.py"))
        cls.state = cls.f["runtime"]()
        cfg, root, gate, safe, temp, base, h = cls.state
        require(cfg == cls.cfg and root == cls.root and temp == cls.temp,
                "Producer runtime is not the current fixture configuration")
        cls.gate, cls.safe, cls.base, cls.h = gate, safe, base, h
        cls.original = cls.f["load_originals"](cls.state)
        cls.result, _ = cls.f["authenticate"](cls.original, cls.state)
        cls.original_retained_bytes_authenticated = True
        cls.before_inputs = cls.input_fingerprint()
        cls.before_live = cls.live_snapshot()

    @classmethod
    def input_fingerprint(cls):
        o = cls.original
        return digest(json_bytes({
            "cfg": cls.cfg, "records": o["records"], "prior": o["prior"]["objects"],
            "resources": o["prior"]["resources"], "outputs": o["prior"]["outputs"],
            "old_ledger": o["prior"]["ledger"], "new_ledger": o["ledger"],
            "old_ledger_raw": digest(o["prior"]["ledger_raw"]),
            "new_ledger_raw": digest(o["ledger_raw"]),
            "raw": {name: digest(raw) for name, raw in o["raw"].items()},
            "payload": {name: digest(raw) for name, raw in o["payload"].items()},
            "manifest": o["manifest"],
        }))

    @classmethod
    def live_snapshot(cls):
        repo = Path.cwd() / "lean"
        paths = set(cls.original["payload"]) | {LEDGER}
        result = {}
        for path in paths:
            raw = cls.safe["read_regular"](repo, path, missing=True)
            result[path] = None if raw is None else {"bytes": len(raw), "sha256": digest(raw)}
        return result

    @classmethod
    def tearDownClass(cls):
        cls.live_changes_detected = cls.live_snapshot() != cls.before_live
        require(cls.input_fingerprint() == cls.before_inputs,
                "A fixture mutated original in-memory evidence")
        require(not cls.live_changes_detected,
                "Live selected-output or ledger bytes changed during fixtures")

    def validate(self, original=None, h=None):
        state = self.state if h is None else self.state[:-1] + (h,)
        return self.f["authenticate"](self.original if original is None else original, state)[0]

    def variant(self):
        return copy.deepcopy(self.original)

    def test_01_actual191_scope_keys_costs_and_saved_ledger(self):
        result = self.validate()
        self.assertEqual(result["status"], "accepted34-and-authenticated-foundation191-authenticated")
        self.assertEqual(len(result["objects"]), 191)
        self.assertEqual(len(result["prior_object_resources"]), 191)
        self.assertEqual(len(result["foundation_output_files"]), 1337)
        self.assertEqual(len(result["accepted_prior_module_keys"]), 120)
        self.assertEqual(len(result["accepted_module_keys"]), 34)
        self.assertEqual(len(result["receipt_authenticated_unselected_keys"]), 7)
        self.assertEqual(result["actual_ledger_entries"], 6639)
        self.assertEqual(len(self.original["prior"]["ledger"]), 6605)
        self.assertEqual(set(self.original["ledger"]) - set(self.original["prior"]["ledger"]),
                         set(self.h["modules"]))
        for module, key in self.original["prior"]["ledger"].items():
            self.assertEqual(self.original["ledger"][module], key)
        for module in result["receipt_authenticated_unselected_keys"]:
            self.assertNotIn(module, self.original["ledger"])
        for flag in ("actual_saved_ledger_adopted", "ledger_entries_synthesized",
                     "object_keys_recomputed", "any_archive_opened_by_this_helper",
                     "compiler_or_checker_executed", "live_cache_or_ledger_modified"):
            self.assertIs(result[flag], False)
        self.assertTrue(result["original_retained_bytes_authenticated"])
        self.assertEqual(result["native_invocations"], 0)

    def test_02_pending_custody_and_wrong_immutable_locator_fail_closed(self):
        changes = (("ready", False), ("commit", "pending"), ("root", "../other"))
        for field, value in changes:
            with self.subTest(field=field):
                h = copy.deepcopy(self.h)
                if field == "ready":
                    h[field] = value
                else:
                    h["retained"][field] = value
                with self.assertRaises(RuntimeError):
                    self.f["validate_inputs"](h)

    def test_03_exact258_file_plan_pin_bounds_and_repository_paths(self):
        key = "actual-ledger.json"
        variants = ("missing", "absolute", "traversal", "oversized", "parts")
        for variant in variants:
            with self.subTest(variant=variant):
                h = copy.deepcopy(self.h)
                if variant == "missing":
                    del h["files"][key]
                elif variant == "absolute":
                    h["files"][key]["path"] = "/actual-ledger.json"
                elif variant == "traversal":
                    h["files"][key]["path"] = h["retained"]["root"] + "/../actual-ledger.json"
                elif variant == "oversized":
                    h["files"][key]["bytes"] = 32 * 1024 * 1024 + 1
                else:
                    h["files"][key]["parts"] = []
                with self.assertRaises(RuntimeError):
                    self.f["validate_inputs"](h)
        relative = self.f["relative_retained_pin"](self.h["files"][key], self.h)
        self.assertEqual(relative["path"], key)
        self.assertEqual(self.f["pin3"](relative), self.f["pin3"](self.h["files"][key]))
        self.assertEqual(len(self.h["files"]), 258)

    def test_04_original_raw_receipt_byte_changes_are_rejected(self):
        for name in ("verification.json", "resource-monitor.json", "cache-binding.json"):
            with self.subTest(name=name):
                original = self.variant()
                original["raw"][name] += b"\n"
                with self.assertRaises(self.safe["IntakeError"]):
                    self.validate(original)

    def test_05_full191_objects_sources_and_original157_records_are_bound(self):
        old = next(iter(self.original["prior"]["objects"]))
        selected = self.h["modules"][0]
        variants = ((old, "actual_object_key"), (selected, "actual_object_key"),
                    (selected, "source_sha256"))
        for module, field in variants:
            with self.subTest(module=module, field=field):
                original = self.variant()
                original["records"]["OBJECT_INVENTORY.json"][module][field] = "fixture-mismatch"
                with self.assertRaises(RuntimeError):
                    self.validate(original)
        original = self.variant()
        original["records"]["SOURCE_HASHES.json"][selected] = "0" * 64
        with self.assertRaises(RuntimeError):
            self.validate(original)

    def test_06_same_object_costs_and_four_failure_histories_are_preserved(self):
        old = next(iter(self.original["prior"]["resources"]))
        selected = self.h["modules"][0]
        for module in (old, selected):
            with self.subTest(module=module):
                original = self.variant()
                original["records"]["OBJECT_RESOURCES.json"][module][
                    "known_same_object_compile_replay_seconds"] += 1
                with self.assertRaises(RuntimeError):
                    self.validate(original)
        original = self.variant()
        original["records"]["RESOURCE_LINEAGE.json"]["failed_source_cost_histories"] = {}
        with self.assertRaises(RuntimeError):
            self.validate(original)
        original = self.variant()
        original["records"]["RESOURCE_LINEAGE.json"]["failed_source_costs_applied_to_new_objects"] = True
        with self.assertRaises(RuntimeError):
            self.validate(original)

    def test_07_exact6639_ledger_preserves6605_keys_and_seven_absences(self):
        old = next(iter(self.original["prior"]["ledger"]))
        selected = self.h["modules"][0]
        peer = next(iter(self.result["receipt_authenticated_unselected_keys"]))
        for variant in ("old-key", "new-key", "peer-entry", "old-baseline"):
            with self.subTest(variant=variant):
                original = self.variant()
                if variant == "old-key":
                    original["ledger"][old] = "fixture-mismatch"
                elif variant == "new-key":
                    original["ledger"][selected] = "fixture-mismatch"
                elif variant == "peer-entry":
                    original["ledger"][peer] = "fixture-mismatch"
                else:
                    original["prior"]["ledger"][old] = "fixture-mismatch"
                with self.assertRaises(RuntimeError):
                    self.validate(original)

    def test_08_all238_output_bytes_and_the_exact_retained_index_are_required(self):
        path = next(iter(self.original["payload"]))
        original = self.variant()
        del original["payload"][path]
        with self.assertRaises(RuntimeError):
            self.validate(original)
        original = self.variant()
        original["payload"][path] += b"fixture-mismatch"
        with self.assertRaises(self.safe["IntakeError"]):
            self.validate(original)
        original = self.variant()
        original["records"]["ACCEPTED_OUTPUT_FILES.json"]["lean/" + path]["sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            self.validate(original)

    def test_09_original_single_pass_opaque_closure_and_hosted_checks_are_bound(self):
        variants = (
            ("manifest", "inner_pass", "member_headers_read", 240),
            ("record", "COMPACT_FILE_AUTHENTICATION.json", "inner_stream_passes", 2),
            ("record", "COMPACT_FILE_AUTHENTICATION.json", "new_object_keys_computed", 2),
            ("record", "FULL_CLOSURE_METADATA_CHECK.json", "full_inner_opened", True),
            ("record", "AUTHENTICATION.json", "foundation_object_keys_recomputed", True),
            ("record", "HOSTED_CHECKS.json", "actual_hosted_fixture_count", 80),
        )
        for kind, name, field, value in variants:
            with self.subTest(name=name, field=field):
                original = self.variant()
                if kind == "manifest":
                    original["manifest"][name][field] = value
                else:
                    original["records"][name][field] = value
                with self.assertRaises(RuntimeError):
                    self.validate(original)

    def test_10_materialization_marker_is_bound_to_this_source_input_and_helper(self):
        directory = self.temp / self.f["STAGING"]
        expected = self.f["materialized_marker"](self.cfg, self.root, self.gate, self.h)
        for field in ("source_commit", "inputs_sha256", "helper_sha256", "retention_commit"):
            with self.subTest(field=field):
                marker = copy.deepcopy(expected)
                marker[field] = "fixture-mismatch"
                reads = []
                safe = dict(self.safe)

                def read_marker(root, relative, missing=False):
                    reads.append((str(root), relative))
                    require(Path(root) == directory and relative == "MATERIALIZED.json",
                            "A rejected marker permitted a later original-file read")
                    return json_bytes(marker)

                safe["read_regular"] = read_marker
                state = self.state[:3] + (safe,) + self.state[4:]
                with self.assertRaisesRegex(RuntimeError, "Source-bound materialization marker differs"):
                    self.f["load_originals"](state)
                self.assertEqual(reads, [(str(directory), "MATERIALIZED.json")])

    def memory_installation(self):
        original = self.variant()
        result = copy.deepcopy(self.result)
        prior = original["prior"]
        fake_cwd = self.temp / "foundation191-fixture-memory-repo"
        repo = fake_cwd / "lean"
        temp = self.temp / "foundation191-fixture-memory-temp"
        cells, writes = {}, []
        synthetic_outputs = {}
        for path in prior["outputs"]:
            raw = ("synthetic-original157-output:" + path + "\n").encode("utf-8")
            cells[(str(repo), path)] = raw
            synthetic_outputs[path] = byte_metadata(raw)
        prior["outputs"] = synthetic_outputs
        result["foundation_output_files"] = dict(synthetic_outputs)
        for path in original["payload"]:
            result["foundation_output_files"][path] = copy.deepcopy(
                self.result["foundation_output_files"][path])
        cells[(str(repo), LEDGER)] = prior["ledger_raw"]
        keys = list(result["accepted_prior_module_keys"].items())
        first = {
            "fixture_only": "synthetic receipt in an intercepted in-memory cache",
            "schema": 1,
            "status": "accepted14-and-authenticated-foundation157-restored",
            "source_commit": os.environ["GITHUB_SHA"],
            "inputs_sha256": os.environ["INPUTS_SHA256"],
            "helper_sha256": BASE_SHA256,
            "foundation_input_sha256": self.f["BASE_INPUT_SHA256"],
            "full_closure_source_count": 157,
            "full_closure_file_count": 1100,
            "installed_output_count": 1099,
            "selected_output_writes_permitted": 98,
            "full_closure_ledger_written": True,
            "objects": prior["objects"],
            "prior_object_resources": prior["resources"],
            "foundation_output_files": synthetic_outputs,
            "ledger_entries_for_closure": {
                module: prior["ledger"].get(module) for module in prior["objects"]},
            "composed_actual_ledger_entries": 6605,
            "composed_actual_ledger_sha256": digest(prior["ledger_raw"]),
            "ledger_after_closure_sha256": digest(prior["ledger_raw"]),
            "ledger_entries_synthesized": False,
            "no_ledger_keys_synthesized": True,
            "original143_outputs_unchanged": True,
            "original143_resources_unchanged": True,
            "original_ledger_byte_files_preserved": True,
            "native_invocations": 0,
            "compiler_or_checker_executed": False,
            "failed_source_costs_applied_to_other_objects": False,
            "accepted_prior_module_keys": dict(keys[:106]),
            "accepted_module_keys": dict(keys[106:]),
            "receipt_authenticated_unselected_keys":
                result["receipt_authenticated_unselected_keys"],
        }
        cells[(str(temp), "w20-foundation157-intake.json")] = json_bytes(first)
        allowed_temp = {
            "w20-foundation191-provenance.json",
            "w20-foundation191-original157-ledger.json",
            "w20-foundation191-prebuild-ledger.json",
            "w20-foundation191-intake.json",
        }

        def key_for(root, relative):
            self.safe["checked_parts"](relative)
            key = (str(root), relative)
            require(str(root) in (str(repo), str(temp)),
                    "Synthetic installation attempted a read outside its in-memory roots")
            return key

        def read_memory(root, relative, missing=False):
            key = key_for(root, relative)
            if key in cells:
                return cells[key]
            if missing:
                return None
            raise FileNotFoundError(relative)

        def write_memory(root, relative, raw, expected_old):
            key = key_for(root, relative)
            require(isinstance(raw, bytes), "Synthetic write is not bytes")
            require((str(root) == str(repo) and relative in set(original["payload"]) | {LEDGER})
                    or (str(root) == str(temp) and relative in allowed_temp),
                    "Synthetic installation attempted an unapproved output")
            require(cells.get(key) == expected_old, "Synthetic atomic-write preimage differs")
            writes.append((str(root), relative, raw))
            cells[key] = raw

        safe = dict(self.safe)
        safe["read_regular"] = read_memory
        safe["atomic_write"] = write_memory
        state = self.state[:3] + (safe, temp, self.base, self.h)
        return {"original": original, "result": result, "state": state, "cells": cells,
                "writes": writes, "repo": repo, "cwd": fake_cwd, "temp": temp,
                "first": first,
                "old_output_bytes": {path: cells[(str(repo), path)] for path in synthetic_outputs}}

    def memory_call(self, memory, operation):
        namespace = self.f["install"].__globals__
        patches = {
            "runtime": lambda: memory["state"],
            "authenticate": lambda originals=None, state=None: (
                memory["result"], memory["original"]),
            "print": lambda *args, **kwargs: None,
        }
        with mock.patch.dict(namespace, patches), mock.patch.object(
                self.f["Path"], "cwd", return_value=memory["cwd"]):
            if operation == "bind":
                return self.f["bind_current_base"](
                    memory["result"], memory["original"], memory["state"])
            if operation == "plan":
                return self.f["plan"]()
            if operation == "install":
                type(self).synthetic_install_cases += 1
                return self.f["install"]()
            raise AssertionError("Unknown synthetic installation operation")

    def memory_base_receipt(self, memory, first):
        memory["cells"][(str(memory["temp"]), "w20-foundation157-intake.json")] = json_bytes(first)

    def assert_no_memory_cache_write(self, memory):
        self.assertEqual([row for row in memory["writes"] if row[0] == str(memory["repo"])], [])

    def test_11_current157_receipt_source_resources_outputs_and_keys_are_required(self):
        variants = ("source_commit", "helper_sha256", "resource", "output", "key", "absence")
        for variant in variants:
            with self.subTest(variant=variant):
                memory = self.memory_installation()
                first = copy.deepcopy(memory["first"])
                if variant in ("source_commit", "helper_sha256"):
                    first[variant] = "fixture-mismatch"
                elif variant == "resource":
                    module = next(iter(first["prior_object_resources"]))
                    first["prior_object_resources"][module]["known_same_object_compile_replay_seconds"] += 1
                elif variant == "output":
                    path = next(iter(first["foundation_output_files"]))
                    first["foundation_output_files"][path]["sha256"] = "0" * 64
                elif variant == "key":
                    module = next(iter(first["accepted_module_keys"]))
                    first["accepted_module_keys"][module] = "fixture-mismatch"
                else:
                    first["receipt_authenticated_unselected_keys"] = {}
                self.memory_base_receipt(memory, first)
                with self.assertRaises(RuntimeError):
                    self.memory_call(memory, "bind")
                self.assert_no_memory_cache_write(memory)

    def test_12_changed157_payload_or6605_ledger_fails_before_writes(self):
        for variant in ("output", "ledger"):
            with self.subTest(variant=variant):
                memory = self.memory_installation()
                path = next(iter(memory["original"]["prior"]["outputs"])) if variant == "output" else LEDGER
                memory["cells"][(str(memory["repo"]), path)] += b"fixture-mismatch"
                error = self.safe["IntakeError"] if variant == "output" else RuntimeError
                with self.assertRaises(error):
                    self.memory_call(memory, "bind")
                self.assert_no_memory_cache_write(memory)

    def test_13_selected_output_or_prior191_receipt_prevents_adoption(self):
        for variant in ("selected-output", "existing-receipt"):
            with self.subTest(variant=variant):
                memory = self.memory_installation()
                if variant == "selected-output":
                    path = next(iter(memory["original"]["payload"]))
                    memory["cells"][(str(memory["repo"]), path)] = memory["original"]["payload"][path]
                else:
                    memory["cells"][(str(memory["temp"]), "w20-foundation191-intake.json")] = b"{}\n"
                with self.assertRaises(RuntimeError):
                    self.memory_call(memory, "bind")
                self.assert_no_memory_cache_write(memory)

    def test_14_memory_installation_preserves157_and_copies_exact_ledger_last(self):
        memory = self.memory_installation()
        self.memory_call(memory, "plan")
        self.assert_no_memory_cache_write(memory)
        planned_raw = memory["cells"][(str(memory["temp"]), "w20-foundation191-provenance.json")]
        planned = json.loads(planned_raw)
        self.assertIs(planned["actual_saved_ledger_adopted"], False)
        self.assertIs(planned["original157_outputs_unchanged"], True)
        self.memory_call(memory, "install")
        cache_writes = [row for row in memory["writes"] if row[0] == str(memory["repo"])]
        self.assertEqual([row[1] for row in cache_writes],
                         sorted(memory["original"]["payload"]) + [LEDGER])
        self.assertEqual(len(cache_writes), 239)
        self.assertEqual(cache_writes[-1][2], self.original["ledger_raw"])
        for path, raw in memory["old_output_bytes"].items():
            self.assertEqual(memory["cells"][(str(memory["repo"]), path)], raw)
        for path, raw in self.original["payload"].items():
            self.assertEqual(memory["cells"][(str(memory["repo"]), path)], raw)
        self.assertEqual(memory["cells"][(str(memory["temp"]), "w20-foundation191-original157-ledger.json")],
                         self.original["prior"]["ledger_raw"])
        self.assertEqual(memory["cells"][(str(memory["temp"]), "w20-foundation191-prebuild-ledger.json")],
                         self.original["ledger_raw"])
        final = json.loads(memory["cells"][(str(memory["temp"]), "w20-foundation191-intake.json")])
        self.assertEqual(final["status"], "accepted34-and-authenticated-foundation191-restored")
        self.assertEqual(final["installed_output_count"], 1337)
        self.assertEqual(final["selected_output_writes_permitted"], 238)
        self.assertEqual(final["actual_ledger_entries"], 6639)
        self.assertEqual(final["objects"], self.original["records"]["OBJECT_INVENTORY.json"])
        self.assertEqual(final["prior_object_resources"], self.original["records"]["OBJECT_RESOURCES.json"])
        self.assertIs(final["actual_saved_ledger_adopted"], True)
        self.assertIs(final["ledger_entries_synthesized"], False)
        self.assertIs(final["object_keys_recomputed"], False)
        self.assertIs(final["original_ledger_byte_files_preserved"], True)
        self.assertEqual(memory["cells"][(str(memory["temp"]), "w20-foundation191-provenance.json")],
                         planned_raw)

    def test_15_source_bound_plan_mismatch_prevents_every_cache_write(self):
        memory = self.memory_installation()
        self.memory_call(memory, "plan")
        key = (str(memory["temp"]), "w20-foundation191-provenance.json")
        plan = json.loads(memory["cells"][key])
        plan["source_commit"] = "fixture-mismatch"
        memory["cells"][key] = json_bytes(plan)
        with self.assertRaisesRegex(RuntimeError, "Source-bound foundation191 adoption plan differs"):
            self.memory_call(memory, "install")
        self.assert_no_memory_cache_write(memory)
        self.assertEqual(memory["cells"][(str(memory["repo"]), LEDGER)],
                         self.original["prior"]["ledger_raw"])

    def test_16_confined_relative_paths_and_regular_reads(self):
        for relative in ("../escape", "/absolute", "a//b", "a/./b", "a/../b", ""):
            with self.subTest(relative=relative):
                with self.assertRaises(self.safe["IntakeError"]):
                    self.safe["checked_parts"](relative)
        with tempfile.TemporaryDirectory(prefix="w20-foundation191-fixture-",
                                         dir=self.temp) as directory:
            root = Path(directory)
            (root / "real").mkdir()
            (root / "real/record.json").write_bytes(b'{"fixture":true}\n')
            self.assertEqual(self.safe["read_regular"](root, "real/record.json"),
                             b'{"fixture":true}\n')
            (root / "leaf-link").symlink_to(root / "real/record.json")
            (root / "parent-link").symlink_to(root / "real", target_is_directory=True)
            for relative in ("leaf-link", "parent-link/record.json"):
                with self.subTest(relative=relative):
                    with self.assertRaises((OSError, self.safe["IntakeError"])):
                        self.safe["read_regular"](root, relative)


def checked_temp_root():
    root = Path(os.environ["RUNNER_TEMP"])
    require(root.is_absolute() and not root.is_symlink() and root.resolve() == root
            and not root.is_relative_to(Path.cwd().resolve()),
            "Fixture output directory must be the original confined RUNNER_TEMP")
    return root


def write_new(root, name, raw):
    require("/" not in name and name not in ("", ".", ".."), "Invalid fixture output basename")
    fd = os.open(root / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)


def actual_file_hash(path):
    try:
        return digest(Path(path).read_bytes())
    except OSError:
        return None


def main():
    temp = checked_temp_root()
    root = Path(os.environ["GATE_ROOT"])
    stream = io.StringIO()
    began = time.monotonic()
    result = None
    setup_error = False
    try:
        require(resource.getrlimit(resource.RLIMIT_AS) == (MEMORY_LIMIT, MEMORY_LIMIT),
                "Fixtures require the actual inherited 2GiB address-space limit")
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(Foundation191Fixtures)
        require(suite.countTestCases() == EXPECTED_TESTS,
                "Fixture count differs from the frozen16-case contract")
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    except Exception:
        import traceback
        setup_error = True
        traceback.print_exc(file=stream)
    elapsed = time.monotonic() - began
    passed = bool(result is not None and result.wasSuccessful()
                  and result.testsRun == EXPECTED_TESTS and elapsed <= WALL_LIMIT)
    log = stream.getvalue()
    if elapsed > WALL_LIMIT:
        log += "Fixture elapsed time exceeded the required120-second hosted command bound.\n"
    log_raw = log.encode("utf-8")
    write_new(temp, "w20-foundation191-fixtures.log", log_raw)
    print(log, end="")
    receipt = {
        "schema": "p196-foundation191-python-fixtures-v1",
        "status": "passed" if passed else "failed",
        "tests_expected": EXPECTED_TESTS,
        "tests_run": 0 if result is None else result.testsRun,
        "failures": 0 if result is None else len(result.failures),
        "errors": (1 if setup_error else 0) + (0 if result is None else len(result.errors)),
        "returncode": 0 if passed else 1,
        "elapsed_seconds": elapsed,
        "source_commit": os.environ["GITHUB_SHA"],
        "inputs_sha256": actual_file_hash(root / "INPUTS.json"),
        "configured_inputs_sha256": os.environ["INPUTS_SHA256"],
        "helper_sha256": actual_file_hash(root / "gate/foundation191.py"),
        "foundation157_sha256": actual_file_hash(root / "gate/foundation157.py"),
        "foundation_inputs_sha256": actual_file_hash(root / "FOUNDATION191_INPUTS.json"),
        "test_source_sha256": actual_file_hash(__file__),
        "log_sha256": digest(log_raw),
        "process_virtual_memory_limit_bytes": resource.getrlimit(resource.RLIMIT_AS)[0],
        "command_wall_limit_seconds": WALL_LIMIT,
        "timeout_seconds": WALL_LIMIT,
        "memory_limit_bytes": resource.getrlimit(resource.RLIMIT_AS)[0],
        "wall_limit_enforcement": "Hosted command timeout plus elapsed-time acceptance check",
        "original_retained_bytes_authenticated":
            Foundation191Fixtures.original_retained_bytes_authenticated,
        "compiler_or_checker_executed": False,
        "live_cache_or_ledger_modified": Foundation191Fixtures.live_changes_detected,
        "live_cache_installation_invoked": False,
        "synthetic_in_memory_install_calls": Foundation191Fixtures.synthetic_install_cases,
        "installation_control_uses_intercepted_in_memory_cache": True,
        "ledger_keys_synthesized": False,
        "object_keys_recomputed": False,
        "original_archives_reopened": False,
        "original157_output_bytes_reaudited": False,
        "original_foundation_fixture_suites_reexecuted": False,
        "api_or_network_calls": False,
        "materialized_retained_git_copies_read_only": True,
        "negative_cases_use_isolated_copies": True,
        "original_foundation_objects_expected": 157,
        "accepted_additions_expected": 34,
        "selected_output_files_expected": 238,
        "final_output_files_expected": 1337,
        "original_ledger_entries_expected": 6605,
        "actual_saved_ledger_entries_expected": 6639,
    }
    write_new(temp, "w20-foundation191-fixtures.json", json_bytes(receipt))
    return receipt["returncode"]


if __name__ == "__main__":
    raise SystemExit(main())
