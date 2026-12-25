"""Sixteen bounded, read-only foundation157 adoption fixtures.

These cases consume the already materialized accepted6/accepted8 compact records.
They never reopen an original ZIP/tar, install a cache, write a replay ledger, call
an API, or invoke a compiler/checker. Negative cases mutate isolated in-memory
copies. Only the confined synthetic path case and final log/receipt write under
RUNNER_TEMP. The unchanged original31/full143 fixture suite remains separate.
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

FOUNDATION_SHA256 = "e0f5884c84b27f2900acfe9d0d02425e3df7b3694518f3ba359306d0c2847470"
FOUNDATION_INPUTS_SHA256 = "d997ca115c4fd9a9216d1382c12d08a7cae8e517fb767cb8fd734eb228062c7b"
BASE_SHA256 = "ef5d879ecf97b786fc2a8ac2291ff855a3fd40c5a9402feb700af393d60ad823"
EXPECTED_TESTS = 16
MEMORY_LIMIT = 2147483648
WALL_LIMIT = 120
LEDGER = ".lake/kernel-replay-ok.json"
ORDER = ("light6", "priority8")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def require(value, message):
    if not value:
        raise AssertionError(message)


class Foundation157Fixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ["GATE_ROOT"])
        cls.temp = Path(os.environ["RUNNER_TEMP"])
        require(cls.temp.is_absolute() and not cls.temp.is_symlink()
                and cls.temp.resolve() == cls.temp
                and not cls.temp.is_relative_to(Path.cwd().resolve()),
                "Fixture temporary directory is not confined outside the repository")
        raw_inputs = (cls.root / "INPUTS.json").read_bytes()
        require(digest(raw_inputs) == os.environ["INPUTS_SHA256"],
                "Fixture current INPUTS bytes differ")
        bootstrap = json.loads(raw_inputs)
        require(digest((cls.root / "gate/foundation157.py").read_bytes()) == FOUNDATION_SHA256
                and bootstrap["support_files"]["gate/foundation157.py"]["sha256"]
                    == FOUNDATION_SHA256,
                "Fixture producer differs from exact reviewed de83")
        require(digest((cls.root / "FOUNDATION157_INPUTS.json").read_bytes())
                    == FOUNDATION_INPUTS_SHA256
                and bootstrap["foundation157_inputs"]["sha256"]
                    == FOUNDATION_INPUTS_SHA256,
                "Fixture original accepted14 input fragment differs")
        require(digest(Path(__file__).read_bytes())
                    == bootstrap["support_files"]["gate/test_foundation157.py"]["sha256"],
                "Fixture test source is not the final configured source")
        contract = bootstrap["foundation157_fixture_contract"]
        require(contract["tests"] == EXPECTED_TESTS
                and contract["process_virtual_memory_limit_bytes"] == MEMORY_LIMIT
                and contract["command_wall_limit_seconds"] == WALL_LIMIT
                and contract["read_only_materialized_original_records"] is True
                and contract["no_native_or_live_cache_ledger_mutation"] is True,
                "Fixture bounded/read-only contract differs")
        cls.f = runpy.run_path(str(cls.root / "gate/foundation157.py"))
        cfg, root, gate, helper, safe, temp, base, h = cls.f["runtime"]()
        require(root == cls.root and temp == cls.temp and cfg == bootstrap,
                "Producer runtime is not the current exact fixture configuration")
        require(cls.f["BASE_SHA256"] == BASE_SHA256
                and gate["sha"](root / "gate/foundation31.py") == BASE_SHA256,
                "Original143 helper changed")
        cls.cfg, cls.gate, cls.safe, cls.base, cls.h = cfg, gate, safe, base, h
        cls.union = cls.f["load_union"](cfg, root, gate, safe, h)
        cls.data = {}
        for name in ORDER:
            c = h["cohorts"][name]
            raw, metadata, payload = cls.f["read_cohort"](name, c, gate, safe, temp)
            cls.data[name] = {"c": c, "raw": raw, "metadata": metadata, "payload": payload}
        cls.before_inputs = cls.input_fingerprint()
        cls.before_ledger = cls.live_ledger_fingerprint()

    @classmethod
    def input_fingerprint(cls):
        return digest(json_bytes({
            "h": cls.h,
            "union_objects": cls.union["objects"],
            "union_resources": cls.union["resources"],
            "union_ledger": cls.union["ledger"],
            "old_inventory": cls.union["old_inventory"],
            "old_resources": cls.union["old_resources"],
            "old_ledger": cls.union["old_ledger"],
            "cohorts": {name: {
                "c": row["c"], "metadata": row["metadata"],
                "raw": {p: digest(raw) for p, raw in row["raw"].items()},
                "payload_paths": sorted(row["payload"]),
            } for name, row in cls.data.items()},
        }))

    @classmethod
    def live_ledger_fingerprint(cls):
        raw = cls.safe["read_regular"](Path.cwd() / "lean", LEDGER, missing=True)
        return None if raw is None else {"bytes": len(raw), "sha256": digest(raw)}

    @classmethod
    def tearDownClass(cls):
        require(cls.input_fingerprint() == cls.before_inputs,
                "A fixture mutated its original in-memory evidence")
        require(cls.live_ledger_fingerprint() == cls.before_ledger,
                "Live replay-ledger bytes changed during read-only fixtures")

    def validate(self, name, *, raw=None, metadata=None, payload=None, union=None):
        row = self.data[name]
        return self.f["validate_cohort"](
            self.cfg, row["c"], row["raw"] if raw is None else raw,
            row["metadata"] if metadata is None else metadata,
            row["payload"] if payload is None else payload,
            self.union if union is None else union,
            self.gate, self.safe, self.base)

    def altered_raw(self, name, filename, mutate):
        raw = dict(self.data[name]["raw"])
        value = self.safe["json_data"](raw[filename])
        mutate(value)
        raw[filename] = json_bytes(value)
        return raw

    def ledger_rows(self):
        return {name: {
            "keys": dict(row["c"]["actual_selected_keys"]),
            "ledger": self.safe["ledger_data"](row["payload"][LEDGER]),
        } for name, row in self.data.items()}

    def union_variant(self, filename, mutate):
        """Exercise downstream union guards with a self-consistent fixture pin."""
        h = copy.deepcopy(self.h)
        kinds = {"COMPOSED_LEDGER.json": "ledger", "OBJECT_INVENTORY.json": "objects",
                 "OBJECT_RESOURCES.json": "resources", "OUTPUT_FILES.json": "outputs"}
        files = {str(self.root / h["union_files"][name]["path"]):
                 self.union[key + "_raw"] for name, key in kinds.items()}
        for name, key in (("OBJECT_INVENTORY.json", "inventory"),
                          ("OBJECT_RESOURCES.json", "resources"),
                          ("LEDGER.json", "ledger")):
            files[str(self.root / "foundation157/original143" / name)] = \
                self.union["old_" + key + "_raw"]
        path = str(self.root / h["union_files"][filename]["path"])
        value = self.safe["json_data"](files[path])
        mutate(value)
        raw = json_bytes(value)
        files[path] = raw
        h["union_files"][filename].update(
            bytes=len(raw), sha256=digest(raw), git_blob=self.safe["git_blob"](raw))
        gate = dict(self.gate)

        def checked_fixture_file(path, pin):
            raw = files[str(Path(path))]
            self.safe["check_pin"](raw, pin, "isolated fixture union input")
            return raw

        gate["check_file"] = checked_fixture_file
        return self.f["load_union"](self.cfg, self.root, gate, self.safe, h)

    def test_01_exact_scope_and_disjoint_cohorts(self):
        selected = self.f["validate_inputs"](self.h)
        self.assertEqual(len(selected), 14)
        self.assertEqual(set(self.cfg["expected_existing157_sha256"]),
                         set(self.cfg["expected_existing143_sha256"]) | selected)
        self.assertFalse(set(self.cfg["expected_existing143_sha256"]) & selected)
        bad = copy.deepcopy(self.h)
        bad["counts"]["objects"] = 156
        with self.assertRaisesRegex(RuntimeError, "foundation157 scope differs"):
            self.f["validate_inputs"](bad)
        bad = copy.deepcopy(self.h)
        other = next(iter(bad["cohorts"]["light6"]["modules"]))
        row = bad["cohorts"]["priority8"]
        removed = row["modules"][0]
        row["modules"][0] = other
        row["actual_selected_keys"][other] = row["actual_selected_keys"].pop(removed)
        with self.assertRaisesRegex(RuntimeError, "cohort overlaps or lacks exact files"):
            self.f["validate_inputs"](bad)

    def test_02_actual_light6_compact_validation(self):
        result = self.validate("light6")
        row = self.data["light6"]
        self.assertEqual(result["keys"], row["c"]["actual_selected_keys"])
        self.assertEqual(len(result["keys"]), 6)
        self.assertEqual(len(result["payload"]), 42)
        self.assertEqual(len(result["ledger"]), 6597)
        self.assertEqual(result["ledger_raw"], row["payload"][LEDGER])
        self.assertEqual(set(result["payload"]),
                         {p for m in result["keys"] for p in self.gate["outputs"](m)})
        self.assertNotIn(LEDGER, result["payload"])

    def test_03_actual_priority8_compact_validation(self):
        result = self.validate("priority8")
        row = self.data["priority8"]
        self.assertEqual(result["keys"], row["c"]["actual_selected_keys"])
        self.assertEqual(len(result["keys"]), 8)
        self.assertEqual(len(result["payload"]), 56)
        self.assertEqual(len(result["ledger"]), 6599)
        self.assertEqual(result["ledger_raw"], row["payload"][LEDGER])
        light_paths = set(self.data["light6"]["payload"]) - {LEDGER}
        self.assertFalse(light_paths & set(result["payload"]))
        self.assertNotIn(LEDGER, result["payload"])

    def test_04_composed_ledger_uses_exact_original_entries(self):
        rows = self.ledger_rows()
        old = self.union["old_ledger"]
        result = self.f["compose_ledgers"](old, rows)
        self.assertEqual(len(old), 6591)
        self.assertEqual(len(result), 6605)
        self.assertEqual(result, self.union["ledger"])
        self.assertEqual(self.f["canonical_json"](result), self.union["ledger_raw"])
        self.assertEqual({m: result[m] for m in old}, old)
        additions = set(rows["light6"]["keys"]) | set(rows["priority8"]["keys"])
        self.assertEqual(set(result) - set(old), additions)
        self.safe["check_pin"](self.union["old_ledger_raw"],
                              self.h["original_actual_ledgers"]["base143"], "base original ledger")
        for name in ORDER:
            self.safe["check_pin"](self.data[name]["payload"][LEDGER],
                                  self.h["original_actual_ledgers"][name],
                                  "cohort original ledger")
        self.assertIs(self.h["policies"]["actual_ledger_composed_not_a_single_archived_ledger"], True)
        self.assertIs(self.h["policies"]["all_original_byte_ledgers_retained"], True)

    def test_05_ledger_overlap_rejected(self):
        for target in ("prior_selected", "original143"):
            with self.subTest(target=target):
                rows = self.ledger_rows()
                p = rows["priority8"]
                removed = next(iter(p["keys"]))
                if target == "prior_selected":
                    replacement = next(iter(rows["light6"]["keys"]))
                    key = rows["light6"]["keys"][replacement]
                else:
                    replacement = next(iter(self.union["old_ledger"]))
                    key = self.union["old_ledger"][replacement]
                del p["keys"][removed]
                del p["ledger"][removed]
                p["keys"][replacement] = key
                p["ledger"][replacement] = key
                with self.assertRaisesRegex(RuntimeError, "Composed selected keys overlap"):
                    self.f["compose_ledgers"](self.union["old_ledger"], rows)

    def test_06_changed_or_unsaved_ledger_entry_rejected(self):
        for mutation in ("old_value", "selected_value", "extra_entry"):
            with self.subTest(mutation=mutation):
                rows = self.ledger_rows()
                row = rows["light6"]
                if mutation == "old_value":
                    module = next(iter(self.union["old_ledger"]))
                    self.assertNotEqual(row["ledger"][module], "0" * 64)
                    row["ledger"][module] = "0" * 64
                elif mutation == "selected_value":
                    module = next(iter(row["keys"]))
                    self.assertNotEqual(row["keys"][module], "0" * 64)
                    row["keys"][module] = "0" * 64
                else:
                    self.assertNotIn("Fixture.Unsaved.Entry", row["ledger"])
                    row["ledger"]["Fixture.Unsaved.Entry"] = "0" * 64
                with self.assertRaisesRegex(RuntimeError, "exact original saved ledger"):
                    self.f["compose_ledgers"](self.union["old_ledger"], rows)

    def test_07_original143_objects_and_cost_histories_are_preserved(self):
        self.assertEqual(len(self.union["old_inventory"]), 143)
        self.assertEqual(len(self.union["old_resources"]), 143)
        for module, obj in self.union["old_inventory"].items():
            self.assertEqual(self.union["objects"][module], obj)
            self.assertEqual(self.union["resources"][module], self.union["old_resources"][module])
        module = next(iter(self.union["old_inventory"]))
        with self.assertRaisesRegex(RuntimeError, "Original143 object or historical cost record changed"):
            self.union_variant("OBJECT_INVENTORY.json",
                               lambda d: d[module].update(source_sha256="0" * 64))
        with self.assertRaisesRegex(RuntimeError, "Original143 object or historical cost record changed"):
            self.union_variant("OBJECT_RESOURCES.json",
                               lambda d: d[module].update(fixture_history_relabelled=True))

    def test_08_seven_documented_absences_remain_absent(self):
        peers = set(self.cfg["accepted31_retained"]["unselected_without_ledger"])
        self.assertEqual(len(peers), 7)
        self.assertTrue(peers <= set(self.union["old_inventory"]))
        self.assertFalse(peers & set(self.union["old_ledger"]))
        self.assertFalse(peers & set(self.union["ledger"]))
        for name in ORDER:
            row = self.data[name]
            ledger = self.safe["ledger_data"](row["payload"][LEDGER])
            self.assertFalse(peers & set(ledger))
            self.assertEqual(set(row["metadata"]["AUTHENTICATION.json"][
                "documented_absences_preserved"]), peers)
        metadata = copy.deepcopy(self.data["light6"]["metadata"])
        metadata["AUTHENTICATION.json"]["documented_absences_preserved"] = sorted(peers)[1:]
        with self.assertRaisesRegex(RuntimeError, "documented absent entries changed"):
            self.validate("light6", metadata=metadata)

    def test_09_canonical_scope_keys_and_axioms_rejected(self):
        def wrong_key(d):
            keymap = d["phases"]["kernel_replay"]["accepted_module_keys"]
            keymap[next(iter(keymap))] = "0" * 64

        def wrong_axiom(d):
            audit = next(iter(d["endpoint_audits"].values()))
            audit["observed_axioms"][next(iter(audit["observed_axioms"]))] = ["sorryAx"]

        variants = (
            ("status", lambda d: d.update(status="failed"), "canonical selected scope or status"),
            ("source", lambda d: d.update(source_commit="0" * 40), "canonical selected scope or status"),
            ("key", wrong_key, "first official selected replay"),
            ("axiom", wrong_axiom, "exact endpoint/axiom audit"),
        )
        for label, mutate, message in variants:
            with self.subTest(label=label):
                raw = self.altered_raw("light6", "verification.json", mutate)
                with self.assertRaisesRegex(RuntimeError, message):
                    self.validate("light6", raw=raw)

    def test_10_resource_limits_and_same_object_costs_are_bound(self):
        raw = self.altered_raw("light6", "resource-monitor.json",
                               lambda d: d.update(memory_limit_bytes=8589934592))
        with self.assertRaisesRegex(RuntimeError, "continuous resource binding differs"):
            self.validate("light6", raw=raw)
        name = "priority8"
        module = next(iter(self.data[name]["c"]["modules"]))
        union = copy.deepcopy(self.union)
        metadata = copy.deepcopy(self.data[name]["metadata"])
        cost = union["resources"][module]
        cost["known_same_object_compile_replay_seconds"] += 1
        metadata["OBJECT_RESOURCES.json"][module] = copy.deepcopy(cost)
        raw = self.altered_raw(name, "cache-binding.json", lambda d:
            d["current_object_resource_costs"][module].update(
                known_same_object_compile_replay_seconds=
                    cost["known_same_object_compile_replay_seconds"]))
        with self.assertRaisesRegex(RuntimeError, "Actual same-object cost was reset or changed"):
            self.validate(name, raw=raw, metadata=metadata, union=union)

    def test_11_missing_or_extra_selected_output_rejected(self):
        for name in ORDER:
            for mutation in ("missing", "extra"):
                with self.subTest(cohort=name, mutation=mutation):
                    payload = dict(self.data[name]["payload"])
                    if mutation == "missing":
                        path = next(p for p in payload if p != LEDGER)
                        del payload[path]
                    else:
                        payload[".lake/build/lib/lean/Fixture/Unbound.olean"] = b"fixture"
                    with self.assertRaisesRegex(RuntimeError, "accepted payload union differs"):
                        self.validate(name, payload=payload)

    def test_12_changed_selected_output_bytes_rejected(self):
        for name in ORDER:
            with self.subTest(cohort=name):
                payload = dict(self.data[name]["payload"])
                path = next(p for p in payload if p.endswith(".olean"))
                payload[path] = payload[path] + b"\x00"
                with self.assertRaisesRegex(self.safe["IntakeError"], "Byte identity differs"):
                    self.validate(name, payload=payload)

    def test_13_selected_object_key_is_tied_to_original_bytes(self):
        name = "light6"
        module = next(iter(self.data[name]["c"]["modules"]))
        union = copy.deepcopy(self.union)
        metadata = copy.deepcopy(self.data[name]["metadata"])
        self.assertNotEqual(union["objects"][module]["actual_object_key"], "0" * 64)
        union["objects"][module]["actual_object_key"] = "0" * 64
        metadata["OBJECT_INVENTORY.json"][module] = copy.deepcopy(union["objects"][module])
        with self.assertRaisesRegex(RuntimeError, "Actual selected object key/bytes differ"):
            self.validate(name, metadata=metadata, union=union)

    def test_14_selected_manifest_cannot_adopt_an_original_foundation_output(self):
        old_module = next(iter(self.union["old_inventory"]))
        old_path = next(iter(self.gate["outputs"](old_module)))
        for name in ORDER:
            with self.subTest(cohort=name):
                row = self.data[name]
                cache = self.safe["json_data"](row["raw"]["cache-files.json"])
                checked = self.base["manifest"](
                    cache, row["c"]["modules"], row["c"]["counts"]["output_files"] + 1,
                    False, self.safe)
                self.assertEqual(len(checked["files"]), 43 if name == "light6" else 57)
                module = next(iter(cache["modules"]))
                previous = cache["modules"][module][0]
                cache["modules"][module][0] = old_path
                cache["files"][old_path] = cache["files"].pop(previous)
                with self.assertRaisesRegex(AssertionError, "seven authenticated files"):
                    self.base["manifest"](
                        cache, row["c"]["modules"], row["c"]["counts"]["output_files"] + 1,
                        False, self.safe)

    def test_15_materialized_payload_is_bound_to_current_source_and_one_pass(self):
        name = "light6"
        row = self.data[name]
        directory = self.temp / ("w20-foundation157-" + name)
        original = self.safe["read_regular"](directory, "MATERIALIZED.json")
        variants = (
            {"source_commit": "0" * 40},
            {"inputs_sha256": "0" * 64},
            {"original_source_commit": "0" * 40},
            {"compact_inner_passes": 2},
            {"full_closure_inner_opened": True},
        )
        for changes in variants:
            with self.subTest(changes=changes):
                marker = self.safe["json_data"](original)
                marker.update(changes)
                fake_safe = dict(self.safe)

                def fixture_read(root, relative, missing=False):
                    if Path(root) == directory and relative == "MATERIALIZED.json":
                        return json_bytes(marker)
                    return self.safe["read_regular"](root, relative, missing=missing)

                fake_safe["read_regular"] = fixture_read
                with self.assertRaisesRegex(RuntimeError, "compact materialization binding differs"):
                    self.f["read_cohort"](name, row["c"], self.gate, fake_safe, self.temp)

    def test_16_confined_relative_paths_and_regular_reads(self):
        for relative in ("../escape", "/absolute", "a//b", "a/./b", "a/../b", ""):
            with self.subTest(relative=relative):
                with self.assertRaises(self.safe["IntakeError"]):
                    self.safe["checked_parts"](relative)
        with tempfile.TemporaryDirectory(prefix="w20-foundation157-fixture-",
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
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(Foundation157Fixtures)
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
    log_raw = log.encode()
    write_new(temp, "w20-foundation157-fixtures.log", log_raw)
    print(log, end="")
    receipt = {
        "schema": "p196-foundation157-python-fixtures-v1",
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
        "helper_sha256": actual_file_hash(root / "gate/foundation157.py"),
        "foundation_sha256": actual_file_hash(root / "gate/foundation157.py"),
        "foundation157_sha256": actual_file_hash(root / "gate/foundation157.py"),
        "foundation31_sha256": actual_file_hash(root / "gate/foundation31.py"),
        "foundation_inputs_sha256": actual_file_hash(root / "FOUNDATION157_INPUTS.json"),
        "test_source_sha256": actual_file_hash(__file__),
        "log_sha256": digest(log_raw),
        "process_virtual_memory_limit_bytes": resource.getrlimit(resource.RLIMIT_AS)[0],
        "command_wall_limit_seconds": WALL_LIMIT,
        "timeout_seconds": WALL_LIMIT,
        "memory_limit_bytes": resource.getrlimit(resource.RLIMIT_AS)[0],
        "wall_limit_enforcement": "Hosted command timeout plus elapsed-time acceptance check",
        "compiler_or_checker_executed": False,
        "live_cache_or_ledger_modified": False,
        "cache_installation_invoked": False,
        "ledger_keys_synthesized": False,
        "original_archives_reopened": False,
        "original143_output_bytes_reaudited": False,
        "original31_fixture_suite_reexecuted": False,
        "api_or_network_calls": False,
        "materialized_compact_payloads_read_only": True,
        "negative_cases_use_isolated_copies": True,
        "selected_output_counts": {"light6": 42, "priority8": 56},
        "composed_ledger_entries_expected": 6605,
    }
    write_new(temp, "w20-foundation157-fixtures.json", json_bytes(receipt))
    return receipt["returncode"]


if __name__ == "__main__":
    raise SystemExit(main())
