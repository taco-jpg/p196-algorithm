"""Read-only accepted31/full143 provenance fixtures for the fresh43 gate.
The first fifteen cases adapt the applicable original b65c26da fixtures.
The original Fourth-only cases are replaced by current ledger, peer, resource,
and archive-path checks. No compiler, checker, archive extraction, cache install,
ledger write, or accepted-key computation is performed.
"""
from __future__ import annotations
import copy, hashlib, io, json, os, resource, runpy, stat, sys, time, unittest, zipfile
from pathlib import Path

FOUNDATION_SHA256 = "ef5d879ecf97b786fc2a8ac2291ff855a3fd40c5a9402feb700af393d60ad823"
EXPECTED_TESTS = 31
ROOT = Path(os.environ["GATE_ROOT"])
GATE = runpy.run_path(str(ROOT / "gate/gate.py"))
CFG, _ = GATE["settings"]()
FOUNDATION = runpy.run_path(str(ROOT / "gate/foundation31.py"))
SAFE = runpy.run_path(str(ROOT / "gate/generic_cache.py"))
TEMP = Path(os.environ["RUNNER_TEMP"])
COMPACT = TEMP / "w20-foundation31-compact"
CLOSURE = TEMP / "w20-foundation31-closure"
RAW = {name: SAFE["read_regular"](COMPACT, name) for name in CFG["accepted31"]["files"]}
for _name, _pin in CFG["accepted31"]["files"].items():
    SAFE["check_pin"](RAW[_name], _pin, "fixture original accepted31 " + _name)
if GATE["sha"](ROOT / "gate/foundation31.py") != FOUNDATION_SHA256:
    raise AssertionError("Fixture foundation helper differs from reviewed74d093")
if CFG["support_files"]["gate/foundation31.py"]["sha256"] != FOUNDATION_SHA256:
    raise AssertionError("Fixture configuration does not bind reviewed74d093")


def altered(name, action):
    raw = dict(RAW)
    data = json.loads(raw[name])
    action(data)
    raw[name] = (json.dumps(data, sort_keys=True) + "\n").encode()
    return raw


def evidence(raw=RAW):
    return FOUNDATION["canonical_evidence"](CFG, raw, SAFE, GATE)


def rejects(test, raw):
    with test.assertRaises((AssertionError, KeyError, TypeError, ValueError)):
        evidence(raw)


def fixture_zip(entries):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_STORED) as packed:
        for name, mode, data in entries:
            info = zipfile.ZipInfo(name)
            info.create_system = 3
            info.external_attr = mode << 16
            packed.writestr(info, data)
    raw = stream.getvalue()
    return raw, {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                 "zip_members": len(entries)}


class FoundationEvidence(unittest.TestCase):
    def test_actual_canonical_receipt(self):
        receipt, binding, source, resource_receipt = evidence()
        self.assertEqual(len(source["objects"]), 31)
        self.assertEqual(len(binding["current_import_closure_sha256"]), 143)
        self.assertEqual(resource_receipt["violations"], [])
        self.assertEqual(receipt["phases"]["kernel_replay"]["requested_replay_count"], 31)

    def test_failed_status(self):
        rejects(self, altered("verification.json", lambda d: d.update(status="failed")))

    def test_recorded_error(self):
        rejects(self, altered("verification.json", lambda d: d.update(errors=["fixture"])))

    def test_missing_module(self):
        rejects(self, altered("verification.json", lambda d: d["requested_build_modules"].pop()))

    def test_wrong_source_commit(self):
        rejects(self, altered("verification.json", lambda d: d.update(source_commit="0" * 40)))

    def test_unapproved_axiom(self):
        def mutate(data):
            audit = next(iter(data["endpoint_audits"].values()))
            audit["observed_axioms"][next(iter(audit["observed_axioms"]))] = ["sorryAx"]
        rejects(self, altered("verification.json", mutate))

    def test_missing_endpoint(self):
        rejects(self, altered("verification.json",
            lambda d: next(iter(d["endpoint_audits"].values()))["requested"].pop()))

    def test_nonzero_replay_reuse(self):
        rejects(self, altered("verification.json",
            lambda d: d["phases"]["kernel_replay"].update(accepted_unchanged_count=1)))

    def test_missing_official_key(self):
        rejects(self, altered("verification.json",
            lambda d: d["phases"]["kernel_replay"]["accepted_module_keys"].popitem()))

    def test_failed_phase(self):
        rejects(self, altered("verification.json",
            lambda d: d["phases"]["build"].update(status="failed")))

    def test_wrong_resource_limit(self):
        rejects(self, altered("resource-monitor.json",
            lambda d: d.update(memory_limit_bytes=8589934592)))

    def test_resource_violation(self):
        rejects(self, altered("resource-monitor.json",
            lambda d: d.update(violations=[{"fixture": True}])))

    def test_compact_label_is_not_acceptance(self):
        rejects(self, altered("artifact-source.json",
            lambda d: d.update(status="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS")))

    def test_exact_compact_manifest(self):
        source = json.loads(RAW["artifact-source.json"])
        data = FOUNDATION["manifest"](
            json.loads(RAW["cache-files.json"]), source["objects"], 218, False, SAFE)
        self.assertEqual(len(data["files"]), 218)

    def test_extra_output_rejected(self):
        source = json.loads(RAW["artifact-source.json"])
        data = json.loads(RAW["cache-files.json"])
        module = next(iter(data["modules"]))
        data["modules"][module].append(".lake/unbound")
        with self.assertRaises(AssertionError):
            FOUNDATION["manifest"](data, source["objects"], 218, False, SAFE)


class FoundationClosureEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt, cls.binding, cls.source, cls.resource_receipt = evidence()
        cls.ledger_raw = SAFE["read_regular"](COMPACT, "kernel-replay-ledger.json")
        SAFE["check_pin"](cls.ledger_raw, CFG["accepted31"]["actual_ledger"],
                          "fixture exact original saved ledger")
        cls.ledger = SAFE["ledger_data"](cls.ledger_raw)
        cls.full_source = SAFE["json_data"](SAFE["read_regular"](CLOSURE, "artifact-source.json"))
        cls.full_raw = SAFE["read_regular"](CLOSURE, "cache-files.json")
        SAFE["check_pin"](cls.full_raw, cls.full_source["preserved_files"]["cache-files.json"],
                          "fixture original full143 manifest")
        cls.full_map = SAFE["json_data"](cls.full_raw)
        cls.objects = copy.deepcopy(cls.binding["authenticated_foundation_objects"])
        if set(cls.objects).intersection(cls.source["objects"]):
            raise AssertionError("Original112 and selected31 object observations overlap")
        for module, observed in cls.source["objects"].items():
            cls.objects[module] = {
                "actual_object_key": observed["accepted_key"],
                "olean_sha256": observed["olean_sha256"],
                "trace_sha256": observed["trace_sha256"],
                "source_sha256": CFG["expected_existing143_sha256"][module]}
        if set(cls.objects) != set(CFG["expected_existing143_sha256"]):
            raise AssertionError("Actual object observations do not cover exact143")
        cls.selected = sorted(cls.source["objects"])
        cls.old = sorted(cls.binding["authenticated_foundation_objects"])
        cls.peers = sorted(CFG["accepted31_retained"]["unselected_without_ledger"])

    def test_exact_full_manifest(self):
        data = FOUNDATION["manifest"](
            self.full_map, CFG["expected_existing143_sha256"], 1002, True, SAFE)
        self.assertEqual(len(data["modules"]), 143)
        self.assertEqual(len(data["files"]), 1002)
        self.assertEqual(self.full_source["source_commit"], CFG["accepted31"]["source_commit"])
        self.assertEqual(self.full_source["status"], "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS")
        self.assertIs(self.full_source["acceptance_inferred"], False)
        self.assertIs(self.full_source["ledger_modified"], False)
        self.assertEqual(self.full_source["current_import_closure_sha256"],
                         CFG["expected_existing143_sha256"])

    def test_missing_complete_output_rejected(self):
        data = copy.deepcopy(self.full_map)
        path = next(p for p in data["files"] if p.endswith(".c"))
        del data["files"][path]
        with self.assertRaises(AssertionError):
            FOUNDATION["manifest"](data, CFG["expected_existing143_sha256"], 1002, True, SAFE)

    def test_exact_saved_ledger_and_selected_keys(self):
        self.assertEqual(len(self.ledger), 6591)
        self.assertEqual(SAFE["read_regular"](COMPACT, "kernel-replay-ledger.json"), self.ledger_raw)
        keys = self.receipt["phases"]["kernel_replay"]["accepted_module_keys"]
        prior = self.binding["accepted_prior_module_keys"]
        self.assertEqual(len(keys), 31)
        self.assertEqual(len(prior), 75)
        self.assertTrue(set(keys).isdisjoint(prior))
        for module, key in {**prior, **keys}.items():
            self.assertEqual(self.ledger[module], key)
            self.assertEqual(self.objects[module]["actual_object_key"], key)
        mismatches = {m for m, obj in self.objects.items()
                      if self.ledger.get(m) != obj["actual_object_key"]}
        self.assertEqual(mismatches, set(self.peers))
        self.assertEqual(len(self.peers), 7)
        for module in self.peers:
            self.assertNotIn(module, self.ledger)
        self.assertIs(self.binding["no_ledger_keys_synthesized"], True)

    def test_actual_peer_acceptance_and_absences(self):
        observed = FOUNDATION["peer_acceptance"](CFG, SAFE, self.objects, self.ledger, GATE)
        self.assertEqual(observed, self.binding["receipt_authenticated_unselected_keys"])
        self.assertEqual(set(observed), set(self.peers))
        for row in observed.values():
            self.assertIs(row["archived_ledger_entry_available"], False)
            self.assertIs(row["ledger_entry_inserted"], False)

    def test_peer_ledger_insertion_rejected(self):
        copied_ledger = dict(self.ledger)
        module = self.peers[0]
        copied_ledger[module] = self.objects[module]["actual_object_key"]
        with self.assertRaises(AssertionError):
            FOUNDATION["peer_acceptance"](CFG, SAFE, self.objects, copied_ledger, GATE)
        self.assertNotIn(module, self.ledger)

    def test_changed_peer_object_key_rejected(self):
        objects = copy.deepcopy(self.objects)
        objects[self.peers[0]]["actual_object_key"] = self.objects[self.selected[0]]["actual_object_key"]
        with self.assertRaises(AssertionError):
            FOUNDATION["peer_acceptance"](CFG, SAFE, objects, self.ledger, GATE)

    def test_exact_all143_object_resource_histories(self):
        costs = FOUNDATION["prior_costs"](
            CFG, self.binding, self.objects, self.resource_receipt, GATE)
        self.assertEqual(set(costs), set(self.objects))
        self.assertEqual(len(costs), 143)
        for module, row in costs.items():
            original = (self.binding["current_object_resource_costs"] if module in self.selected
                        else self.binding["unchanged_foundation_object_resources"])[module]
            self.assertEqual(row["original_cost_record"], original)
            self.assertEqual(row["actual_object_key"], self.objects[module]["actual_object_key"])
            self.assertEqual(row["earlier_historical_cost_unknown"],
                             bool(original["earlier_historical_cost_unknown"]))
            self.assertIs(row["zero_lifetime_cost_inferred"], False)

    def test_missing_resource_history_rejected(self):
        binding = copy.deepcopy(self.binding)
        del binding["unchanged_foundation_object_resources"][self.old[0]]
        with self.assertRaises(AssertionError):
            FOUNDATION["prior_costs"](CFG, binding, self.objects, self.resource_receipt, GATE)

    def test_changed_selected_resource_key_rejected(self):
        objects = copy.deepcopy(self.objects)
        objects[self.selected[0]]["actual_object_key"] = self.objects[self.selected[1]]["actual_object_key"]
        with self.assertRaises(AssertionError):
            FOUNDATION["prior_costs"](CFG, self.binding, objects, self.resource_receipt, GATE)

    def test_changed_foundation_object_hash_rejected(self):
        for field in ("olean_sha256", "trace_sha256"):
            with self.subTest(field=field):
                objects = copy.deepcopy(self.objects)
                objects[self.old[0]][field] = self.objects[self.selected[0]][field]
                self.assertNotEqual(objects[self.old[0]][field], self.objects[self.old[0]][field])
                with self.assertRaises(AssertionError):
                    FOUNDATION["prior_costs"](CFG, self.binding, objects, self.resource_receipt, GATE)

    def test_nonzero_foundation_invocation_cost_rejected(self):
        binding = copy.deepcopy(self.binding)
        binding["unchanged_foundation_object_resources"][self.old[0]][
            "recognized_current_compile_replay_seconds"] = 1
        with self.assertRaises(AssertionError):
            FOUNDATION["prior_costs"](CFG, binding, self.objects, self.resource_receipt, GATE)
        resource_receipt = copy.deepcopy(self.resource_receipt)
        resource_receipt["module_totals_seconds"][self.old[0]] = 1
        with self.assertRaises(AssertionError):
            FOUNDATION["prior_costs"](CFG, self.binding, self.objects, resource_receipt, GATE)

    def test_selected_cumulative_cost_mismatch_rejected(self):
        binding = copy.deepcopy(self.binding)
        binding["current_object_resource_costs"][self.selected[0]][
            "known_same_object_compile_replay_seconds"] += 1
        with self.assertRaises(AssertionError):
            FOUNDATION["prior_costs"](CFG, binding, self.objects, self.resource_receipt, GATE)


class SafeArchiveEvidence(unittest.TestCase):
    def test_small_regular_zip_accepted(self):
        raw, pin = fixture_zip([("evidence/receipt.json", stat.S_IFREG | 0o600, b'{"fixture":true}\n')])
        self.assertEqual(FOUNDATION["zip_members"](raw, pin, SAFE),
                         {"evidence/receipt.json": b'{"fixture":true}\n'})

    def test_unsafe_zip_paths_rejected(self):
        for path in ("../escape.json", "/absolute.json"):
            with self.subTest(path=path):
                raw, pin = fixture_zip([(path, stat.S_IFREG | 0o600, b"fixture")])
                with self.assertRaises((AssertionError, ValueError, SAFE["IntakeError"])):
                    FOUNDATION["zip_members"](raw, pin, SAFE)

    def test_case_conflicting_zip_members_rejected(self):
        raw, pin = fixture_zip([("evidence/A.json", stat.S_IFREG | 0o600, b"a"),
                                ("evidence/a.json", stat.S_IFREG | 0o600, b"b")])
        with self.assertRaises(AssertionError):
            FOUNDATION["zip_members"](raw, pin, SAFE)

    def test_nonregular_zip_member_rejected(self):
        for path, mode in (("link", stat.S_IFLNK | 0o777), ("directory/", stat.S_IFDIR | 0o700)):
            with self.subTest(mode=mode):
                raw, pin = fixture_zip([(path, mode, b"target")])
                with self.assertRaises((AssertionError, ValueError, SAFE["IntakeError"])):
                    FOUNDATION["zip_members"](raw, pin, SAFE)


if __name__ == "__main__":
    if resource.getrlimit(resource.RLIMIT_AS) != (2147483648, 2147483648):
        raise SystemExit("Fixtures require the actual inherited 2GiB address-space limit")
    stream = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    if suite.countTestCases() != EXPECTED_TESTS:
        raise SystemExit("Fixture count differs from the frozen31-case contract")
    began = time.monotonic()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    log = stream.getvalue()
    print(log, end="")
    log_path = TEMP / "w20-foundation43-fixtures.log"
    log_path.write_text(log)
    passed = result.wasSuccessful() and result.testsRun == EXPECTED_TESTS
    receipt = {
        "schema": 1, "status": "passed" if passed else "failed",
        "tests_run": result.testsRun, "failures": len(result.failures), "errors": len(result.errors),
        "returncode": 0 if passed else 1, "elapsed_seconds": time.monotonic() - began,
        "source_commit": os.environ["GITHUB_SHA"], "inputs_sha256": os.environ["INPUTS_SHA256"],
        "foundation_sha256": GATE["sha"](ROOT / "gate/foundation31.py"),
        "test_source_sha256": GATE["sha"](__file__), "log_sha256": GATE["sha"](log_path),
        "process_virtual_memory_limit_bytes": 2147483648, "command_wall_limit_seconds": 120,
        "compiler_or_checker_executed": False, "live_cache_or_ledger_modified": False}
    GATE["write_json"](TEMP / "w20-foundation43-fixtures.json", receipt)
    raise SystemExit(receipt["returncode"])
