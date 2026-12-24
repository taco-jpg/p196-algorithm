"""Integrity regressions for failed/uncompiled stationary archival metadata."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints as audit


class StationaryUncompiledArchiveTests(unittest.TestCase):
    PREFIX = "research/checkpoints/serotine5-stationary-core/"
    DATA = PREFIX + "concrete/data-attempt2/manifest.json"
    EDGE = PREFIX + "concrete/edge-certificate/source_manifest.json"

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.pins = {}
        patched = patch.object(audit, "_SX_MANIFEST_BLOBS", self.pins)
        patched.start()
        self.addCleanup(patched.stop)
        self.data_fixture()
        self.edge_fixture()

    @staticmethod
    def sha(raw):
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def blob(raw):
        return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    def put(self, relative, raw):
        path = self.root / self.PREFIX / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return {"blob": self.blob(raw), "sha256": self.sha(raw), "bytes": len(raw)}

    def put_json(self, relative, value):
        return self.put(relative, (json.dumps(value, indent=2) + "\n").encode())

    def pin(self, name, value):
        row = self.put_json(name.removeprefix(self.PREFIX), value)
        self.pins[name] = row["blob"]

    def inspect(self, name):
        value = json.loads((self.root / name).read_text())
        records = []
        result = audit.inspect_serotine_extra(name, value, {}, records, root=self.root)
        return result, records

    def data_fixture(self):
        folder = "concrete/data-attempt2/"
        module = "P196.UniformSixRelaxationProbe.StationaryTripleRankData"
        self.data_source = "concrete/" + module.replace(".", "/") + ".lean.txt"
        source = self.put(self.data_source, b"-- retained data source fixture\n")
        dependencies = self.put_json("dependencies/intake.json", {"historical": True})
        artifacts = []
        for name in ("preflight.json", "prior_import_failure.json", "runner.py", "gate_utility.py"):
            row = self.put(folder + name, b"{}\n" if name.endswith(".json") else b"# retained program\n")
            artifacts.append({"path": name, "blob": row["blob"]})
        strict = {"name": "strict-build", "exit_code": -9, "wall_timeout": False,
                  "seconds": 804.0, "cpu_user_seconds": 146.0, "cpu_system_seconds": 64.0,
                  "max_child_rss_so_far_kib": 329284, "log": "/historical/strict-build.log",
                  "log_sha256": self.sha(b""), "status": "failed"}
        gate = {"strict_compile": "FAILED", "official_same_object_replay": "NOT_RUN",
                "imported_endpoint_axiom_audit": "NOT_RUN", "accepted_dependencies_rebuilt": 0,
                "accepted_dependencies_replayed": 0, "canonical_main_acceptance": False}
        endpoints = ["UniformSixRelaxationProbe.StationaryTripleRankData." + label
                     for label in ("coreId_lt", "zero_cover")]
        execution = {"status": "failed", "module": module, "source_blob": source["blob"],
                     "source_sha256": source["sha256"], "actions": [strict], "endpoints": endpoints,
                     "dependencies_receipt_sha256": dependencies["sha256"],
                     "utility_sha256": self.sha(b"# retained program\n"),
                     "accepted_dependencies_rebuilt": 0, "accepted_dependencies_replayed": 0,
                     "canonical_main_acceptance": False}
        evidence = [{"name": "execution.json", **self.put_json(folder + "execution.json", execution)},
                    {"name": "strict-build.json", **self.put_json(folder + "strict-build.json", strict)},
                    {"name": "strict-build.log", **self.put(folder + "strict-build.log", b"")}]
        self.data_value = {"schema": 1, "kind": "stationary-triple-rank-data-strict-build-failed-checkpoint",
            "status": "FAILED_STRICT_COMPILATION_SIGKILL_NO_OBJECT", "repository": "taco-jpg/p196-algorithm",
            "module": module, "source": {key: source[key] for key in ("blob", "sha256")},
            "evidence": evidence, "prepared_artifacts": artifacts,
            "accepted_dependencies_receipt_blob": dependencies["blob"], "gate": gate, "endpoints": endpoints,
            "observed": {"exit_code": -9, "wall_timeout": False, "wall_seconds": 804.0,
                         "cpu_user_seconds": 146.0, "cpu_system_seconds": 64.0,
                         "max_child_rss_so_far_kib": 329284, "diagnostic_log_bytes": 0}}
        self.pin(self.DATA, self.data_value)

    def edge_fixture(self):
        folder = "concrete/edge-certificate/"
        prefix = "P196/UniformSixRelaxationProbe/"
        value = {"schema": 1, "scope": "disjoint computedRow edge-rank implications only",
                 "verification": "UNCOMPILED", "count": 82308, "block_size": 722, "blocks": []}
        value["source_data_blob"] = self.data_value["source"]["blob"]
        for field, path in (
                ("previous_check_source_blob", "concrete/" + prefix + "StationaryTripleRankChecks.lean.txt"),
                ("check_source_blob", folder + "sources/" + prefix + "StationaryTripleRankChecks.lean.txt"),
                ("logical_adapter_source_blob", folder + "sources/" + prefix + "StationaryTripleRankChecksCore.lean.txt")):
            value[field] = self.put(path, ("-- " + field + " fixture\n").encode())["blob"]
        for index in range(114):
            stem = "StationaryTripleRankEdges%03d" % index
            path = "sources/" + prefix + stem + ".lean"
            source = self.put(folder + path + ".txt", ("-- " + stem + " fixture\n").encode())
            value["blocks"].append({"module": "P196.UniformSixRelaxationProbe." + stem,
                "path": path, "start": index * 722, "count": 722,
                "endpoint": "UniformSixRelaxationProbe.StationaryTripleRankChecks.rows_%d_%d" % (index * 722, (index + 1) * 722),
                "sha256": source["sha256"]})
        path = "sources/" + prefix + "StationaryTripleRankEdgesAll.lean"
        source = self.put(folder + path + ".txt", b"-- retained assembly fixture\n")
        value["assembly"] = {"path": path, "module": "P196.UniformSixRelaxationProbe.StationaryTripleRankEdgesAll",
                             "endpoint": "UniformSixRelaxationProbe.StationaryTripleRankChecks.all_rows_checked",
                             "sha256": source["sha256"]}
        self.edge_value = value
        self.pin(self.EDGE, value)

    def test_original_failed_and_uncompiled_statuses_remain_without_acceptance(self):
        for name, status, count in ((self.DATA, "FAILED_STRICT_COMPILATION_SIGKILL_NO_OBJECT", 10),
                                   (self.EDGE, "UNCOMPILED", 120)):
            with self.subTest(name=name):
                result, records = self.inspect(name)
                self.assertEqual(result["status"], "inspected-archive-metadata", result)
                self.assertEqual(result["recorded_status"], status)
                self.assertFalse(result["compiler_acceptance_claimed"])
                self.assertFalse(result["canonical_acceptance_claimed"])
                self.assertEqual(len(records), count)
        self.assertFalse(list(self.root.rglob("*.lean")))

    def test_missing_genuinely_empty_log_is_not_reconstructed(self):
        path = self.root / self.PREFIX / "concrete/data-attempt2/strict-build.log"
        path.unlink()
        self.assertEqual(self.inspect(self.DATA)[0]["status"], "needs-schema-review")
        self.assertFalse(path.exists())

    def test_changed_data_source_prepared_program_or_dependency_receipt_fails(self):
        for relative in (self.data_source, "concrete/data-attempt2/runner.py", "dependencies/intake.json"):
            with self.subTest(relative=relative):
                path = self.root / self.PREFIX / relative
                raw = path.read_bytes()
                try:
                    path.write_bytes(raw + b"changed\n")
                    self.assertEqual(self.inspect(self.DATA)[0]["status"], "needs-schema-review")
                finally:
                    path.write_bytes(raw)

    def test_failed_gate_cannot_gain_replay_audit_or_acceptance(self):
        for key, changed in (("official_same_object_replay", "PASSED"),
                             ("imported_endpoint_axiom_audit", "PASSED"),
                             ("canonical_main_acceptance", True)):
            with self.subTest(key=key):
                value = copy.deepcopy(self.data_value)
                value["gate"][key] = changed
                self.pin(self.DATA, value)
                self.assertEqual(self.inspect(self.DATA)[0]["status"], "needs-schema-review")

    def test_changed_execution_action_fails_even_with_updated_identity(self):
        folder = "concrete/data-attempt2/"
        value = copy.deepcopy(self.data_value)
        execution = json.loads((self.root / self.PREFIX / folder / "execution.json").read_text())
        execution["actions"][0]["exit_code"] = 0
        identity = self.put_json(folder + "execution.json", execution)
        value["evidence"][0].update(identity)
        self.pin(self.DATA, value)
        self.assertEqual(self.inspect(self.DATA)[0]["status"], "needs-schema-review")

    def test_block_range_module_path_endpoint_and_assembly_binding_fail_closed(self):
        for field, changed in (("start", 0), ("module", "P196.Other"),
                               ("path", "../outside.lean"), ("endpoint", "Other.endpoint")):
            with self.subTest(field=field):
                value = copy.deepcopy(self.edge_value)
                value["blocks"][1][field] = changed
                self.pin(self.EDGE, value)
                self.assertEqual(self.inspect(self.EDGE)[0]["status"], "needs-schema-review")
        value = copy.deepcopy(self.edge_value)
        value["assembly"]["endpoint"] = "Other.endpoint"
        self.pin(self.EDGE, value)
        self.assertEqual(self.inspect(self.EDGE)[0]["status"], "needs-schema-review")

    def test_changed_edge_block_assembly_or_source_blob_fails(self):
        folder = "concrete/edge-certificate/"
        paths = [folder + row["path"] + ".txt" for row in
                 (self.edge_value["blocks"][0], self.edge_value["assembly"])]
        paths.append("concrete/P196/UniformSixRelaxationProbe/StationaryTripleRankChecks.lean.txt")
        for relative in paths:
            with self.subTest(relative=relative):
                path = self.root / self.PREFIX / relative
                raw = path.read_bytes()
                try:
                    path.write_bytes(raw + b"changed\n")
                    self.assertEqual(self.inspect(self.EDGE)[0]["status"], "needs-schema-review")
                finally:
                    path.write_bytes(raw)

    def test_original_manifest_mutation_cannot_use_generic_fallback(self):
        for name in (self.DATA, self.EDGE):
            with self.subTest(name=name):
                path = self.root / name
                value = json.loads(path.read_text())
                value["files"] = {}
                path.write_text(json.dumps(value))
                result, _ = self.inspect(name)
                self.assertEqual(result["status"], "needs-schema-review")
                self.assertIn("Original supported historical manifest bytes changed", result["error"])


if __name__ == "__main__":
    unittest.main()
