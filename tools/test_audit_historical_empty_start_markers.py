"""Regression checks for five exact retained zero-byte interrupted native receipt markers."""
import os
from pathlib import Path
import tempfile
import unittest
import shutil

import audit_historical_empty_start_markers as audit
from frozen_test_inputs import fixture_root


class HistoricalEmptyStartTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original = fixture_root("historical-empty-start-markers")
        for path, spec in audit.MARKERS.items():
            base = Path(spec.get("base", Path(path).parent.parent))
            for rel in (Path(path), base / "MANIFEST.json", base / spec["failure"]):
                (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original / rel, self.root / rel)

    def test_exact_five_markers(self):
        for path in audit.MARKERS:
            self.assertEqual(audit.inspect(path, root=self.root)["status"],
                             "verified-historical-empty-native-receipt-marker")
        self.assertIsNone(audit.inspect("unrelated.json", root=self.root))
        terminal = next(p for p in audit.MARKERS if p.endswith("/binary01_compile.json"))
        self.assertIn("child exit and resource outcomes unknown",
                      audit.inspect(terminal, root=self.root)["note"])

    def test_altered_marker_and_failure_rejected(self):
        path, spec = next(iter(audit.MARKERS.items()))
        marker = self.root / path
        marker.write_bytes(b"{}")
        with self.assertRaises(ValueError):
            audit.inspect(path, root=self.root)
        marker.write_bytes(b"")
        failure = self.root / Path(path).parent.parent / spec["failure"]
        failure.write_bytes(failure.read_bytes() + b"\n")
        with self.assertRaises(ValueError):
            audit.inspect(path, root=self.root)

    def _relocated(self):
        original, spec = next(iter(audit.MARKERS.items()))
        base = Path(spec.get("base", Path(original).parent.parent)).as_posix()
        roles = (original, base + "/MANIFEST.json", base + "/" + spec["failure"])
        mapping = {old: "research/owned-marker-view/role-" + str(i) + ".json"
                   for i, old in enumerate(roles)}
        for old, current in mapping.items():
            target = self.root / current
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.root / old, target)
            (self.root / old).unlink()
        return original, mapping

    def test_relocated_marker_keeps_original_receipt_keys(self):
        from checkpoint_migration import _structured_data
        original, mapping = self._relocated()
        current = mapping[original]
        binding = {"original_name": original, "path_map": mapping}
        record = audit.inspect(current, root=self.root, **binding)
        self.assertEqual(record["original_path"], original)
        self.assertEqual(record["path"], current)
        self.assertEqual(record["bytes"], 0)
        self.assertEqual(record["manifest_git_blob_sha1"], audit.MARKERS[original]["manifest"])
        result = _structured_data(self.root, sorted(mapping.values()), {current: binding})
        self.assertEqual(result["errors"], [])
        self.assertEqual(result["historical_empty_native_receipt_markers"], [record])

    def test_relocated_marker_rejects_missing_role_and_mutated_failure(self):
        original, mapping = self._relocated()
        current = mapping[original]
        incomplete = {original: current}
        with self.assertRaises(ValueError):
            audit.inspect(current, root=self.root, original_name=original, path_map=incomplete)
        failure_original = next(old for old in mapping if old != original and not old.endswith("/MANIFEST.json"))
        target = self.root / mapping[failure_original]
        target.write_bytes(target.read_bytes() + b"\n")
        with self.assertRaises(ValueError):
            audit.inspect(current, root=self.root, original_name=original, path_map=mapping)

    def test_empty_unknown_json_is_not_an_exemption(self):
        from checkpoint_migration import _structured_data
        name = "research/owned-marker-view/unlisted.json"
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"")
        result = _structured_data(self.root, [name], {})
        self.assertEqual(len(result["errors"]), 1)
        self.assertEqual(result["historical_empty_native_receipt_markers"], [])
        with self.assertRaises(ValueError):
            audit.inspect(name, root=self.root, original_name=name, path_map={name: name})

    def test_original_context_cannot_borrow_missing_roles(self):
        from types import SimpleNamespace
        from checkpoint_migration import _historical_empty_marker_paths
        original, mapping = self._relocated()
        migration = SimpleNamespace(resolve=lambda name: mapping.get(name, name))
        current = {name: {} for name in mapping.values()}
        accepted = _historical_empty_marker_paths(migration, {name: {} for name in mapping}, {}, current)
        self.assertEqual(accepted[mapping[original]]["path_map"], mapping)
        contexts = {
            "marker-context": {"paths": {original: mapping[original]}, "entries": {original: {}}},
            "other-context": {"paths": {old: new for old, new in mapping.items() if old != original},
                              "entries": {old: {} for old in mapping if old != original}},
        }
        with self.assertRaises(ValueError):
            _historical_empty_marker_paths(migration, {}, contexts, current)
