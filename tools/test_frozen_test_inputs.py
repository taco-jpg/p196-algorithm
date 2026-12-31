"""Owned data-only tests for the bounded historical fixture adapter."""
import copy
import hashlib
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import frozen_test_inputs as fixtures


class FrozenTestInputTests(unittest.TestCase):
    def setUp(self):
        fixtures.cleanup()
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.addCleanup(fixtures.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / "repo"
        self.root.mkdir()
        self.current = self.root / "current"
        self.current.mkdir()
        self.raw = b"owned data\n"
        (self.current / "data.txt").write_bytes(self.raw)
        self.expected = fixtures.tree_digest([("100644", "data.txt",
                                               fixtures.pin(self.raw)["git_blob"])])
        self.spec = {"trees": [{"original": "old", "current": "current",
                               "git_tree": self.expected}], "files": [], "embedded": ["note"]}
        self.embedded = {"note": {"path": "metadata/note.txt", "identity": fixtures.pin(b"note\n"),
                                  "complete_utf8": "note\n", "source": {"kind": "owned-test"}}}

    def build(self, **kwargs):
        result = fixtures.materialize(self.root, self.spec, self.embedded, **kwargs)
        self.addCleanup(result[0].cleanup)
        return result

    def test_exact_current_and_original_locations_copy_same_data(self):
        _temp, view, records, counts = self.build()
        self.assertEqual((view / "old/data.txt").read_bytes(), self.raw)
        self.assertEqual((view / "metadata/note.txt").read_bytes(), b"note\n")
        self.assertEqual(counts, {"files": 2, "bytes": len(self.raw) + 5})
        self.assertFalse(view.is_relative_to(self.root))
        self.assertEqual(records["old/data.txt"]["identity"], fixtures.pin(self.raw))
        self.current.rename(self.root / "old")
        _temp, other, other_records, _counts = self.build()
        self.assertEqual((other / "old/data.txt").read_bytes(), self.raw)
        self.assertEqual({p: v["identity"] for p, v in records.items()},
                         {p: v["identity"] for p, v in other_records.items()})

    def test_changed_tree_rejects_and_removes_partial_view(self):
        (self.current / "data.txt").write_bytes(self.raw + b"changed")
        before = set(self.base.glob("p196-frozen-test-data-*"))
        with self.assertRaisesRegex(ValueError, "whole tree identity differs"):
            self.build()
        self.assertEqual(set(self.base.glob("p196-frozen-test-data-*")), before)

    def test_symbolic_hardlinked_and_ambiguous_inputs_reject(self):
        path = self.current / "data.txt"
        outside = self.base / "outside.txt"
        outside.write_bytes(self.raw)
        path.unlink()
        path.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "symbolic"):
            self.build()
        path.unlink()
        os.link(outside, path)
        with self.assertRaisesRegex(ValueError, "single-link regular"):
            self.build()
        path.unlink()
        path.write_bytes(self.raw)
        (self.root / "old").mkdir()
        (self.root / "old/data.txt").write_bytes(self.raw)
        with self.assertRaisesRegex(ValueError, "ambiguous original/current"):
            self.build()

    def test_paths_plan_hash_and_individual_file_pin_reject(self):
        for value in ("../data", "/data", "a//b", "a/./b", "a\\b", ".git/config", "a:\nb"):
            with self.subTest(path=value), self.assertRaises(ValueError):
                fixtures.relative(value)
        invalid_plan = self.base / "plan.json"
        invalid_plan.write_bytes(b"{}\n")
        with self.assertRaisesRegex(ValueError, "plan identity differs"):
            fixtures.load_plan(invalid_plan)
        specification = {"trees": [], "files": [{
            "original": "old/data.txt", "current": "current/data.txt", "mode": "100644",
            "identity": fixtures.pin(b"different")}], "embedded": []}
        with self.assertRaisesRegex(ValueError, "selected identity differs"):
            fixtures.materialize(self.root, specification, {})

    def test_file_count_bytes_deadline_and_output_inventory_are_bounded(self):
        for limits in ({"files": 1}, {"file_bytes": 3}, {"total_bytes": 3}):
            with self.subTest(limits=limits), self.assertRaises(ValueError):
                self.build(limits=limits)
        with mock.patch.object(fixtures.time, "monotonic", side_effect=[0, 601]):
            with self.assertRaisesRegex(ValueError, "deadline"):
                self.build()
        with self.assertRaisesRegex(ValueError, "invalid bounded limit"):
            fixtures.Budget({"total_bytes": fixtures.MAX_TOTAL + 1})
        _temp, view, records, _counts = self.build()
        (view / "unlisted.txt").write_bytes(b"extra")
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            fixtures.validate_view(view, records)

    def test_ambient_fixture_root_is_ignored_and_cached_mutation_rejects(self):
        wrong = self.base / "untrusted-fixtures"
        wrong.mkdir()
        plan = {"scopes": {"owned": self.spec}, "embedded": self.embedded}
        with mock.patch.object(fixtures, "__file__", str(self.root / "tools/frozen_test_inputs.py")), \
                mock.patch.object(fixtures, "load_plan", return_value=plan), \
                mock.patch.dict(os.environ, {"P196_TEST_FIXTURE_ROOT": str(wrong)}):
            view = fixtures.fixture_root("owned")
            self.assertEqual((view / "old/data.txt").read_bytes(), self.raw)
            self.assertNotEqual(view, wrong)
            (view / "old/data.txt").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "selected identity differs"):
                fixtures.fixture_root("owned")
        self.assertEqual((self.current / "data.txt").read_bytes(), self.raw)


    def relocation_inputs(self):
        historical = fixtures.tree_digest([
            ("100644", "AgentData.txt", fixtures.pin(self.raw)["git_blob"])])
        specification = {"trees": [{
            "original": "old", "current": "current", "git_tree": historical}],
            "files": [], "embedded": []}
        binding = {
            "current": "current", "git_tree": historical,
            "current_git_tree": self.expected, "files": 1,
            "renames": [{"old": "AgentData.txt", "new": "data.txt", "mode": "100644",
                         "identity": fixtures.pin(self.raw)}],
        }
        return specification, binding

    def build_relocated(self, specification, binding):
        with mock.patch.dict(fixtures.TREE_RELOCATIONS, {"old": binding}, clear=True):
            result = fixtures.materialize(self.root, specification, {})
        self.addCleanup(result[0].cleanup)
        return result

    def test_exact_relocation_preserves_both_whole_tree_identities(self):
        specification, binding = self.relocation_inputs()
        _temp, view, records, counts = self.build_relocated(specification, binding)
        self.assertEqual((view / "old/AgentData.txt").read_bytes(), self.raw)
        self.assertFalse((view / "old/data.txt").exists())
        self.assertEqual((self.current / "data.txt").read_bytes(), self.raw)
        self.assertEqual(set(records), {"old/AgentData.txt"})
        self.assertEqual(counts, {"files": 1, "bytes": len(self.raw)})
        row = records["old/AgentData.txt"]
        self.assertEqual(row["identity"], fixtures.pin(self.raw))
        self.assertEqual(row["origin"]["physical_path"], "current/data.txt")
        self.assertEqual(row["origin"]["historical_relative_path"], "AgentData.txt")
        self.assertEqual(row["origin"]["current_relative_path"], "data.txt")
        self.assertEqual(row["origin"]["historical_tree"], binding["git_tree"])
        self.assertEqual(row["origin"]["current_tree"], binding["current_git_tree"])
        self.assertNotEqual(binding["git_tree"], binding["current_git_tree"])
        fixtures.validate_view(view, records)

    def test_original_tree_layout_remains_exact_without_relocation(self):
        specification, binding = self.relocation_inputs()
        self.current.rename(self.root / "old")
        (self.root / "old/data.txt").rename(self.root / "old/AgentData.txt")
        _temp, view, records, counts = self.build_relocated(specification, binding)
        self.assertEqual((view / "old/AgentData.txt").read_bytes(), self.raw)
        self.assertEqual(set(records), {"old/AgentData.txt"})
        self.assertEqual(records["old/AgentData.txt"]["origin"]["physical_path"],
                         "old/AgentData.txt")
        self.assertNotIn("historical_tree", records["old/AgentData.txt"]["origin"])
        self.assertEqual(counts, {"files": 1, "bytes": len(self.raw)})

    def test_relocation_rejects_changed_or_extra_current_tree_bytes(self):
        specification, binding = self.relocation_inputs()
        path = self.current / "data.txt"
        extra = self.current / "unlisted.txt"
        for kind in ("changed", "extra"):
            with self.subTest(kind=kind):
                before = set(self.base.glob("p196-frozen-test-data-*"))
                try:
                    if kind == "changed":
                        path.write_bytes(self.raw + b"changed")
                    else:
                        extra.write_bytes(b"extra")
                    with self.assertRaisesRegex(ValueError, "whole tree identity differs"):
                        self.build_relocated(specification, binding)
                    self.assertEqual(set(self.base.glob("p196-frozen-test-data-*")), before)
                finally:
                    path.write_bytes(self.raw)
                    if extra.exists():
                        extra.unlink()

    def test_relocation_rejects_wrong_original_tree_leaf_mode_or_identity(self):
        specification, binding = self.relocation_inputs()
        variants = []
        spec, selected = copy.deepcopy(specification), copy.deepcopy(binding)
        spec["trees"][0]["git_tree"] = selected["git_tree"] = "0" * 40
        variants.append((spec, selected, "historical whole tree identity differs"))
        selected = copy.deepcopy(binding)
        selected["renames"][0]["old"] = "WrongName.txt"
        variants.append((specification, selected, "historical whole tree identity differs"))
        selected = copy.deepcopy(binding)
        selected["renames"][0]["identity"]["git_blob"] = "0" * 40
        variants.append((specification, selected, "selected identity differs"))
        selected = copy.deepcopy(binding)
        selected["renames"][0]["mode"] = "100755"
        variants.append((specification, selected, "leaf mode differs"))
        selected = copy.deepcopy(binding)
        selected["renames"][0]["old"] = "other/AgentData.txt"
        variants.append((specification, selected, "exact parent"))
        for spec, selected, reason in variants:
            with self.subTest(reason=reason):
                before = set(self.base.glob("p196-frozen-test-data-*"))
                with self.assertRaisesRegex(ValueError, reason):
                    self.build_relocated(spec, selected)
                self.assertEqual(set(self.base.glob("p196-frozen-test-data-*")), before)
                self.assertEqual((self.current / "data.txt").read_bytes(), self.raw)

    def test_relocation_requires_exact_declaration_single_map_and_no_collision(self):
        specification, binding = self.relocation_inputs()
        changed = copy.deepcopy(specification)
        changed["trees"][0]["git_tree"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "fixture declaration differs"):
            self.build_relocated(changed, binding)
        selected = copy.deepcopy(binding)
        selected["renames"].append(copy.deepcopy(selected["renames"][0]))
        with self.assertRaisesRegex(ValueError, "single archived rename"):
            self.build_relocated(specification, selected)
        selected = copy.deepcopy(binding)
        selected["renames"][0]["new"] = "missing.txt"
        with self.assertRaisesRegex(ValueError, "leaf missing or ambiguous"):
            self.build_relocated(specification, selected)
        extra = self.current / "AgentData.txt"
        extra.write_bytes(self.raw)
        selected = copy.deepcopy(binding)
        selected["current_git_tree"] = fixtures.tree_digest([
            ("100644", name, fixtures.pin(self.raw)["git_blob"])
            for name in ("AgentData.txt", "data.txt")])
        selected["files"] = 2
        with self.assertRaisesRegex(ValueError, "leaf missing or ambiguous"):
            self.build_relocated(specification, selected)
        self.assertEqual(extra.read_bytes(), self.raw)


if __name__ == "__main__":
    unittest.main()
