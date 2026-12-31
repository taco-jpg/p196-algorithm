"""Positive and hostile-input tests for exact historical source custody.

These tests create only small text fixtures.  They do not compile Lean,
restore providers, evaluate certificates, or confer proof acceptance.
"""
import copy
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

import catalog_frozen_lean as frozen


class FrozenLeanInputTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.names = [
            "research/checkpoints/frozen-fixture/Source.lean",
            "historical/RejectedFixture.lean",
        ]
        self.raws = [b"import Lean\n-- exact historical source\n",
                     b"import Std\n-- rejected input is retained, not accepted\n"]
        files, old = [], {}
        for name, raw in zip(self.names, self.raws):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            path.chmod(0o644)
            pin = frozen.identity(raw)
            files.append({"path": name, "mode": "100644", **pin,
                          "imports": frozen.lean_source.imports(raw.decode())})
            old[name] = {"mode": "100644", "git_blob": pin["git_blob"]}
        self.inventory = {
            "commit": frozen.SNAPSHOT, "root_tree": frozen.SNAPSHOT_TREE,
            "unregistered_count": 2, "missing": [],
            "files": [{k: r[k] for k in ("path", "mode", "git_blob", "bytes")}
                      for r in files],
        }
        self.doc = {
            "schema": "p196-frozen-lean-inputs-v1",
            "snapshot_commit": frozen.SNAPSHOT,
            "snapshot_tree": frozen.SNAPSHOT_TREE,
            "scope_inventory_git_blob": frozen.INVENTORY_BLOB,
            "classification": "frozen-original-input-custody-only",
            "source_status": frozen.STATUS,
            "proof_acceptance_credit": 0, "provider_adoptions": 0,
            "native_actions": 0, "file_count": 2, "files": files,
        }
        self.original, self.current = old, copy.deepcopy(old)
        self.paths = set(self.names)

    def validate(self, doc=None, inventory=None, original=None, current=None, paths=None):
        with patch.object(frozen, "FILE_COUNT", 2):
            return frozen.validate_rows(
                self.root, self.paths if paths is None else paths,
                self.doc if doc is None else doc,
                self.inventory if inventory is None else inventory,
                self.original if original is None else original,
                self.current if current is None else current)

    def test_positive_keeps_rejected_and_source_only_as_custody(self):
        result = self.validate()
        self.assertEqual(set(result), set(self.names))
        self.assertEqual(result[self.names[0]], (frozen.ROLE, frozenset({"Lean"})))
        self.assertEqual(result[self.names[1]], (frozen.ROLE, frozenset({"Std"})))
        self.assertEqual(self.doc["proof_acceptance_credit"], 0)
        self.assertEqual(self.doc["provider_adoptions"], 0)
        self.assertEqual(self.doc["native_actions"], 0)

    def test_production_scope_is_fixed_and_separate_from_fixtures(self):
        self.assertEqual(frozen.FILE_COUNT, 607)
        self.assertEqual(frozen.SNAPSHOT, "cf4728ea95099162c42d3c51013b7abde02d32b2")
        self.assertEqual(frozen.SNAPSHOT_TREE, "250115f118be146769a71da5d498bb70ec951c32")
        self.assertEqual(frozen.INVENTORY_BLOB, "f933fbd93e6b329c4b9f4c5ed448deb9fd0ceba4")
        self.assertEqual(frozen.LEDGER_BLOB, "8ced9b150219a5b4f22ed4559de3838f809791c1")

    def test_snapshot_and_scope_mutations_rejected(self):
        mutations = [
            ("schema", "different-schema"), ("snapshot_commit", "0" * 40),
            ("snapshot_tree", "0" * 40), ("scope_inventory_git_blob", "0" * 40),
            ("file_count", 3), ("classification", "accepted-provider"),
            ("source_status", "PASS"), ("proof_acceptance_credit", 1),
            ("provider_adoptions", 1), ("native_actions", 1),
            ("proof_acceptance_credit", False),
        ]
        for key, value in mutations:
            with self.subTest(key=key, value=value):
                doc = copy.deepcopy(self.doc)
                doc[key] = value
                with self.assertRaises(ValueError):
                    self.validate(doc=doc)

    def test_extra_or_missing_ledger_fields_rejected(self):
        for kind in ("extra", "missing"):
            doc = copy.deepcopy(self.doc)
            if kind == "extra":
                doc["acceptance"] = "PASS"
            else:
                del doc["native_actions"]
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                self.validate(doc=doc)

    def test_duplicate_missing_and_extra_paths_rejected(self):
        for mode in ("duplicate", "missing", "extra"):
            doc = copy.deepcopy(self.doc)
            if mode == "duplicate":
                doc["files"][1] = copy.deepcopy(doc["files"][0])
            elif mode == "missing":
                doc["files"].pop()
            else:
                doc["files"].append(copy.deepcopy(doc["files"][0]))
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                self.validate(doc=doc)

    def test_inventory_mutations_rejected(self):
        for key, value in (("commit", "0" * 40), ("root_tree", "0" * 40),
                           ("unregistered_count", 3), ("missing", ["x"])):
            inv = copy.deepcopy(self.inventory)
            inv[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(inventory=inv)
        inv = copy.deepcopy(self.inventory)
        inv["files"][1] = copy.deepcopy(inv["files"][0])
        with self.assertRaises(ValueError):
            self.validate(inventory=inv)

    def test_declared_source_identity_and_imports_rejected(self):
        for key, value in (("git_blob", "0" * 40), ("sha256", "0" * 64),
                           ("bytes", 0), ("mode", "100755"), ("imports", ["P196.Fake"])):
            doc = copy.deepcopy(self.doc)
            doc["files"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(doc=doc)
        doc = copy.deepcopy(self.doc)
        doc["files"][0]["status"] = "accepted"
        with self.assertRaises(ValueError):
            self.validate(doc=doc)

    def test_git_tree_identity_and_coverage_rejected(self):
        for which in ("original", "current"):
            for action in ("wrong_blob", "wrong_mode", "missing", "extra"):
                rows = copy.deepcopy(getattr(self, which))
                if action == "wrong_blob":
                    rows[self.names[0]]["git_blob"] = "0" * 40
                elif action == "wrong_mode":
                    rows[self.names[0]]["mode"] = "100755"
                elif action == "missing":
                    rows.pop(self.names[0])
                else:
                    rows["unreviewed.lean"] = copy.deepcopy(rows[self.names[0]])
                with self.subTest(which=which, action=action), self.assertRaises(ValueError):
                    self.validate(**{which: rows})

    def test_actual_byte_change_rejected(self):
        (self.root / self.names[0]).write_bytes(self.raws[0] + b"-- changed\n")
        with self.assertRaises(ValueError):
            self.validate()

    def test_worktree_execute_bit_rejected(self):
        (self.root / self.names[0]).chmod(0o755)
        with self.assertRaises(ValueError):
            self.validate()

    def test_symlink_rejected(self):
        path = self.root / self.names[0]
        path.unlink()
        path.symlink_to(self.root / self.names[1])
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_inventory_path_rejected(self):
        with self.assertRaises(ValueError):
            self.validate(paths={self.names[1]})

    def test_unsafe_or_active_source_path_rejected(self):
        for bad in ("../outside.lean", "/outside.lean", "lean/P196/Active.lean"):
            doc, inv = copy.deepcopy(self.doc), copy.deepcopy(self.inventory)
            old, current = copy.deepcopy(self.original), copy.deepcopy(self.current)
            old[bad] = old.pop(self.names[0])
            current[bad] = current.pop(self.names[0])
            doc["files"][0]["path"] = bad
            inv["files"][0]["path"] = bad
            with self.subTest(path=bad), self.assertRaises(ValueError):
                self.validate(doc=doc, inventory=inv, original=old, current=current,
                              paths={bad, self.names[1]})

    def test_missing_loader_ledger_is_not_an_exemption(self):
        path = self.root / frozen.INVENTORY
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"{}\n")
        path.chmod(0o644)
        with patch.object(frozen, "git") as git:
            with self.assertRaises(ValueError):
                frozen.load(self.root, {frozen.INVENTORY}, {})
            git.assert_not_called()

    def test_corrupted_loader_documents_rejected_before_git(self):
        for name in (frozen.INVENTORY, frozen.LEDGER):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"{}\n")
            path.chmod(0o644)
        with patch.object(frozen, "git") as git:
            with self.assertRaises(ValueError):
                frozen.load(self.root, {frozen.INVENTORY, frozen.LEDGER}, {})
            git.assert_not_called()


if __name__ == "__main__":
    unittest.main()
