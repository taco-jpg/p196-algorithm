"""Preserve earlier recovered source archives across later complete audits."""
import ast
import hashlib
from pathlib import Path
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parent / "maintenance" / "finalize_organization.py"
tree = ast.parse(SOURCE.read_text())
selected = [n for n in tree.body if isinstance(n, ast.FunctionDef)
            and n.name in {"require", "sha", "retain_recovered_archive"}]
if len(selected) != 3:
    raise AssertionError("Historical preservation functions are missing")
namespace = {"hashlib": hashlib}
exec(compile(ast.Module(body=selected, type_ignores=[]), str(SOURCE), "exec"), namespace)
retain = namespace["retain_recovered_archive"]

class HistoricalRecoveryPreservationTests(unittest.TestCase):
    def test_first_and_identical_repeated_archive_have_one_identity(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            first = retain(root, b"first exact history")
            self.assertEqual(first.name, "organization_merge_historical_sources.tar.gz")
            self.assertEqual(retain(root, b"first exact history"), first)
            self.assertEqual(first.read_bytes(), b"first exact history")
            self.assertEqual(len(list(first.parent.iterdir())), 1)

    def test_later_history_preserves_original_and_both_audit_discovery_paths(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            original = retain(root, b"earlier exact history")
            later = retain(root, b"newly recovered source")
            self.assertNotEqual(original, later)
            self.assertEqual(original.read_bytes(), b"earlier exact history")
            self.assertEqual(later.read_bytes(), b"newly recovered source")
            self.assertEqual(later.name, "organization_merge_historical_sources_" +
                             hashlib.sha256(b"newly recovered source").hexdigest() + ".tar.gz")
            self.assertEqual(retain(root, b"newly recovered source"), later)
            self.assertEqual(set(original.parent.glob("organization_merge_historical_sources*.tar.gz")),
                             {original, later})

    def test_conflicting_named_archive_is_rejected_without_any_overwrite(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            original = retain(root, b"earlier exact history")
            candidate = original.parent / ("organization_merge_historical_sources_" +
                hashlib.sha256(b"newly recovered source").hexdigest() + ".tar.gz")
            candidate.write_bytes(b"conflicting retained bytes")
            with self.assertRaisesRegex(ValueError, "conflicting bytes"):
                retain(root, b"newly recovered source")
            self.assertEqual(original.read_bytes(), b"earlier exact history")
            self.assertEqual(candidate.read_bytes(), b"conflicting retained bytes")

if __name__ == "__main__":
    unittest.main()
