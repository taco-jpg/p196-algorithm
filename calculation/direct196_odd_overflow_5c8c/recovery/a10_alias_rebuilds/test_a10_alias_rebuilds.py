#!/usr/bin/env python3
"""Small delta tests only: policy restriction and scoped cache invalidation.
No original archive, receipt, native ledger, network, or Lean is constructed.
"""
import copy
import runpy
import tempfile
import unittest
from pathlib import Path

M = runpy.run_path(str(Path(__file__).with_name("restore_a10_alias_rebuilds.py")))

class AliasRebuildDelta(unittest.TestCase):
    def test_exact_policy(self):
        policy = copy.deepcopy(M["EXPECTED_REBUILDS"])
        self.assertEqual(M["rebuild_policy"]({"rebuild_modules": policy}), policy)

    def test_policy_rejects_every_unapproved_difference(self):
        exact = M["EXPECTED_REBUILDS"]
        candidates = [{}, {"rebuild_modules": []},
                      {"rebuild_modules": {}}, {"rebuild_modules": None}]
        missing = copy.deepcopy(exact)
        missing.pop(next(iter(missing)))
        candidates.append({"rebuild_modules": missing})
        extra = copy.deepcopy(exact)
        extra["P196.Other"] = next(iter(exact.values())).copy()
        candidates.append({"rebuild_modules": extra})
        for field in ("old_source_sha256", "new_source_sha256"):
            wrong = copy.deepcopy(exact)
            wrong[next(iter(wrong))][field] = "0" * 64
            candidates.append({"rebuild_modules": wrong})
        for candidate in candidates:
            with self.subTest(candidate=candidate):
                with self.assertRaises(ValueError):
                    M["rebuild_policy"](candidate)

    def test_invalidates_only_the_four_named_cache_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            base = root / "lean/.lake/build/lib/lean"
            for module in M["EXPECTED_REBUILDS"]:
                for suffix in (".olean", ".trace"):
                    file = base / (module.replace(".", "/") + suffix)
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(b"old cached bytes")
            other = base / "P196/Unchanged.olean"
            other.parent.mkdir(parents=True, exist_ok=True)
            other.write_bytes(b"keep exact bytes")
            removed = M["invalidate_rebuild_outputs"](root, M["EXPECTED_REBUILDS"])
            self.assertEqual(len(removed), 4)
            self.assertTrue(all(not (root / item).exists() for item in removed))
            self.assertEqual(other.read_bytes(), b"keep exact bytes")
            self.assertEqual(M["invalidate_rebuild_outputs"](
                root, M["EXPECTED_REBUILDS"]), [])

    def test_unapproved_deletion_policy_fails_before_write(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "lean/.lake/build/lib/lean/P196/Other.olean"
            sentinel.parent.mkdir(parents=True, exist_ok=True)
            sentinel.write_bytes(b"unchanged")
            with self.assertRaises(ValueError):
                M["invalidate_rebuild_outputs"](root, {"P196.Other": {}})
            self.assertEqual(sentinel.read_bytes(), b"unchanged")

if __name__ == "__main__":
    unittest.main()
