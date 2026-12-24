#!/usr/bin/env python3
"""Policy/deletion delta fixtures only; no Lean, network, ledger, or proof receipt."""
import copy
import runpy
import tempfile
import unittest
from pathlib import Path

M = runpy.run_path(str(Path(__file__).with_name("restore_uniform_carry_alias.py")))
LEGACY_ALIASES = {
    "P196.Direct196Overflow.AZeroTailResidue": {
        "old_source_sha256": "17239f64652b5a9429c58fd166042627fe5b0fbcf4865b31e3259f95a42c1677",
        "new_source_sha256": "68e83f5d53ed55039ed8d4dbe2309653516f873cf996af10aa7e0b1f5e88c1ee"
    },
    "P196.Direct196Overflow.AZeroTailMod11": {
        "old_source_sha256": "653209ba80fa1860996bd0517bf3131b5ede67dbfc9ad5ebc3a22247c56ee83d",
        "new_source_sha256": "b5d04804dd5ff7e5944c30652d03c53a2be4ece00b8c7cc1a56fb5227dfddfa6"
    }
}

class CarryAliasDelta(unittest.TestCase):
    def test_exact_single_policy(self):
        exact = copy.deepcopy(M["EXPECTED_REBUILDS"])
        self.assertEqual(list(exact), ["P196.Direct196Overflow.AZeroRunCarry"])
        self.assertEqual(M["rebuild_policy"]({"rebuild_modules": exact}), exact)

    def test_policy_rejects_every_unapproved_difference(self):
        exact = M["EXPECTED_REBUILDS"]
        candidates = [{}, {"rebuild_modules": []},
                      {"rebuild_modules": {}}, {"rebuild_modules": None}]
        extra = copy.deepcopy(exact)
        extra["P196.Other"] = next(iter(exact.values())).copy()
        candidates.append({"rebuild_modules": extra})
        for field in ("old_source_sha256", "new_source_sha256"):
            wrong = copy.deepcopy(exact)
            wrong[next(iter(wrong))][field] = "0" * 64
            candidates.append({"rebuild_modules": wrong})
        for module, pins in LEGACY_ALIASES.items():
            wrong = copy.deepcopy(exact)
            wrong[module] = copy.deepcopy(pins)
            candidates.append({"rebuild_modules": wrong})
        candidates.append({"rebuild_modules": copy.deepcopy(LEGACY_ALIASES)})
        self.assertEqual(len(candidates), 10)
        for candidate in candidates:
            with self.subTest(candidate=candidate):
                with self.assertRaises(ValueError):
                    M["rebuild_policy"](candidate)

    def test_invalidates_only_two_carry_paths_and_preserves_old_aliases(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            base = root / "lean/.lake/build/lib/lean"
            for module in M["EXPECTED_REBUILDS"]:
                for suffix in (".olean", ".trace"):
                    file = base / (module.replace(".", "/") + suffix)
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(b"old carry cache sentinel")
            unchanged = []
            for module in [*LEGACY_ALIASES, "P196.Unchanged"]:
                for suffix in (".olean", ".trace"):
                    file = base / (module.replace(".", "/") + suffix)
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(b"keep exact sentinel bytes")
                    unchanged.append(file)
            removed = M["invalidate_rebuild_outputs"](root, M["EXPECTED_REBUILDS"])
            self.assertEqual(len(removed), 2)
            self.assertEqual(set(removed), {
                "lean/.lake/build/lib/lean/P196/Direct196Overflow/AZeroRunCarry.olean",
                "lean/.lake/build/lib/lean/P196/Direct196Overflow/AZeroRunCarry.trace"})
            self.assertTrue(all(not (root / item).exists() for item in removed))
            self.assertTrue(all(file.read_bytes() == b"keep exact sentinel bytes"
                                for file in unchanged))
            self.assertEqual(M["invalidate_rebuild_outputs"](
                root, M["EXPECTED_REBUILDS"]), [])

    def test_legacy_deletion_policy_fails_before_any_write(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "lean/.lake/build/lib/lean/P196/Direct196Overflow/AZeroTailResidue.olean"
            sentinel.parent.mkdir(parents=True, exist_ok=True)
            sentinel.write_bytes(b"unchanged")
            with self.assertRaises(ValueError):
                M["invalidate_rebuild_outputs"](root, LEGACY_ALIASES)
            self.assertEqual(sentinel.read_bytes(), b"unchanged")

if __name__ == "__main__":
    unittest.main()
