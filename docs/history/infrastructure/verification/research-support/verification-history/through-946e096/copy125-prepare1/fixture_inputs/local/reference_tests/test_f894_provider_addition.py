"""Pure metadata tests for f894_provider_addition; never read a raw provider pair.
Run only in the separately reviewed preparation environment, with the exact
disabled text intake already materialized at H.INTAKE_ROOT.  These fixtures
are not original native evidence or a replacement for original124 validation.
"""
import copy
import hashlib
import json
import unittest
from pathlib import Path

import f894_provider_addition as H


def need(condition, message):
    if not condition:
        raise ValueError(message)


def pin(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
    }


def safe(root, relative):
    rel = Path(relative)
    need(not rel.is_absolute() and ".." not in rel.parts and str(rel) == relative,
         "Unsafe test metadata path")
    root = Path(root)
    target = root / rel
    need(target.resolve().is_relative_to(root.resolve()), "Metadata path escaped root")
    need(not target.is_symlink() and target.is_file(), "Metadata path is not a regular file")
    for parent in target.parents:
        if parent == root:
            break
        need(not parent.is_symlink(), "Symlink in metadata path")
    return target


def exact(path, expected):
    need(pin(path.read_bytes()) == expected, "Changed exact text pin")


def read(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Repeated JSON key")
            result[key] = value
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


class F894ProviderAdditionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(H.INTAKE_ROOT)
        cls.packet, cls.intake, cls.raw = H._load_metadata(
            cls.root, need, pin, exact, safe, read)
        cls.baseline = H._json(cls.raw, "input/old124/PLAN.json")
        cls.fixed = cls.baseline["providers"]
        # Explicit synthetic normalization fixture, using exact historical rows.
        # The actual adapter must first call the unchanged original driver.
        cls.normalized = {
            module: {
                "module": module, "selected_record": copy.deepcopy(row),
                "imports": copy.deepcopy(row["imports"]),
                "raw_source": H._core(row["source"]),
                "raw_object": H._core(row["object"]),
                "original_authority": {"synthetic_fixture_only": True},
            }
            for module, row in cls.fixed.items()
        }
        cls.F, cls.A, cls.R = H._verify_original_four_gates(cls.raw, need, pin)

    def changed(self, path, edit):
        raw = dict(self.raw)
        value = H._json(raw, path)
        edit(value)
        raw[path] = (json.dumps(value, indent=2) + "\n").encode()
        return raw

    def test_positive_interface_preserves_caller_and_returns_exact_pair(self):
        providers = copy.deepcopy(self.normalized)
        plan = copy.deepcopy(self.baseline)
        before = copy.deepcopy((providers, plan))
        row, pair = H.verify_local_provider(
            self.root, providers, plan, need, pin, exact, safe, read)
        self.assertEqual((providers, plan), before)
        self.assertEqual(row["selected_record"], self.F)
        self.assertEqual(row["original_authority"], self.F["authority"])
        self.assertFalse(row["canonical_pool_admission"])
        self.assertEqual([p["kind"] for p in pair], ["source", "object"])
        self.assertTrue(all(set(p) == {"module", "kind", "path", "relative", "pin"} for p in pair))
        self.assertEqual([p["pin"] for p in pair], [self.F["source"], self.F["object"]])
        self.assertFalse(row["object_transport"]["raw_blob_physical"])

    def test_reject_missing_original_provider(self):
        providers = copy.deepcopy(self.normalized)
        del providers[next(iter(providers))]
        with self.assertRaises(ValueError):
            H._unchanged_original124(providers, self.baseline, self.baseline, need)

    def test_reject_changed_original_source_identity(self):
        providers = copy.deepcopy(self.normalized)
        providers[next(iter(providers))]["raw_source"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            H._unchanged_original124(providers, self.baseline, self.baseline, need)

    def test_reject_changed_whole_original_authority_row(self):
        providers = copy.deepcopy(self.normalized)
        providers[next(iter(providers))]["selected_record"]["status"] = "FABRICATED"
        with self.assertRaises(ValueError):
            H._unchanged_original124(providers, self.baseline, self.baseline, need)

    def test_reject_preinserted_f894(self):
        providers = copy.deepcopy(self.normalized)
        providers[H.MODULE] = {"module": H.MODULE}
        with self.assertRaises(ValueError):
            H._unchanged_original124(providers, self.baseline, self.baseline, need)

    def test_reject_changed_original_raw_log(self):
        raw = dict(self.raw)
        label = self.R["stages"][2]["log"]["path"]
        raw["input/f894_original/" + label] += b"\nwarning: synthetic corruption\n"
        with self.assertRaises(ValueError):
            H._verify_original_four_gates(raw, need, pin)

    def test_reject_failed_original_completion(self):
        raw = self.changed("input/f894_original/COMPLETION.json",
                           lambda x: x.update(accepted=False, actual_stages=1))
        with self.assertRaises(ValueError):
            H._verify_original_four_gates(raw, need, pin)

    def test_reject_wrong_same_object_claim(self):
        raw = self.changed("input/f894_original/OBJECT_CUSTODY.json",
                           lambda x: x.update(same_object_equality=False))
        with self.assertRaises(ValueError):
            H._verify_copy_and_custody(raw, self.intake, self.F, self.A, need, pin)

    def test_reject_canonical_admission_claim(self):
        raw = self.changed("input/f894_original/LOCAL_COPY_RECEIPT.json",
                           lambda x: x.update(canonical_pool_admission=True))
        with self.assertRaises(ValueError):
            H._verify_copy_and_custody(raw, self.intake, self.F, self.A, need, pin)

    def test_reject_copy_path_redirect(self):
        def edit(value):
            value["copied"][1]["destination_path"] = "/tmp/unselected.olean"
        raw = self.changed("input/f894_original/LOCAL_COPY_RECEIPT.json", edit)
        with self.assertRaises(ValueError):
            H._verify_copy_and_custody(raw, self.intake, self.F, self.A, need, pin)

    def test_reject_original_provider_replay_claim(self):
        result = copy.deepcopy(self.R)
        result["restored_accepted_objects"][0]["provider_compilation_or_replay"] = True
        with self.assertRaises(ValueError):
            H._verify_original124_custody(result, self.fixed, need)

    def test_reject_changed_original_provider_object(self):
        result = copy.deepcopy(self.R)
        result["restored_accepted_objects"][0]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            H._verify_original124_custody(result, self.fixed, need)

    def test_reject_unresolved_promoted_supplier(self):
        raw = self.changed("targets/646137/EFFECTIVE_125_PLAN.json",
                           lambda x: x.update(pending_providers={H.MODULE: self.F}))
        with self.assertRaises(ValueError):
            H._verify_plan_promotions(raw, self.intake, self.fixed, self.F, self.A, need, pin)

    def test_reject_rewritten_project_projection(self):
        def edit(value):
            value["graph"][value["targets"][0]["module"]].insert(0, "Lean")
        raw = self.changed("targets/41e334/EFFECTIVE_125_PLAN.json", edit)
        with self.assertRaises(ValueError):
            H._verify_plan_promotions(raw, self.intake, self.fixed, self.F, self.A, need, pin)

    def test_reject_wrong_intake_root(self):
        with self.assertRaises(ValueError):
            H.verify_local_provider(
                self.root / "other", self.normalized, self.baseline,
                need, pin, exact, safe, read)

    def test_reject_changed_packet_pin(self):
        def bad_exact(path, expected):
            raise ValueError("Synthetic exact-pin rejection")
        with self.assertRaises(ValueError):
            H.verify_local_provider(
                self.root, self.normalized, self.baseline,
                need, pin, bad_exact, safe, read)


if __name__ == "__main__":
    unittest.main()
