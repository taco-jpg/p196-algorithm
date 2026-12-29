"""Check exact historical evidence exceptions without changing proof receipts."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

import check_documentation_language as language


class EmbeddedEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.source = language.VERIFICATION_EVIDENCE
        self.companion = language.EVIDENCE_ENGLISH
        self.paths = [self.source, self.companion, language.EXCEPTION_MANIFEST]
        delta = {"old": "Source \u548c target agree only if the bound holds.",
                 "current": "Source \u548c target agree only if the bound holds. No witness is supplied.",
                 "path": "lean/registry.d/Example.json", "field": "Example.scope",
                 "rechecked_in_current_addition_run": True}
        self.value = {
            "historical_4901_snapshot": {"current_source_identity": {
                "post_full_baseline_registry_delta": copy.deepcopy(delta),
                "status": "passed", "source_sha256": "a" * 64,
                "accepted_keys": ["unchanged-key"]}},
            "historical_current_source_bindings": [
                {"input_binding": {"post_full_baseline_registry_delta": copy.deepcopy(delta)}}
                for _ in range(9)],
            "historical_verified_extensions": [{}, {
                "input_binding": {"post_full_baseline_registry_delta": copy.deepcopy(delta)}}],
            "current_active_scope": "Existing evidence only. No new proof execution."
        }
        source_raw = self.put(self.source, self.value)
        self.english = {
            "schema": 1, "source": self.source, "source_sha256": self.sha(source_raw),
            "scope_readings": {key: delta[key].replace("\u548c", "and") for key in ("old", "current")}}
        companion_raw = self.put(self.companion, self.english)
        prefixes = [["historical_4901_snapshot", "current_source_identity"]]
        prefixes += [["historical_current_source_bindings", index, "input_binding"] for index in range(9)]
        prefixes += [["historical_verified_extensions", 1, "input_binding"]]
        self.group = {
            "path": self.source, "sha256": self.sha(source_raw),
            "english_companion": self.companion, "english_sha256": self.sha(companion_raw),
            "reason": "Exact historical input strings with separate English readings.",
            "fields": [{"pointer": prefix + ["post_full_baseline_registry_delta", key],
                        "original_sha256": self.sha(delta[key].encode()),
                        "english_pointer": ["scope_readings", key]}
                       for prefix in prefixes for key in ("old", "current")]}
        self.manifest()

    @staticmethod
    def sha(raw):
        return hashlib.sha256(raw).hexdigest()

    def put(self, name, value):
        raw = (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode()
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return raw

    def manifest(self):
        self.put(language.EXCEPTION_MANIFEST, {
            "schema": 1, "exceptions": [], "embedded_evidence": [self.group]})

    def findings(self):
        return language.check(self.root, self.paths)[1]

    def refresh_bindings(self):
        """Simulate reviewed file hashes; field allowlists still must be enforced."""
        self.group["sha256"] = self.sha(self.put(self.source, self.value))
        self.english["source_sha256"] = self.group["sha256"]
        self.group["english_sha256"] = self.sha(self.put(self.companion, self.english))
        self.manifest()

    def test_22_exact_values_pass_without_mutating_source_or_receipt(self):
        before = (self.root / self.source).read_bytes()
        original = copy.deepcopy(self.value)
        self.assertEqual(len(self.group["fields"]), 22)
        self.assertEqual(language.check(self.root, self.paths), (3, []))
        self.assertEqual((self.root / self.source).read_bytes(), before)
        self.assertEqual(self.value, original)
        self.assertEqual(json.loads(before), original)

    def test_stale_source_file_hash_fails(self):
        with (self.root / self.source).open("a") as stream:
            stream.write("\n")
        self.assertTrue(any("SHA-256 changed" in f.excerpt for f in self.findings()))
        self.assertEqual(sum(f.path == self.source for f in self.findings()), 22)

    def test_stale_original_string_hash_fails(self):
        self.group["fields"][0]["original_sha256"] = "0" * 64
        self.manifest()
        self.assertTrue(any("string SHA-256 changed" in f.excerpt for f in self.findings()))

    def test_stale_companion_hash_fails(self):
        self.english["scope_readings"]["old"] += " Altered reading."
        self.put(self.companion, self.english)
        self.assertTrue(any("companion SHA-256 changed" in f.excerpt for f in self.findings()))

    def test_untracked_missing_and_symlinked_companion_fail(self):
        self.assertTrue(language.check(self.root, [self.source, language.EXCEPTION_MANIFEST])[1])
        path = self.root / self.companion
        path.unlink()
        self.assertTrue(self.findings())
        path.symlink_to(self.root / self.source)
        self.assertTrue(self.findings())

    def test_nonenglish_companion_fails_even_with_refreshed_hash(self):
        self.english["scope_readings"]["old"] = "Still \u548c mixed."
        self.refresh_bindings()
        self.assertTrue(any("reading contains CJK" in f.excerpt for f in self.findings()))

    def test_unrelated_field_still_fails_after_file_hash_review(self):
        self.value["current_active_scope"] = "Unreviewed \u548c new prose."
        self.refresh_bindings()
        findings = self.findings()
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].path, self.source)
        self.assertIn("Unreviewed", findings[0].excerpt)

    def test_keys_and_unlisted_duplicate_values_are_not_excepted(self):
        self.value["new\u548cfield"] = self.value["historical_4901_snapshot"]["current_source_identity"][
            "post_full_baseline_registry_delta"]["old"]
        self.refresh_bindings()
        findings = self.findings()
        self.assertEqual(len(findings), 2)
        self.assertEqual({f.path for f in findings}, {self.source})

    def test_only_historical_old_current_pointers_are_allowed(self):
        for pointer in (["current_active_scope"],
                        ["historical_4901_snapshot", "current_source_identity", "status"],
                        ["historical_current_source_bindings", True, "input_binding",
                         "post_full_baseline_registry_delta", "old"]):
            with self.subTest(pointer=pointer):
                self.group["fields"][0]["pointer"] = pointer
                self.manifest()
                self.assertTrue(any("Only exact historical" in f.excerpt for f in self.findings()))

    def test_missing_duplicate_and_wrong_english_pointers_fail(self):
        original = copy.deepcopy(self.group["fields"])
        for change in ("missing", "duplicate", "english"):
            with self.subTest(change=change):
                self.group["fields"] = copy.deepcopy(original)
                if change == "missing":
                    self.group["fields"][0]["pointer"][0] = "historical_current_source_bindings"
                elif change == "duplicate":
                    self.group["fields"].append(copy.deepcopy(self.group["fields"][0]))
                else:
                    self.group["fields"][0]["english_pointer"] = ["scope_readings", "current"]
                self.manifest()
                self.assertTrue(self.findings())

    def test_companion_must_identify_the_exact_original(self):
        self.english["source_sha256"] = "f" * 64
        self.group["english_sha256"] = self.sha(self.put(self.companion, self.english))
        self.manifest()
        self.assertTrue(any("identify its exact original" in f.excerpt for f in self.findings()))

    def test_manifest_cannot_except_another_json_document(self):
        self.group["path"] = "docs/catalog/summary.json"
        self.manifest()
        self.assertTrue(any("Only the named historical" in f.excerpt for f in self.findings()))


if __name__ == "__main__":
    unittest.main()
