from pathlib import Path
import subprocess
import tempfile
import unittest
import json
from checkpoint_history import required_commits

AAEC_COMMIT = "3f9c7b11fd03445bef34094afc33fdd6512778e1"


def aaec_source_projection():
    # Exact consumed projection of original manifest Git blob
    # 7f8ef8e73c98555ea4666a1a91e563e7efc5fcfe. This is metadata, not a proof fixture.
    return {
        "schema": "p196.canonical_right_changed_gate.v1",
        "source_commit": AAEC_COMMIT,
        "source_files": {
            "docs/audit/preservation_changes.json": {
                "sha256": "9f5f3ed5bf0ac587050523f07e424bf729e499705e0d22e3d7eff83888b906eb",
                "bytes": 168896,
            }
        },
    }

class CheckpointHistoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.write("docs/history/physical_migration.json", json.dumps({"schema_version":1,"base_commit":"a"*40}))
        self.write("tools/audit_checkpoints.py", "COMPACT21_RECOVERY_SOURCE = '"+"b"*40+"'\n"+
                   "HISTORICAL_TRANSPORT_BINDINGS = {'first': {'output_commit': '"+"c"*40+"'}}\n"+
                   "HISTORICAL_CHECKPOINT_DOCUMENTS = {'second': {'source_commit': '"+"d"*40+"'}}\n"+
                   "STRICT_PACKET_SCHEMAS = {'p196-labelled21-query-source-manifest-v1', "
                   "'p196-labelled21-query-assignments-publication-v1', "
                   "'p196-canonical-positive-sample-provenance-publication-v1'}\n")
    def tearDown(self):
        self.temp.cleanup()
    def write(self, name, content):
        path = self.root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        subprocess.run(["git", "-C", str(self.root), "add", name], check=True)
    def test_named_variants_and_literal_contracts_are_included(self):
        self.write("research/bands/phase-mass/source_manifest-fresh-c479ac69.json", json.dumps({"source_commit":"e"*40}))
        self.write("research/orbit196/receipt/source_manifest.json", json.dumps({"verified_source_commit":"f"*40}))
        self.assertTrue({letter*40 for letter in "abcdef"}.issubset(required_commits(self.root)))
    def test_untracked_cache_manifest_does_not_add_history(self):
        path=self.root/"lean/.lake/source_manifest.json"
        path.parent.mkdir(parents=True)
        path.write_text(json.dumps({"source_commit":"e"*40}))
        self.assertNotIn("e"*40,required_commits(self.root))
    def test_bad_exact_identity_fails(self):
        self.write("research/bands/phase-mass/source_manifest.json",json.dumps({"source_commit":"main"}))
        with self.assertRaises(ValueError):
            required_commits(self.root)
    def test_missing_contract_fails_instead_of_underfetching(self):
        self.write("tools/audit_checkpoints.py","COMPACT21_RECOVERY_SOURCE = '"+"b"*40+"'\n")
        with self.assertRaises(ValueError):
            required_commits(self.root)

    def test_aaec_manifest_source_files_requires_exact_original_source(self):
        self.write("reports/boundaries/right-constraints/evidence/manifest.json",
                   json.dumps(aaec_source_projection()))
        # The current preservation file is intentionally a different size;
        # the collector must not let current bytes replace the pinned context.
        self.write("docs/audit/preservation_changes.json", "x" * 175164)
        self.assertIn(AAEC_COMMIT, required_commits(self.root))

    def test_named_sources_uses_verified_commit_without_falling_back(self):
        value = {"source_commit": "main", "verified_source_commit": "e" * 40,
                 "sources": {"retained": {"path": "proof.lean", "sha256": "1" * 64}}}
        self.write("research/certificates/manifest.json", json.dumps(value))
        self.assertIn("e" * 40, required_commits(self.root))

    def test_source_files_precedes_named_sources(self):
        value = aaec_source_projection()
        value.update(verified_source_commit="e" * 40,
                     sources={"retained": {"path": "proof.lean", "sha256": "1" * 64}})
        self.write("reports/boundaries/manifest.json", json.dumps(value))
        found = required_commits(self.root)
        self.assertIn(AAEC_COMMIT, found)
        self.assertNotIn("e" * 40, found)

    def test_legacy_source_manifest_filename_cannot_mask_consumed_source_files(self):
        value = aaec_source_projection()
        value["verified_source_commit"] = "e" * 40
        self.write("reports/boundaries/source_manifest.json", json.dumps(value))
        found = required_commits(self.root)
        self.assertIn(AAEC_COMMIT, found)
        self.assertIn("e" * 40, found)

    def test_preceding_generic_file_maps_do_not_add_unused_source_context(self):
        for mapping in ({"proof.lean": {"sha256": "1" * 64}}, [{"path": "proof.lean"}]):
            with self.subTest(mapping=mapping):
                value = aaec_source_projection()
                value["files"] = mapping
                self.write("research/boundaries/manifest.json", json.dumps(value))
                self.assertNotIn(AAEC_COMMIT, required_commits(self.root))

    def test_transport_and_progress_metadata_do_not_use_generic_source_fields(self):
        for marker in ({"entries": []}, {"role": "partial-build-progress; not a theorem or verification receipt"}):
            with self.subTest(marker=marker):
                value = aaec_source_projection()
                value.update(marker)
                self.write("research/boundaries/manifest.json", json.dumps(value))
                self.assertNotIn(AAEC_COMMIT, required_commits(self.root))

    def test_unconsumed_commit_fields_and_nonmanifest_json_do_not_add_context(self):
        self.write("research/boundaries/manifest.json", json.dumps({
            "source_commit": AAEC_COMMIT, "source_intake_files": {"proof": {"sha256": "1" * 64}},
            "diagnostic": {"source_commit": "e" * 40}}))
        self.write("research/boundaries/notes.json", json.dumps(aaec_source_projection()))
        found = required_commits(self.root)
        self.assertNotIn(AAEC_COMMIT, found)
        self.assertNotIn("e" * 40, found)

    def test_malformed_generic_source_digest_is_not_a_supported_source_role(self):
        value = aaec_source_projection()
        value["source_files"]["docs/audit/preservation_changes.json"]["sha256"] = "invalid"
        self.write("research/boundaries/manifest.json", json.dumps(value))
        self.assertNotIn(AAEC_COMMIT, required_commits(self.root))

    def test_consumed_generic_source_commit_must_be_exact(self):
        value = aaec_source_projection()
        value["source_commit"] = "main"
        self.write("research/boundaries/manifest.json", json.dumps(value))
        with self.assertRaises(ValueError):
            required_commits(self.root)

    def test_renamed_manifest_retains_its_original_selection_role(self):
        self.write("docs/history/physical_migration.json", json.dumps({
            "schema_version": 1, "base_commit": "a" * 40, "moves": [{
                "old_path": "reports/research/AAECCanonicalRightGate/manifest.json",
                "new_path": "reports/boundaries/right-constraints/source-identities.json"}]}))
        self.write("reports/boundaries/right-constraints/source-identities.json",
                   json.dumps(aaec_source_projection()))
        self.assertIn(AAEC_COMMIT, required_commits(self.root))

    def test_renamed_legacy_source_manifest_preserves_existing_context_rule(self):
        self.write("docs/history/physical_migration.json", json.dumps({
            "schema_version": 1, "base_commit": "a" * 40, "moves": [{
                "old_path": "reports/research/Example/source_manifest.json",
                "new_path": "reports/boundaries/source-identity.json"}]}))
        self.write("reports/boundaries/source-identity.json", json.dumps({"source_commit": "e" * 40}))
        self.assertIn("e" * 40, required_commits(self.root))

    def test_missing_or_escaping_mapped_manifest_fails_closed(self):
        for destination in ("reports/boundaries/absent.json", "../escape.json"):
            with self.subTest(destination=destination):
                self.write("docs/history/physical_migration.json", json.dumps({
                    "schema_version": 1, "base_commit": "a" * 40, "moves": [{
                        "old_path": "reports/research/Example/manifest.json",
                        "new_path": destination}]}))
                with self.assertRaises(ValueError):
                    required_commits(self.root)

    def test_selected_manifest_symlink_fails_closed(self):
        original = self.root / "source.json"
        original.write_text(json.dumps(aaec_source_projection()))
        target = self.root / "research/boundaries/manifest.json"
        target.parent.mkdir(parents=True)
        target.symlink_to(original)
        subprocess.run(["git", "-C", str(self.root), "add", "research/boundaries/manifest.json"], check=True)
        with self.assertRaises(ValueError):
            required_commits(self.root)

if __name__ == "__main__":
    unittest.main()
