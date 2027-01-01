"""Verify migrated catalog navigation, scope preservation and payload binding."""
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import research_catalog as catalog
from catalog_source_payload import LEGACY_PATH, SOURCE_PATH, decode_source_catalog
import source_coverage
from physical_migration import DEFAULT_MANIFEST, git_blob, load_migration


class CatalogMigrationTests(unittest.TestCase):
    source_old = "results/Agent7.md"
    source_new = "results/carry/finite-return/conditional-theorem.md"
    audit_new = "reports/formalization/source-coverage.md"
    module_new = "P196.Carry.FiniteReturn"

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.git("init", "--quiet")
        self.entry = {"scope": "Conditional claim in results/Agent7.md; no accepting witness.",
                      "roots": ["P196.Agent7.Result"], "modules": ["P196.Agent7.Result"],
                      "endpoints": ["P196.Agent7.result"],
                      "endpoint_modules": {"P196.Agent7.result": "P196.Agent7.Result"},
                      "origin": {"source": [self.source_old, "1" * 40, "Frozen/Old.lean"]}}
        self.source_text = "# Conditional theorem\n**LEAN-VERIFIED.** No accepting witness is supplied.\nSee P196.Agent7.Result and calculation/Agent7/run.py.\n"
        annotation = {
            "coverage_documents": list(catalog.STATEMENT_AUDITS),
            "navigation_only": ["docs/audit/ORGANIZATION_2026-12-23.md"],
            "canonical_claim_clusters": [{"id": "conditional-return", "sources": [self.source_old],
                                           "canonical_packages": ["Agent7"]}],
            "reviewed_sources": {self.source_old: {
                "disposition": "registered_scope_documented", "packages": ["Agent7"],
                "remaining": ["A computational control still needs a complete certificate."],
                "open_research": ["Construct an accepted witness."],
                "evidence": [self.source_old + "#conditional", "calculation/Agent7/run.py"],
                "parallel_review_provenance": {"ref": "2" * 40, "source_path": self.source_old},
                "source_sha256": hashlib.sha256(self.source_text.encode()).hexdigest()}}}
        files = {
            "lean/registry.json": json.dumps({"projects": {}}).encode(),
            "lean/registry.d/Agent7.json": json.dumps({"Agent7": self.entry}).encode(),
            "lean/P196/Agent7/Result.lean": b"namespace P196.Agent7\ntheorem result : True := True.intro\nend P196.Agent7\n",
            self.source_old: self.source_text.encode(),
            source_coverage.ANNOTATION_PATH: json.dumps(annotation).encode(),
            "reports/PaperProofCoverage.md": (
                "# Existing scope\n| Source | Mapping | Qualification |\n| --- | --- | --- |\n"
                "| [Agent7](../results/Agent7.md) | **Registered mixed-claim source**: conditional theorem. | No witness supplied. |\n").encode(),
            "reports/PaperProofLegacyAudit.md": b"# Historical assessment\n",
            "reports/PaperProofRecentAudit.md": (
                "# Recent assessment\n| Source | Statement | Mapping | Qualification |\n| --- | --- | --- | --- |\n"
                "| [Agent7](../results/Agent7.md) | The exact conditional statement. | Agent7 proves the conditional result. | No witness supplied. |\n").encode(),
            "reports/PaperProofAutomatonAudit.md": b"# Automaton assessment\n",
            "calculation/Agent7/README.md": b"# Finite controls\nCOMPUTED. Control results only.\n",
            "calculation/Agent7/run.py": b"print('fixture only')\n",
            "docs/FOCUS_SWARM.md": b"# Historical direction\nAn old open question.\n",
            "docs/audit/ORGANIZATION_2026-12-23.md": b"# Maintenance history\n",
            "reports/research/W20Assembly/verification.json": b'{"scope":"old exact receipt"}\n',
            "docs/catalog/extra.json": b'{"unique":"additional catalog input"}\n',
            "docs/catalog/physical_migration.json": b'{"different":"ordinary input"}\n',
        }
        for name in catalog.OUTPUTS:
            original_name = LEGACY_PATH if name == SOURCE_PATH else name
            files[original_name] = (b"{}\n" if original_name.endswith(".json") else gzip.compress(b"header\n", mtime=0)
                                    if original_name.endswith(".gz") else b"# Previous generated output\n")
        self.baseline_bytes = dict(files)
        for name, raw in files.items():
            self.put(name, raw)
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "baseline catalog")
        self.document = {"schema_version": 1, "base_commit": self.git("rev-parse", "HEAD").decode().strip(),
                         "scope": "subject migration fixture", "moves": [], "edits": []}
        self.move(self.source_old, self.source_new)
        self.move("lean/P196/Agent7/Result.lean", "lean/P196/Carry/FiniteReturn.lean")
        current_entry = {**self.entry, "roots": [self.module_new], "modules": [self.module_new],
                         "endpoint_modules": {"P196.Agent7.result": self.module_new}}
        self.move("lean/registry.d/Agent7.json", "lean/registry.d/carry/finite-return.json",
                  json.dumps({"Agent7": current_entry}).encode())
        for old, new in [
                ("reports/PaperProofCoverage.md", self.audit_new),
                ("reports/PaperProofLegacyAudit.md", "reports/formalization/legacy-claims.md"),
                ("reports/PaperProofRecentAudit.md", "reports/formalization/recent-claims.md"),
                ("reports/PaperProofAutomatonAudit.md", "reports/formalization/automata-claims.md"),
                ("calculation/Agent7/README.md", "calculation/carry/finite-return/README.md"),
                ("calculation/Agent7/run.py", "calculation/carry/finite-return/run.py"),
                ("docs/FOCUS_SWARM.md", "docs/history/research-directions.md"),
                ("docs/audit/ORGANIZATION_2026-12-23.md", "docs/history/organization-december.md"),
                ("reports/research/W20Assembly/verification.json", "research/verification/carry/assembly.json")]:
            self.move(old, new)
        self.save()

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True).stdout

    def put(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def edit(self, name, before, after):
        self.document["edits"] = [row for row in self.document["edits"] if row["path"] != name]
        if before != after:
            self.document["edits"].append({"path": name, "old_blob": git_blob(before), "new_blob": git_blob(after),
                                            "reason": "Reviewed reference update or exact generator output."})

    def move(self, old, new, after=None):
        before = (self.root / old).read_bytes()
        after = before if after is None else after
        (self.root / old).unlink()
        self.put(new, after)
        self.document["moves"].append({"old_path": old, "new_path": new, "old_blob": git_blob(before),
                                        "new_blob": git_blob(after), "old_mode": "100644", "new_mode": "100644",
                                        "reason": "Group by mathematical subject."})
        self.edit(new, before, after)

    def save(self):
        self.put(DEFAULT_MANIFEST, json.dumps(self.document, indent=2, sort_keys=True).encode() + b"\n")

    def render(self):
        with patch.object(catalog, "ROOT", self.root):
            return catalog.render()

    def write_catalog(self):
        # Adding output edit records changes map length once. Hash fields have
        # fixed width, so a second generation reaches an exact stable output.
        for _ in range(2):
            outputs, summary = self.render()
            for name, value in outputs.items():
                raw = value if isinstance(value, bytes) else value.encode()
                if name == SOURCE_PATH:
                    if (self.root / LEGACY_PATH).exists():
                        self.move(LEGACY_PATH, SOURCE_PATH, raw)
                    else:
                        self.put(name, raw)
                        row = next(x for x in self.document["moves"] if x["old_path"] == LEGACY_PATH)
                        row["new_blob"] = git_blob(raw)
                        self.edit(name, self.baseline_bytes[LEGACY_PATH], raw)
                else:
                    self.put(name, raw)
                    self.edit(name, self.baseline_bytes[name], raw)
            self.save()
        outputs, summary = self.render()
        for name, value in outputs.items():
            self.assertEqual((self.root / name).read_bytes(), value if isinstance(value, bytes) else value.encode())
        return outputs, summary

    def independent_audit(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "audit.json"
            result = subprocess.run([sys.executable, "-B", str(Path(catalog.__file__).with_name("audit_catalog_payloads.py")),
                                     "--root", str(self.root), "--output", str(output)],
                                    capture_output=True, text=True)
            self.assertTrue(output.is_file(), result.stdout + result.stderr)
            return result.returncode, json.loads(output.read_text())

    def test_every_source_uses_current_paths_without_changing_claim_scope(self):
        outputs, summary = self.render()
        sources = {row["path"]: row for row in json.loads(decode_source_catalog(outputs[SOURCE_PATH]))}
        row = sources[self.source_new]
        self.assertNotIn(self.source_old, sources)
        self.assertEqual(row["status"], "registered-result-with-separate-claims")
        self.assertEqual(row["explicit_registry_references"], ["Agent7"])
        self.assertEqual(row["specific_remaining_obligations"], ["A computational control still needs a complete certificate."])
        self.assertEqual(row["open_research_separate_from_formalization"], ["Construct an accepted witness."])
        self.assertFalse(row["complete_document_formalization_asserted"])
        self.assertEqual(row["curated_review"]["parallel_review_provenance"]["source_path"], self.source_old)
        self.assertEqual(row["curated_review"]["evidence"], [self.source_new + "#conditional", "calculation/carry/finite-return/run.py"])
        self.assertEqual(row["coverage_assessment"]["evidence"], self.audit_new)
        recent = next(item for item in row["audit_rows"] if item["audit"].endswith("recent-claims.md"))
        self.assertEqual(recent["statement"], "The exact conditional statement.")
        self.assertEqual(row["computation_bundles"], ["calculation/carry/finite-return"])
        self.assertEqual(sources["docs/history/research-directions.md"]["status"], "historical-research-record")
        self.assertEqual(sources["docs/history/organization-december.md"]["status"], "navigation-or-maintenance")
        project = json.loads(outputs["docs/catalog/projects.json"])[0]
        self.assertEqual(project["origin"], self.entry["origin"])
        self.assertEqual(project["origin_sources"], [self.source_new])
        self.assertEqual(project["registry"], "lean/registry.d/carry/finite-return.json")
        self.assertIn("../reports/formalization/source-coverage.md", outputs["docs/FORMALIZATION_BACKLOG.md"])
        self.assertNotIn("](../reports/PaperProofCoverage.md)", outputs["docs/FORMALIZATION_BACKLOG.md"])
        self.assertEqual(summary["coverage_metadata"]["canonical_claim_clusters"][0]["sources"], [self.source_new])

    def test_only_canonical_union_map_has_blank_input_hash_and_stable_generation(self):
        outputs, summary = self.write_catalog()
        rows = {row["path"]: row for row in csv.DictReader(io.StringIO(outputs["docs/catalog/files.csv"]))}
        binding = rows[DEFAULT_MANIFEST]
        self.assertEqual(binding["sha256"], "")
        self.assertEqual(binding["kind"], "generated-input-binding")
        self.assertEqual(binding["entry_type"], "generated-input-binding")
        self.assertEqual(binding["bytes"], str((self.root / DEFAULT_MANIFEST).stat().st_size))
        self.assertEqual(summary["input_binding_metadata"], [DEFAULT_MANIFEST])
        for name in ("docs/catalog/extra.json", "docs/catalog/physical_migration.json", source_coverage.ANNOTATION_PATH):
            self.assertEqual(rows[name]["sha256"], hashlib.sha256((self.root / name).read_bytes()).hexdigest())
        self.assertEqual(rows["research/verification/carry/assembly.json"]["evidence_status"], "maintenance-or-build-input")
        self.assertEqual(load_migration(self.root).validate(), [])
        code, audit = self.independent_audit()
        self.assertEqual(code, 0, audit)
        self.assertEqual(audit["counts"]["input_binding_metadata_validated"], 1)

    def test_independent_audit_rejects_blank_hash_for_any_other_catalog_input(self):
        outputs, _ = self.write_catalog()
        rows = list(csv.DictReader(io.StringIO(outputs["docs/catalog/files.csv"])))
        row = next(row for row in rows if row["path"] == "docs/catalog/physical_migration.json")
        row["sha256"] = ""
        row["entry_type"] = "generated-input-binding"
        raw = catalog.csv_text(rows, catalog.FILE_FIELDS).encode()
        self.put("docs/catalog/files.csv", raw)
        self.edit("docs/catalog/files.csv", self.baseline_bytes["docs/catalog/files.csv"], raw)
        self.save()
        code, audit = self.independent_audit()
        self.assertNotEqual(code, 0)
        self.assertTrue(any(item["kind"] == "file-sha256" and item["path"] == "docs/catalog/physical_migration.json"
                            for item in audit["errors"]), audit)

    def test_independent_audit_rejects_changed_navigation_metadata(self):
        outputs, _ = self.write_catalog()
        original = json.loads(outputs["docs/catalog/projects.json"])
        self.assertEqual(original[0]["display_name"], "Finite return")
        self.assertEqual(original[0]["subject"], "carry")
        self.assertEqual(original[0]["citation_anchor"], "agent7")
        for field, changed, expected in (
                ("display_name", "An unrelated result", "project-display-name"),
                ("subject", "unrelated", "project-subject"),
                ("citation_anchor", "unrelated", "project-citation-identity"),
                ("title", "An unsupported title", "project-title")):
            with self.subTest(field=field):
                rows = json.loads(json.dumps(original))
                rows[0][field] = changed
                raw = catalog.json_text(rows).encode()
                self.put("docs/catalog/projects.json", raw)
                self.edit("docs/catalog/projects.json", self.baseline_bytes["docs/catalog/projects.json"], raw)
                self.save()
                code, audit = self.independent_audit()
                self.assertNotEqual(code, 0)
                self.assertTrue(any(item["kind"] == expected and item.get("group") == "Agent7"
                                    for item in audit["errors"]), audit)

    def test_blank_union_hash_never_waives_full_migration_validation(self):
        self.write_catalog()
        self.document["moves"][0]["new_blob"] = "0" * 40
        self.save()
        with self.assertRaisesRegex(ValueError, "Physical migration validation failed"):
            self.render()
        code, audit = self.independent_audit()
        self.assertNotEqual(code, 0)
        self.assertTrue(any(item["kind"] == "physical-migration-validation" for item in audit["errors"]))

    def test_subject_computation_roots_group_at_topic_and_family(self):
        migration = load_migration(self.root)
        for name in ("calculation/carry/finite-return/nested/run.py",
                     "reproduction/carry/finite-return/nested/run.py",
                     "results/carry/finite-return/nested/output.json"):
            self.assertEqual(catalog.computation_bundle(name, migration=migration), "/".join(name.split("/")[:3]))

    def test_independent_payload_audit_preserves_excluded_lean_and_optional_scope(self):
        draft = "research/certificates/metadata-fixture/unfinished.lean"
        self.put(draft, b"import P196.NotEstablished\n-- retained unverified snapshot\n")
        fragment = "lean/registry.d/carry/finite-return.json"
        value = json.loads((self.root / fragment).read_text())
        value["Agent7"].pop("scope")
        raw = json.dumps(value).encode()
        self.put(fragment, raw)
        original = self.baseline_bytes["lean/registry.d/Agent7.json"]
        self.edit(fragment, original, raw)
        next(row for row in self.document["moves"] if row["new_path"] == fragment)["new_blob"] = git_blob(raw)
        self.save()
        outputs, summary = self.write_catalog()
        self.assertEqual(summary["active_lean_modules"], 1)
        self.assertEqual(summary["excluded_lean_sources"], 1)
        code, audit = self.independent_audit()
        self.assertEqual(code, 0, audit)
        rows = list(csv.DictReader(io.StringIO(outputs["docs/catalog/files.csv"])))
        row = next(row for row in rows if row["path"] == draft)
        self.assertEqual(row["imports"], "P196.NotEstablished")
        self.assertEqual(row["sha256"], hashlib.sha256((self.root / draft).read_bytes()).hexdigest())
        row.update(kind="formalization", evidence_status="registered-lean-source", registered_projects="Agent7")
        changed = catalog.csv_text(rows, catalog.FILE_FIELDS).encode()
        self.put("docs/catalog/files.csv", changed)
        self.edit("docs/catalog/files.csv", self.baseline_bytes["docs/catalog/files.csv"], changed)
        self.save()
        code, audit = self.independent_audit()
        self.assertNotEqual(code, 0)
        errors = {item["kind"] for item in audit["errors"] if item.get("path") == draft}
        self.assertTrue({"excluded-lean-kind", "excluded-lean-evidence", "excluded-lean-ownership"} <= errors)

    def translated_registry_fixture(self):
        fragment = "lean/registry.d/carry/finite-return.json"
        value = json.loads((self.root / fragment).read_text())
        entry = value["Agent7"]
        entry["title"] = "Finite \u548c conditional"
        entry["scope"] = "Conditional claim \u548c results/Agent7.md; no accepting witness."
        entry["origin"]["status"] = "Preserved \u548c reviewed"
        entry["origin"]["provenance_note"] = "Historical source identifiers remain exact."
        rows = []
        for field, english in (("title", "Finite and conditional"),
                               ("scope", "Conditional claim and results/Agent7.md; no accepting witness."),
                               ("origin.status", "Preserved and reviewed")):
            pointer = ["Agent7", *field.split(".")]
            original = entry
            for key in pointer[1:]:
                original = original[key]
            rows.append({"path": fragment, "pointer": pointer,
                         "original_sha256": hashlib.sha256(original.encode()).hexdigest(),
                         "english": english})
        raw = json.dumps(value, ensure_ascii=False).encode()
        self.put(fragment, raw)
        self.edit(fragment, self.baseline_bytes["lean/registry.d/Agent7.json"], raw)
        next(row for row in self.document["moves"] if row["new_path"] == fragment)["new_blob"] = git_blob(raw)
        self.put("docs/registry_english.json", json.dumps({"schema": 1, "translations": rows}).encode())
        self.save()
        return fragment, value, rows

    def test_independent_audit_accepts_display_prose_but_rejects_raw_contract_changes(self):
        fragment, value, _ = self.translated_registry_fixture()
        raw_input = (self.root / fragment).read_bytes()
        outputs, _ = self.write_catalog()
        code, audit = self.independent_audit()
        self.assertEqual(code, 0, audit)
        original = json.loads(outputs["docs/catalog/projects.json"])
        project = original[0]
        self.assertEqual(project["title"], "Finite and conditional")
        self.assertEqual(project["scope"], "Conditional claim and results/Agent7.md; no accepting witness.")
        expected_origin = dict(value["Agent7"]["origin"], status="Preserved and reviewed")
        self.assertEqual(project["origin"], expected_origin)
        for field in ("roots", "modules", "endpoints", "endpoint_modules"):
            self.assertEqual(project[field], value["Agent7"][field], field)
        changes = [
            ("roots", ["P196.Unrelated"]),
            ("modules", ["P196.Unrelated"]),
            ("endpoints", ["P196.Unrelated.result"]),
            ("endpoint_modules", {"P196.Agent7.result": "P196.Unrelated"}),
            ("claims", ["An unsupported stronger claim."]),
            ("origin", dict(expected_origin, source="reports/Unrelated.md")),
            ("origin", dict(expected_origin, provenance_note="Changed original provenance.")),
        ]
        for field, changed in changes:
            with self.subTest(field=field, changed=changed):
                rows = json.loads(json.dumps(original))
                rows[0][field] = changed
                raw = catalog.json_text(rows).encode()
                self.put("docs/catalog/projects.json", raw)
                self.edit("docs/catalog/projects.json", self.baseline_bytes["docs/catalog/projects.json"], raw)
                self.save()
                code, audit = self.independent_audit()
                self.assertNotEqual(code, 0)
                self.assertTrue(any(item["kind"] == "project-original-field"
                                    and item.get("group") == "Agent7" and item.get("field") == field
                                    for item in audit["errors"]), audit)
                self.assertEqual((self.root / fragment).read_bytes(), raw_input)

    def test_independent_audit_rejects_forged_overlay_and_stale_raw_string(self):
        fragment, value, rows = self.translated_registry_fixture()
        self.write_catalog()
        code, audit = self.independent_audit()
        self.assertEqual(code, 0, audit)
        bad_rows = [
            [dict(rows[0], original_sha256="0" * 64), *rows[1:]],
            [dict(rows[0], pointer=["Agent7", "modules"]), *rows[1:]],
            [dict(rows[0], path="lean/registry.d/Agent7.json"), *rows[1:]],
        ]
        for changed in bad_rows:
            with self.subTest(changed=changed):
                self.put("docs/registry_english.json",
                         json.dumps({"schema": 1, "translations": changed}).encode())
                code, audit = self.independent_audit()
                self.assertNotEqual(code, 0)
                self.assertTrue(any(item["kind"] == "invalid-registry-presentation"
                                    for item in audit["errors"]), audit)
        self.put("docs/registry_english.json", json.dumps({"schema": 1, "translations": rows}).encode())
        value["Agent7"]["scope"] += " Altered original input."
        changed = json.dumps(value, ensure_ascii=False).encode()
        self.put(fragment, changed)
        code, audit = self.independent_audit()
        self.assertNotEqual(code, 0)
        self.assertTrue(any(item["kind"] == "invalid-registry-presentation"
                            for item in audit["errors"]), audit)
        self.assertEqual((self.root / fragment).read_bytes(), changed)

    def test_independent_audit_retains_nonobject_optional_origin(self):
        fragment = "lean/registry.d/carry/finite-return.json"
        value = json.loads((self.root / fragment).read_text())
        value["Agent7"]["origin"] = None
        raw = json.dumps(value).encode()
        self.put(fragment, raw)
        self.edit(fragment, self.baseline_bytes["lean/registry.d/Agent7.json"], raw)
        next(row for row in self.document["moves"] if row["new_path"] == fragment)["new_blob"] = git_blob(raw)
        self.save()
        outputs, _ = self.write_catalog()
        self.assertIsNone(json.loads(outputs["docs/catalog/projects.json"])[0]["origin"])
        code, audit = self.independent_audit()
        self.assertEqual(code, 0, audit)



if __name__ == "__main__":
    unittest.main()
