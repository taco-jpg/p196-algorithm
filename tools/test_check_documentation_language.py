"""Regression tests for the scope and decoding of the English-documentation guard."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import check_documentation_language as language


class DocumentationLanguageTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.put(language.EXCEPTION_MANIFEST, json.dumps({"schema": 1, "exceptions": []}))

    def put(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return name

    def test_mixed_prose_reports_path_and_line(self):
        name = self.put("reports/nested/proof.md", "# Result\n\nThe premise \u548c conclusion agree.\n")
        count, findings = language.check(self.root, [name])
        self.assertEqual(count, 1)
        self.assertEqual([(f.path, f.line) for f in findings], [(name, 3)])
        self.assertIn("reports/nested/proof.md:3:", findings[0].format())

    def test_unicode_math_is_allowed(self):
        name = self.put("paper.tex", "For all \u2115, \u2200 x, \u03b1 \u2192 \u03b2 and x \u2264 y.\n")
        self.assertEqual(language.check(self.root, [name]), (1, []))

    def test_all_document_folders_and_suffixes_are_checked(self):
        names = [self.put("history/" + "note" + suffix, "A \u548c B\n")
                 for suffix in sorted(language.DOCUMENT_SUFFIXES)]
        count, findings = language.check(self.root, names)
        self.assertEqual(count, len(names))
        self.assertEqual({finding.path for finding in findings}, set(names))

    def test_workflow_descriptions_are_checked(self):
        name = self.put(".github/workflows/publish.yml", "name: Review \u548c publish\n")
        count, findings = language.check(self.root, [name])
        self.assertEqual((count, len(findings)), (1, 1))

    def test_escaped_json_in_inputs_and_generated_catalog_is_checked(self):
        names = ["lean/registry.d/example.json", "docs/catalog/coverage_annotations.json",
                 "docs/catalog/sources.json", "docs/verification_evidence.json"]
        text = json.dumps({"scope": "The source \u548c target agree."}, ensure_ascii=True, indent=2)
        self.assertNotIn("\u548c", text)
        self.assertIn(r"\u548c", text)
        for name in names:
            self.put(name, text)
        count, findings = language.check(self.root, names)
        self.assertEqual(count, len(names))
        self.assertEqual({f.path for f in findings}, set(names))
        self.assertTrue(all(f.line == 2 for f in findings if not language.is_registry_path(f.path)))

    def test_supplementary_ideograph_and_json_key_cannot_bypass_check(self):
        name = self.put("docs/catalog/summary.json", json.dumps({"\U00020000": "value"}))
        self.assertEqual(len(language.check(self.root, [name])[1]), 1)

    def test_invalid_selected_json_and_utf8_fail_closed(self):
        name = self.put("docs/catalog/summary.json", "{\n invalid\n}")
        bad_text = self.root / "README.txt"
        bad_text.write_bytes(b"not valid UTF-8: \xff")
        count, findings = language.check(self.root, [name, "README.txt"])
        self.assertEqual(count, 2)
        self.assertEqual({finding.problem for finding in findings},
                         {"invalid documentation JSON", "cannot read documentation as UTF-8"})

    def test_raw_logs_and_arbitrary_evidence_are_outside_documentation_scope(self):
        names = ["research/run.log", "research/run.json", "docs/audit/history/exact_sources.json",
                 "lean/P196/Example.lean", "research/Example.lean.txt", "tools/example.py", "release.zip"]
        for name in names:
            self.put(name, "original \u548c payload")
        self.assertEqual(language.check(self.root, names), (0, []))

    def test_symlink_is_not_followed(self):
        self.put("payload", "A \u548c B")
        (self.root / "README.md").symlink_to("payload")
        count, findings = language.check(self.root, ["README.md"])
        self.assertEqual(count, 1)
        self.assertEqual(findings[0].problem, "documentation symlink requires explicit review")

    def test_git_enumeration_handles_spaces_and_does_not_scan_untracked_files(self):
        subprocess.run(["git", "init", "--quiet", str(self.root)], check=True)
        name = self.put("notes with spaces.md", "A \u548c B\n")
        self.put("untracked.md", "C \u548c D\n")
        subprocess.run(["git", "add", "--", name], cwd=self.root, check=True)
        count, findings = language.check(self.root)
        self.assertEqual((count, [f.path for f in findings]), (1, [name]))
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(language.main(["--root", str(self.root), "--check"]), 1)
        self.assertIn("FAIL: 1 findings in 1 tracked", output.getvalue())

    def frozen_fixture(self, source_text="# Frozen\nA \u548c B\n", english_text="# English\nA and B\n"):
        source = self.put("research/frozen.md", source_text)
        companion = self.put("research/frozen.en.md", english_text)
        row = {"path": source, "sha256": hashlib.sha256((self.root / source).read_bytes()).hexdigest(),
               "english_companion": companion, "reason": "Exact source bytes are bound to a historical verification receipt."}
        return source, companion, row

    def exceptions(self, rows):
        self.put(language.EXCEPTION_MANIFEST, json.dumps({"schema": 1, "exceptions": rows}))

    def test_exact_frozen_source_with_clean_companion_is_allowed(self):
        source, companion, row = self.frozen_fixture()
        self.exceptions([row])
        self.assertEqual(language.check(self.root, [source, companion]), (2, []))

    def test_frozen_source_digest_drift_is_rejected(self):
        source, companion, row = self.frozen_fixture()
        self.exceptions([row])
        self.put(source, "# Changed\nC \u548c D\n")
        findings = language.check(self.root, [source, companion])[1]
        self.assertTrue(any("SHA-256 changed" in finding.excerpt for finding in findings))
        self.assertTrue(any(finding.path == source for finding in findings))

    def test_missing_untracked_or_nonenglish_companion_is_rejected(self):
        source, companion, row = self.frozen_fixture()
        self.exceptions([row])
        self.assertTrue(language.check(self.root, [source])[1])
        (self.root / companion).unlink()
        self.assertTrue(language.check(self.root, [source, companion])[1])
        self.put(companion, "Still \u548c mixed\n")
        self.assertTrue(any("Companion must" in finding.excerpt
                            for finding in language.check(self.root, [source, companion])[1]))

    def test_unneeded_duplicate_and_blanket_exceptions_are_rejected(self):
        source, companion, row = self.frozen_fixture(source_text="Only English.\n")
        self.exceptions([row])
        self.assertTrue(any("Unnecessary exception" in finding.excerpt
                            for finding in language.check(self.root, [source, companion])[1]))
        source, companion, row = self.frozen_fixture()
        for rows in ([row, row], [dict(row, path="research/*.md")], [dict(row, path="research/")]):
            with self.subTest(rows=rows):
                self.exceptions(rows)
                self.assertTrue(any(finding.problem == "invalid documentation exception"
                                    for finding in language.check(self.root, [source, companion])[1]))

    def test_unknown_exception_fields_and_missing_manifest_are_rejected(self):
        source, companion, row = self.frozen_fixture()
        self.exceptions([dict(row, disable=True)])
        self.assertTrue(any("Each exception requires" in finding.excerpt
                            for finding in language.check(self.root, [source, companion])[1]))
        (self.root / language.EXCEPTION_MANIFEST).unlink()
        self.assertTrue(language.check(self.root, [source, companion])[1])

    def registry_fixture(self, fragment=False):
        path = "lean/registry.d/Example.json" if fragment else "lean/registry.json"
        entry = {"title": "Example result", "scope": "Source \u548c target agree.",
                 "origin": {"status": "Compiled and audited"},
                 "modules": ["P196.Example"], "roots": ["P196.Example"],
                 "endpoints": ["Example.result"]}
        value = {"Example": entry} if fragment else {
            "schema": 1, "allowed_axioms": ["propext"], "projects": {"Example": entry}}
        pointer = ["Example", "scope"] if fragment else ["projects", "Example", "scope"]
        self.put(path, json.dumps(value, ensure_ascii=True, indent=2))
        row = {"path": path, "pointer": pointer,
               "original_sha256": hashlib.sha256(entry["scope"].encode("utf-8")).hexdigest(),
               "english": "Source and target agree."}
        return path, value, row

    def registry_overlay(self, rows):
        self.put(language.REGISTRY_ENGLISH, json.dumps({"schema": 1, "translations": rows}))

    def test_registry_display_changes_only_a_copy_and_preserves_proof_inputs(self):
        for fragment in (False, True):
            with self.subTest(fragment=fragment):
                path, value, row = self.registry_fixture(fragment)
                original_bytes = (self.root / path).read_bytes()
                original_value = json.loads(json.dumps(value))
                self.registry_overlay([row])
                result = language.english_registry_document(self.root, path, value)
                actual = result["Example"] if fragment else result["projects"]["Example"]
                original = value["Example"] if fragment else value["projects"]["Example"]
                self.assertEqual(actual["scope"], row["english"])
                self.assertEqual(actual["modules"], original["modules"])
                self.assertEqual(actual["roots"], original["roots"])
                self.assertEqual(actual["endpoints"], original["endpoints"])
                actual["modules"].append("Unrelated")
                self.assertEqual(value, original_value)
                self.assertEqual((self.root / path).read_bytes(), original_bytes)
                self.assertEqual(language.check(self.root, [path, language.REGISTRY_ENGLISH]), (2, []))

    def test_registry_display_hash_drift_unknown_pointer_and_unneeded_rows_fail(self):
        path, value, row = self.registry_fixture()
        for changed in (dict(row, original_sha256="0" * 64),
                        dict(row, pointer=["projects", "Missing", "scope"]),
                        dict(row, pointer=["projects", "Example", "title"],
                             original_sha256=hashlib.sha256(b"Example result").hexdigest())):
            with self.subTest(changed=changed):
                self.registry_overlay([changed])
                with self.assertRaises(ValueError):
                    language.english_registry_document(self.root, path, value)

    def test_registry_display_cannot_override_proof_fields_or_policy(self):
        path, value, row = self.registry_fixture()
        for pointer in (["projects", "Example", "modules"], ["projects", "Example", "roots"],
                        ["projects", "Example", "endpoints"], ["allowed_axioms"],
                        ["projects", "Example", "origin", "source"]):
            with self.subTest(pointer=pointer):
                self.registry_overlay([dict(row, pointer=pointer)])
                with self.assertRaisesRegex(ValueError, "only project title"):
                    language.english_registry_document(self.root, path, value)

    def test_registry_display_rejects_duplicates_unsafe_paths_and_nonenglish_values(self):
        path, value, row = self.registry_fixture()
        invalid_rows = [[row, row], [dict(row, path="../lean/registry.json")],
                        [dict(row, path="lean/registry.d/*.json")],
                        [dict(row, path="lean/registry.d/Missing.json", pointer=["Missing", "scope"])],
                        [dict(row, english="Still \u548c mixed")], [dict(row, english="")],
                        [dict(row, bypass=True)]]
        for rows in invalid_rows:
            with self.subTest(rows=rows):
                self.registry_overlay(rows)
                with self.assertRaises(ValueError):
                    language.english_registry_document(self.root, path, value)

    def test_new_cjk_registry_prose_requires_an_exact_overlay(self):
        path, value, row = self.registry_fixture()
        with self.assertRaisesRegex(ValueError, "Untranslated CJK"):
            language.english_registry_document(self.root, path, value)
        self.registry_overlay([row])
        value["projects"]["Example"]["title"] = "New \u548c result"
        with self.assertRaisesRegex(ValueError, "Untranslated CJK"):
            language.english_registry_document(self.root, path, value)

    def test_registry_display_title_and_origin_status_are_supported(self):
        path, value, row = self.registry_fixture()
        rows = [row]
        for pointer, text, english in [(["projects", "Example", "title"], "Source \u548c target", "Source and target"),
                                       (["projects", "Example", "origin", "status"], "Compiled \u548c audited", "Compiled and audited")]:
            parent = value
            for key in pointer[:-1]:
                parent = parent[key]
            parent[pointer[-1]] = text
            rows.append({"path": path, "pointer": pointer,
                         "original_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(), "english": english})
        self.put(path, json.dumps(value))
        self.registry_overlay(rows)
        result = language.english_registry_document(self.root, path, value)
        self.assertEqual(result["projects"]["Example"]["title"], "Source and target")
        self.assertEqual(result["projects"]["Example"]["origin"]["status"], "Compiled and audited")

    def test_clean_registry_needs_no_translation_file(self):
        value = {"projects": {"Example": {"scope": "Ordinary English."}}}
        self.assertEqual(language.english_registry_document(self.root, "lean/registry.json", value), value)

    def test_git_enumeration_failure_does_not_report_success(self):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(language.main(["--root", str(self.root)]), 1)
        self.assertIn("FAIL: cannot enumerate", output.getvalue())

    def semantic_registry_fixture(self):
        old, value, row = self.registry_fixture(fragment=True)
        path = "lean/registry.d/boundaries/uniform-caps/finite-example.json"
        self.put(path, (self.root / old).read_text(encoding="utf-8"))
        (self.root / old).unlink()
        return path, value, dict(row, path=path)

    def test_recursive_fragment_uses_sole_project_key_not_filename(self):
        path, value, row = self.semantic_registry_fixture()
        raw = (self.root / path).read_bytes()
        self.registry_overlay([row])
        result = language.english_registry_document(self.root, path, value)
        self.assertEqual(result["Example"]["scope"], "Source and target agree.")
        for field in ("title", "roots", "modules", "endpoints", "origin"):
            self.assertEqual(result["Example"][field], value["Example"][field], field)
        self.assertEqual(language.check(self.root, [path, language.REGISTRY_ENGLISH]), (2, []))
        self.assertEqual((self.root / path).read_bytes(), raw)
        self.assertEqual(value["Example"]["scope"], "Source \u548c target agree.")

    def test_recursive_overlay_rejects_stale_paths_hashes_and_proof_pointers(self):
        path, value, row = self.semantic_registry_fixture()
        changes = [
            {"path": "lean/registry.d/Example.json"},
            {"path": "lean/registry.d/boundaries/../uniform-caps/finite-example.json"},
            {"path": "lean/registry.d//boundaries/uniform-caps/finite-example.json"},
            {"path": "lean/registry.d/boundaries/.lake/finite-example.json"},
            {"path": "lean/registry.d/boundaries/*.json"},
            {"path": "reports/finite-example.json"},
            {"pointer": ["finite-example", "scope"]},
            {"pointer": ["Example", "modules"]},
            {"pointer": ["Example", "roots"]},
            {"pointer": ["Example", "endpoints"]},
            {"pointer": ["Example", "endpoint_modules"]},
            {"pointer": ["Example", "claims"]},
            {"pointer": ["Example", "origin", "source"]},
            {"pointer": ["allowed_axioms"]},
            {"original_sha256": "0" * 64},
        ]
        raw = (self.root / path).read_bytes()
        for change in changes:
            with self.subTest(change=change):
                self.registry_overlay([dict(row, **change)])
                with self.assertRaises(ValueError):
                    language.english_registry_document(self.root, path, value)
                self.assertEqual((self.root / path).read_bytes(), raw)

    def test_recursive_fragment_shape_and_duplicate_raw_json_fail_without_overlay(self):
        path, value, _ = self.semantic_registry_fixture()
        entry = json.dumps(value["Example"])
        malformed = [
            "{}",
            '{"Example":' + entry + ',"Other":' + entry + "}",
            '{"Example":' + entry + ',"Example":' + entry + "}",
            '{"Example":{"scope":"First","scope":"Second"}}',
            '{"Example":null}',
            '{"":' + entry + "}",
        ]
        for text in malformed:
            with self.subTest(text=text):
                self.put(path, text)
                count, findings = language.check(self.root, [path])
                self.assertEqual(count, 1)
                self.assertTrue(any(f.problem == "invalid registry presentation" for f in findings), findings)
                self.assertEqual((self.root / path).read_text(encoding="utf-8"), text)

    def test_recursive_overlay_rejects_subject_symlink(self):
        path, value, row = self.semantic_registry_fixture()
        alias = self.root / "lean/registry.d/boundaries/alias"
        alias.symlink_to("uniform-caps", target_is_directory=True)
        linked = "lean/registry.d/boundaries/alias/finite-example.json"
        self.registry_overlay([dict(row, path=linked)])
        with self.assertRaisesRegex(ValueError, "subject directory is a symlink"):
            language.english_registry_document(self.root, path, value)

    def test_relocated_preflight_metadata_remains_in_language_boundary(self):
        selected = self.put("docs/audit/history/archive-verification/preflight-2026-12-23.json",
                            json.dumps({"scope": "Source \u548c target."}))
        historical = self.put("docs/audit/history/unrelated-original.json",
                              json.dumps({"original_content": "Preserved \u548c bytes."}))
        count, findings = language.check(self.root, [selected, historical])
        self.assertEqual(count, 1)
        self.assertEqual({finding.path for finding in findings}, {selected})



if __name__ == "__main__":
    unittest.main()
