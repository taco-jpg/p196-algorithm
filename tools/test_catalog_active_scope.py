"""Regression coverage for the active Lean boundary without hiding draft files."""
import hashlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import zipfile

import research_catalog as catalog


class ActiveLeanCatalogScope(unittest.TestCase):
    def inventory(self, entries, modules=(), project=None):
        with tempfile.TemporaryDirectory(prefix="p196-active-catalog-") as directory:
            root = Path(directory)
            for name, content in entries.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content.encode() if isinstance(content, str) else content)
            projects = ({"Fixture": {"modules": list(modules), "roots": list(modules),
                                    "endpoints": [], "scope": "Fixture scope only."}}
                        if modules else {})
            if project is not None:
                projects = {"Fixture": project}
            origins = {name: "lean/registry.json" for name in projects}
            listed = ("\0".join(entries) + "\0").encode()
            with mock.patch.object(catalog, "ROOT", root), \
                 mock.patch.object(catalog, "git", return_value=listed), \
                 mock.patch.object(catalog, "load_registry", autospec=True,
                                   return_value=(projects, origins, projects)), \
                 mock.patch.object(catalog, "existing_coverage", return_value={}), \
                 mock.patch.object(catalog.source_coverage, "enrich_sources", return_value={}):
                return catalog.inventory()

    def test_excluded_sources_keep_exact_bytes_hashes_and_unresolved_imports(self):
        entries = {
            "lean/P196/Fixture.lean": "import Init\n",
            "calculation/case/drafts/Future.lean": "import P196.Unfinished\n",
            "research/checkpoints/Old.lean": "import P196.Removed\n",
            "lean-not-active/Control.lean": "import P196.Pending\n",
            "Scratch.lean": "import P196.Unwritten\n",
        }
        files, *_, summary = self.inventory(entries, ["P196.Fixture"])
        rows = {row["path"]: row for row in files}
        self.assertEqual(set(rows), set(entries) | catalog.GENERATED)
        self.assertEqual(summary["active_lean_modules"], 1)
        self.assertEqual(summary["excluded_lean_sources"], 4)
        self.assertEqual(summary["repository_import_edges_checked"], 0)
        self.assertEqual(rows["lean/P196/Fixture.lean"]["registered_projects"], "Fixture")
        self.assertEqual(rows["lean/P196/Fixture.lean"]["evidence_status"], "registered-lean-source")
        for name, content in entries.items():
            self.assertEqual(rows[name]["bytes"], len(content.encode()))
            self.assertEqual(rows[name]["sha256"], hashlib.sha256(content.encode()).hexdigest())
            if name.startswith("lean/"):
                continue
            self.assertEqual(rows[name]["kind"], "unverified-lean-source")
            self.assertEqual(rows[name]["evidence_status"], "unverified-lean-source")
            self.assertEqual(rows[name]["registered_projects"], "")
            self.assertEqual(rows[name]["imports"], content.split()[1])

    def test_accepted_registry_without_optional_prose_keeps_exact_proof_scope(self):
        project = {
            "modules": ["P196.Fixture"],
            "roots": ["P196.Fixture"],
            "endpoints": ["Fixture.checked"],
            "endpoint_modules": {"Fixture.checked": "P196.Fixture"},
        }
        files, projects, sources, *rest = self.inventory(
            {"lean/P196/Fixture.lean": "import Init\n",
             "reports/Fixture.md": "# Fixture\nOriginal source record.\n"},
            project=project)
        self.assertEqual(len(projects), 1)
        row = projects[0]
        self.assertEqual(row["title"], "Fixture")
        self.assertEqual(row["scope"], "")
        self.assertEqual(row["registry_named_sources"], [])
        for key in ("modules", "roots", "endpoints", "endpoint_modules"):
            self.assertEqual(row[key], project[key])
        self.assertNotIn("scope", project)
        self.assertEqual(next(r for r in files
                              if r["path"] == "lean/P196/Fixture.lean")["registered_projects"],
                         "Fixture")

    def test_unregistered_active_source_still_fails(self):
        with self.assertRaisesRegex(ValueError, "Lean registry mismatch"):
            self.inventory({"lean/P196/Unlisted.lean": "import Init\n",
                            "research/draft.lean": "import P196.Unfinished\n"})

    def test_excluded_copy_cannot_replace_missing_registered_module(self):
        with self.assertRaisesRegex(ValueError, "missing=.*lean/P196/Fixture"):
            self.inventory({"research/lean/P196/Fixture.lean": "import Init\n"},
                           ["P196.Fixture"])

    def test_active_import_cannot_resolve_through_excluded_copy(self):
        with self.assertRaisesRegex(ValueError, "Missing repository Lean imports"):
            self.inventory({"lean/P196/Fixture.lean": "import P196.DraftOnly\n",
                            "research/P196/DraftOnly.lean": "import Init\n"},
                           ["P196.Fixture"])

    def test_all_active_import_edges_remain_checked(self):
        entries = {
            "lean/P196/Fixture.lean": "import P196.Dependency\n",
            "lean/P196/Dependency.lean": "import Init\n",
            "calculation/draft.lean": "import P196.Unfinished\n",
        }
        files, *_, summary = self.inventory(entries, ["P196.Fixture", "P196.Dependency"])
        self.assertEqual(summary["active_lean_modules"], 2)
        self.assertEqual(summary["repository_import_edges_checked"], 1)
        self.assertEqual(next(r for r in files if r["path"] == "calculation/draft.lean")["imports"],
                         "P196.Unfinished")

    def test_frozen_archive_members_keep_their_existing_classification(self):
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as archive:
            archive.writestr("Historical.lean", "import P196.MissingHistorical\n")
        files, projects, sources, backlog, archives, duplicates, summary = self.inventory(
            {"calculation/frozen.zip": buffer.getvalue()})
        self.assertEqual(summary["active_lean_modules"], 0)
        self.assertEqual(summary["excluded_lean_sources"], 0)
        self.assertEqual(summary["archive_lean_members"], 1)
        self.assertEqual(archives[0]["kind"], "lean-source")
        self.assertEqual(archives[0]["verification"], "frozen release; outside active lake build")


if __name__ == "__main__":
    unittest.main()
