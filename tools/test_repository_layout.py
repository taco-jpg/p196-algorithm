from pathlib import Path
import subprocess
import tempfile
import unittest
from check_repository_layout import inspect_paths, tracked_paths

class RepositoryLayoutTests(unittest.TestCase):
    def test_subjects_and_original_snapshot_payload(self):
        self.assertEqual(inspect_paths(["lean/P196/Orbit196/Prefixes/FirstHit.lean",
            "lean/registry.d/orbit196/prefixes/FirstHit.json", "reports/orbit196/first-hit/result.md",
            "research/orbit196/first-hit-history/sources/Serotine11.lean.txt",
            "research/verification/source-recovery/receipt.json", "reports/README.md"]), [])

    def test_flat_lean_and_actor_package_rejected(self):
        errors = inspect_paths(["lean/P196/Agent23.lean", "lean/P196/Bands/Agent23/Result.lean"])
        self.assertTrue(any("outside" in e for e in errors))
        self.assertTrue(any("actor" in e for e in errors))

    def test_registry_requires_subject_not_original_public_project_key(self):
        self.assertEqual(inspect_paths(["lean/registry.d/bands/uniformity/DecimalBand.json"]), [])
        self.assertTrue(inspect_paths(["lean/registry.d/Agent23.json"]))

    def test_every_research_root_requires_subject(self):
        for prefix in ["reports", "results", "calculation", "research", "reproduction"]:
            with self.subTest(prefix=prefix):
                self.assertTrue(inspect_paths([prefix+"/Agent23.md"]))
                self.assertTrue(inspect_paths([prefix+"/checkpoints/packet/README.md"]))
                self.assertTrue(inspect_paths([prefix+"/bands/serotine23/data.json"]))

    def test_retired_workflow_is_historical(self):
        self.assertEqual(inspect_paths(["docs/history/infrastructure/workflows/organization-archive-parallel.yml"]), [])

    def test_root_sprints_and_displaced_guides_rejected(self):
        self.assertTrue(inspect_paths(["Sprint4/check.py", "RESULTS.md", "ARCHIVE.md"]))

    def test_git_inventory_requires_physical_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            path = root / "reports/bands/uniformity/result.md"
            path.parent.mkdir(parents=True)
            path.write_text("preserved result\n")
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            paths = tracked_paths(root)
            self.assertEqual(inspect_paths(paths, root), [])
            path.unlink()
            self.assertTrue(any("absent" in e for e in inspect_paths(paths, root)))

if __name__ == "__main__":
    unittest.main()
