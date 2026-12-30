from pathlib import Path
import subprocess
import tempfile
import unittest
from check_repository_layout import inspect_paths, tracked_paths
from physical_migration import PhysicalMigration, git_blob

class RepositoryLayoutTests(unittest.TestCase):
    def test_subjects_and_original_snapshot_payload(self):
        self.assertEqual(inspect_paths(["lean/P196/Orbit196/Prefixes/FirstHit.lean",
            "lean/registry.d/orbit196/prefixes/FirstHit.json", "reports/orbit196/first-hit/result.md",
            "research/orbit196/first-hit-history/sources/FirstHit.lean.txt",
            "research/verification/source-recovery/receipt.json", "reports/README.md"]), [])

    def test_flat_lean_and_actor_package_rejected(self):
        errors = inspect_paths(["lean/P196/Agent23.lean", "lean/P196/Bands/Agent23/Result.lean"])
        self.assertTrue(any("outside" in e for e in errors))
        self.assertTrue(any("Actor" in e for e in errors))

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

    def test_literal_sprint_root_cannot_escape_subject_migration(self):
        for name in ["sprint/check_ref.py", "sprint/agent-01/check_ref.py",
                     "Sprint/data.json", "SPRINT/source.txt"]:
            with self.subTest(path=name):
                errors = inspect_paths([name])
                self.assertTrue(any("Legacy research" in error for error in errors))

    def test_deeper_and_infrastructure_actor_paths_are_not_implicitly_historical(self):
        for name in ["calculation/bands/neutral/Agent999Search.py",
                     "reports/bands/uniformity/Agent999Result.md",
                     "research/boundaries/caps/serotine999/new_result.lean.txt",
                     "Agent999Result.md", "tools/agent999_check.py",
                     ".github/workflows/serotine999-new-proof.yml"]:
            with self.subTest(path=name):
                self.assertTrue(inspect_paths([name]))

    def test_historical_actor_payload_requires_exact_original_and_current_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            subprocess.run(["git","init","-q",str(root)],check=True)
            original="research/checkpoints/serotine11/source.lean.txt"
            current="research/orbit196/first-hit-history/sources/Serotine11.lean.txt"
            old=root/original;old.parent.mkdir(parents=True);old.write_bytes(b"exact historical source\n")
            subprocess.run(["git","-C",str(root),"add","."],check=True)
            subprocess.run(["git","-C",str(root),"-c","user.name=Fixture","-c","user.email=fixture@example.invalid","commit","-qm","baseline"],check=True)
            base=subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
            data=old.read_bytes();blob=git_blob(data)
            target=root/current;target.parent.mkdir(parents=True);old.rename(target)
            row={"old_path":original,"new_path":current,"old_blob":blob,"new_blob":blob,
                 "old_mode":"100644","new_mode":"100644","reason":"Retain exact original source snapshot",
                 "reference_policy":"historical"}
            document={"schema_version":1,"base_commit":base,"moves":[row],"edits":[]}
            self.assertEqual(inspect_paths([current],root,PhysicalMigration(root,document)),[])
            row.pop("reference_policy")
            self.assertTrue(inspect_paths([current],root,PhysicalMigration(root,document)))
            row["reference_policy"]="historical"
            target.write_bytes(data+b"new result\n")
            self.assertTrue(inspect_paths([current],root,PhysicalMigration(root,document)))
            row["old_blob"]=row["new_blob"]=git_blob(target.read_bytes())
            self.assertTrue(inspect_paths([current],root,PhysicalMigration(root,document)))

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
