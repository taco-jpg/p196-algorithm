from pathlib import Path
import subprocess
import tempfile
import unittest
import json
from checkpoint_history import required_commits

class CheckpointHistoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.write("docs/history/physical_migration.json", json.dumps({"schema_version":1,"base_commit":"a"*40}))
        self.write("tools/audit_checkpoints.py", "COMPACT21_RECOVERY_SOURCE = '"+"b"*40+"'\n"+
                   "HISTORICAL_TRANSPORT_BINDINGS = {'first': {'output_commit': '"+"c"*40+"'}}\n"+
                   "HISTORICAL_CHECKPOINT_DOCUMENTS = {'second': {'source_commit': '"+"d"*40+"'}}\n")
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

if __name__ == "__main__":
    unittest.main()
