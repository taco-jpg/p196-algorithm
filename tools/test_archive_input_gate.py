"""Git comparison regressions for avoiding duplicate archive executions."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock
import archive_input_gate as gate


class GateTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix="archive-input-gate-")
        self.root=Path(self.temp.name)
        self.paths=list(gate.FIXED)+["lean/P196/Transitive.lean"]
        for name in self.paths:
            path=self.root/name; path.parent.mkdir(parents=True,exist_ok=True); path.write_bytes(b"original\n")
        self.registry={"schema":2,"toolchain":"lean4","allowed_axioms":["propext"],"projects":{"P":{"scope":"old prose"}}}
        (self.root/"lean/registry.json").write_text(json.dumps(self.registry))
        for command in (["git","init","-q"],["git","add","."],
                        ["git","-c","user.name=Test","-c","user.email=test@example.invalid","commit","-qm","baseline"]):
            subprocess.run(command,cwd=self.root,check=True,capture_output=True)
        self.before=subprocess.check_output(["git","rev-parse","HEAD"],cwd=self.root).decode().strip()
        def consumed(root):
            value=json.loads((root/"lean/registry.json").read_bytes())
            return self.paths,{k:value[k] for k in gate.POLICY_KEYS}
        self.mock=mock.patch.object(gate,"consumed_inputs",side_effect=consumed); self.mock.start()

    def tearDown(self):
        self.mock.stop(); self.temp.cleanup()

    def decide(self): return gate.decision(self.root,self.before,"push")

    def test_unrelated_docs_fragments_and_base_project_prose_skip(self):
        (self.root/"README.md").write_text("new prose")
        (self.root/"lean/registry.d").mkdir()
        (self.root/"lean/registry.d/Scope.json").write_text('{"scope":"corrected prose"}')
        self.registry["projects"]["P"]["scope"]="corrected prose"
        (self.root/"lean/registry.json").write_text(json.dumps(self.registry))
        result=self.decide()
        self.assertFalse(result["should_verify"])
        self.assertEqual(result["proof_verification"],"not-run")

    def test_transitive_dependency_change_requires_verification(self):
        (self.root/"lean/P196/Transitive.lean").write_text("changed")
        self.assertTrue(self.decide()["should_verify"])

    def test_verifier_change_requires_verification(self):
        (self.root/"tools/verify.py").write_text("changed")
        self.assertTrue(self.decide()["should_verify"])

    def test_registry_reader_change_requires_verification(self):
        (self.root/"tools/registry_fragments.py").write_text("changed")
        result=self.decide()
        self.assertTrue(result["should_verify"])
        self.assertIn("tools/registry_fragments.py",result["changed_consumed_inputs"])

    def test_consumed_axiom_policy_change_requires_verification(self):
        self.registry["allowed_axioms"].append("Classical.choice")
        (self.root/"lean/registry.json").write_text(json.dumps(self.registry))
        result=self.decide()
        self.assertTrue(result["should_verify"])
        self.assertIn("lean/registry.json:consumed-policy",result["changed_consumed_inputs"])

    def test_manual_dispatch_keeps_full_path(self):
        self.assertTrue(gate.decision(self.root,self.before,"workflow_dispatch")["should_verify"])

    def test_missing_before_keeps_full_path(self):
        self.assertTrue(gate.decision(self.root,"f"*40,"push")["should_verify"])

    def test_missing_current_input_keeps_full_path(self):
        (self.root/"lean/P196/Transitive.lean").unlink()
        self.assertTrue(self.decide()["should_verify"])

    def test_unknown_before_keeps_full_path(self):
        self.assertTrue(gate.decision(self.root,"0"*40,"push")["should_verify"])

    def test_dependency_resolution_failure_cannot_skip(self):
        with mock.patch.object(gate,"consumed_inputs",side_effect=ValueError("missing dependency")):
            self.assertTrue(self.decide()["should_verify"])


if __name__=="__main__": unittest.main()
