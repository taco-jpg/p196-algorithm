"""Archive preparation integrity tests; these do not compile or prove research."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import verify_archive


class ArchivePreparationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        base = Path(self.temp.name)
        self.root = base / 'repository'
        self.work = base / 'stage'
        (self.root / 'lean/P196').mkdir(parents=True)
        (self.root / 'tools').mkdir()
        (self.root / 'lean/P196/Dependency.lean').write_text('theorem dependency : True := True.intro\n')
        (self.root / 'lean/registry.json').write_text(json.dumps({
            'schema': 1, 'toolchain': 'leanprover/lean4:v4.19.0',
            'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'projects': {}}))
        for name in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
            (self.root / 'lean' / name).write_text('fixture\n')
        for name in ('verify.py', 'lean_source.py'):
            (self.root / 'tools' / name).write_text('# fixture\n')
        self.archive = self.root / 'fixture.zip'
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/P196/Certificate/K7C001Final.lean',
                'import P196.Dependency\nnamespace Certificate\n'
                'theorem final : True := True.intro\n#print axioms final\nend Certificate\n')
        self.patcher = patch.object(verify_archive, 'ROOT', self.root)
        self.patcher.start()
        self.addCleanup(self.patcher.stop)

    def prepare(self):
        return verify_archive.prepare(self.archive, self.work)

    def test_exact_source_closure_and_endpoint_registry(self):
        manifest = self.prepare()
        self.assertEqual(manifest['archive_lean_members'], 1)
        self.assertEqual(manifest['active_dependency_modules'], 1)
        registry = json.loads((self.work / 'lean/registry.json').read_text())
        self.assertEqual(registry['projects']['ArchiveMathV7K7C001']['endpoints'], ['Certificate.final'])
        self.assertEqual(verify_archive.validate_preparation(self.archive, self.work), manifest)

    def test_changed_staged_source_rejected(self):
        self.prepare()
        (self.work / 'lean/P196/Dependency.lean').write_text('theorem changed : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'staged source changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_extra_staged_module_rejected(self):
        self.prepare()
        (self.work / 'lean/P196/Extra.lean').write_text('theorem extra : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'module set changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_registry_configuration_or_verifier_rejected(self):
        self.prepare()
        for name in ('lean/registry.json', 'lean/lakefile.toml', 'tools/verify.py'):
            with self.subTest(path=name):
                target = self.work / name
                original = target.read_bytes()
                target.write_bytes(original + b'changed\n')
                with self.assertRaisesRegex(ValueError, 'configuration or verifier changed'):
                    verify_archive.validate_preparation(self.archive, self.work)
                target.write_bytes(original)

    def test_changed_active_dependency_rejected(self):
        self.prepare()
        (self.root / 'lean/P196/Dependency.lean').write_text('changed\n')
        with self.assertRaisesRegex(ValueError, 'active dependency changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_archive_rejected(self):
        self.prepare()
        self.archive.write_bytes(self.archive.read_bytes() + b'changed')
        with self.assertRaisesRegex(ValueError, 'archive changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_missing_configuration_fingerprints_rejected(self):
        manifest = self.prepare()
        del manifest['staged_configuration_sha256']
        (self.work / 'archive-preparation.json').write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, 'lacks configuration fingerprints'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_unsafe_archive_member_rejected(self):
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/../outside.lean', '')
        with self.assertRaisesRegex(ValueError, 'unsafe Lean archive member'):
            verify_archive.read_bundle(self.archive)


if __name__ == '__main__':
    unittest.main()
