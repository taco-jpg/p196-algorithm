"""Archive classification is exact custody, never active proof admission."""
import json
from pathlib import Path
import tempfile
import unittest

import catalog_archived_lean as archive


class ArchivedLeanTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.prefix = 'research/checkpoints/example'
        self.src = self.prefix + '/src/P196/Example.lean'
        self.audit = self.prefix + '/audit/Example.lean'
        self.provider = self.prefix + '/evidence/providers.json'
        self.receipt_path = 'docs/audit/example.json'
        self.write(self.src, b'import P196.Provider\n')
        self.write(self.audit, b'import P196.Example\n')
        providers = {'P196.Provider': {'source': 'a'*64, 'olean': 'b'*64}}
        self.write(self.provider, json.dumps(providers).encode())
        receipt = {'exact_head': 'c'*40, 'native_verification': 'PASS', 'integration_readiness': 'BLOCKED',
                   'pr': 522, 'accepted_modules': 1, 'selected_modules': 1, 'modules': [{
                       'module': 'P196.Example', 'status': 'PASS', 'retained_inputs_revalidated': True,
                       'stages': [{'stage': s} for s in ('compile', 'replay', 'audit')],
                       'source': 'snapshots/522/' + self.src, 'source_sha256': archive.digest(self.read(self.src)),
                       'original_audit': 'snapshots/522/' + self.audit,
                       'original_audit_sha256': archive.digest(self.read(self.audit))}]}
        self.write(self.receipt_path, json.dumps(receipt).encode())
        self.manifest = {'schema': 1, 'checkpoints': [{'root': self.prefix, 'original_head': 'c'*40,
                         'receipt': self.receipt_path, 'receipt_sha256': archive.digest(self.read(self.receipt_path)),
                         'providers_git_blob': archive.git_blob(self.read(self.provider)), 'provider_count': 1,
                         'git_blobs': {p: archive.git_blob(self.read(p)) for p in (self.src, self.audit)}}]}
        self.save()

    def read(self, name):
        return (self.root / name).read_bytes()

    def write(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def save(self):
        self.write(archive.MANIFEST, json.dumps(self.manifest).encode())

    def paths(self):
        return {p.relative_to(self.root).as_posix() for p in self.root.rglob('*') if p.is_file()}

    def load(self):
        return archive.load(self.root, self.paths())

    def test_historical_roles_and_import_closure_are_separate(self):
        records = self.load()
        self.assertEqual(records[self.src][0], 'archived-independently-checked-source')
        self.assertEqual(records[self.audit][0], 'archived-original-audit-input')
        self.assertEqual(archive.partition(self.paths(), set(), records), set())
        archive.check_imports([(self.src, 'P196.Provider'), (self.audit, 'P196.Example')], set(), records,
                              lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_unlisted_raw_source_still_fails(self):
        self.write(self.prefix + '/extra.lean', b'')
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), set(), self.load())

    def test_missing_registered_module_still_fails(self):
        with self.assertRaisesRegex(ValueError, 'missing='):
            archive.partition(self.paths(), {'lean/P196/Missing.lean'}, self.load())

    def test_altered_or_missing_archive_fails(self):
        self.write(self.src, b'changed')
        with self.assertRaisesRegex(ValueError, 'historical source bytes differ'):
            self.load()
        (self.root / self.src).unlink()
        with self.assertRaisesRegex(ValueError, 'missing pinned file'):
            self.load()

    def test_archive_cannot_satisfy_active_import(self):
        with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'):
            archive.check_imports([('lean/P196/Active.lean', 'P196.Example')], {'lean/P196/Active.lean'},
                                  self.load(), lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_missing_historical_provider_fails(self):
        with self.assertRaisesRegex(ValueError, 'outside pinned checkpoint closure'):
            archive.check_imports([(self.src, 'P196.Unknown')], set(), self.load(),
                                  lambda m: 'lean/' + m.replace('.', '/') + '.lean')
        self.write(self.provider, b'{}')
        with self.assertRaisesRegex(ValueError, 'provider manifest differs'):
            self.load()

    def test_modified_receipt_cannot_promote_pending_sources(self):
        receipt = json.loads(self.read(self.receipt_path))
        receipt['modules'][0]['status'] = 'PENDING_NOT_ADMITTED'
        self.write(self.receipt_path, json.dumps(receipt).encode())
        self.manifest['checkpoints'][0]['receipt_sha256'] = archive.digest(self.read(self.receipt_path))
        self.save()
        with self.assertRaisesRegex(ValueError, 'lacks independent scoped checks'):
            self.load()


if __name__ == '__main__':
    unittest.main()
