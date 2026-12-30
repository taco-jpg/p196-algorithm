"""Archive classification is exact custody, never active proof admission."""
import json
from collections import Counter
from pathlib import Path
import tempfile
import unittest
from unittest import mock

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
        # The exact subject relocation changes paths only, never pinned bytes
        # or the original paths inside the independent historical receipt.
        old_prefix = self.prefix
        original_prefix = archive.ORIGINAL_ROOT
        entry = self.manifest['checkpoints'][0]
        receipt = json.loads(self.read(self.receipt_path))
        old_sources = (self.src, self.audit)
        for key in ('source', 'original_audit'):
            receipt['modules'][0][key] = receipt['modules'][0][key].replace(old_prefix, original_prefix)
        self.write(self.receipt_path, json.dumps(receipt).encode())
        entry['root'] = original_prefix
        entry['receipt_sha256'] = archive.digest(self.read(self.receipt_path))
        entry['git_blobs'] = {p.replace(old_prefix, original_prefix): pin
                              for p, pin in entry['git_blobs'].items()}
        for old in (*old_sources, self.provider):
            original = old.replace(old_prefix, original_prefix)
            current = archive.current_path(set(), original)
            self.write(current, self.read(old))
            (self.root / old).unlink()
        self.save()
        mapped = self.load()
        self.assertEqual(len(mapped), 2)
        self.assertTrue(all(p.startswith(archive.CURRENT_ROOT + '/') and p.endswith('.lean.in')
                            for p in mapped))
        self.assertEqual(archive.partition(set(mapped), set(), mapped), set())
        original = self.src.replace(old_prefix, original_prefix)
        self.write(original, self.read(archive.current_path(self.paths(), original)))
        with self.assertRaisesRegex(ValueError, 'ambiguous original/current archive path'):
            self.load()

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


class Earlier010ArchiveTests(unittest.TestCase):
    """Exercise the alternate path layout with controlled byte-pin fixtures."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.prefix = archive.EARLIER010_ENTRY['root'] + '/'
        self.entry = dict(archive.EARLIER010_ENTRY)
        self.manifest = {'schema': 1, 'checkpoints': [self.entry]}
        self.save()
        metadata = {n: self.pin(self.prefix + n, ('metadata ' + n).encode())
                    for n in archive.EARLIER010_METADATA}
        providers = {m: self.pin('lean/' + m.replace('.', '/') + '.lean', m.encode())
                     for m in archive.EARLIER010_PROVIDERS}
        checked = {}
        for m in archive.EARLIER010_MODULES:
            checked[m] = (
                self.pin(self.prefix + 'P196/Direct196Nongrowth/' + m + '.lean', ('source ' + m).encode()),
                self.pin(self.prefix + m + 'Audit.lean', ('audit ' + m).encode()),
            )
        self.src = self.prefix + 'P196/Direct196Nongrowth/Earlier010Actual196.lean'
        self.audit = self.prefix + 'Earlier010Actual196Audit.lean'
        self.copy_src = self.prefix + 'attempts/supplied010_corrected_first/Earlier010Actual196.lean'
        self.copy_audit = self.prefix + 'attempts/supplied010_corrected_first/Earlier010Actual196Audit.lean'
        self.bad_src = self.prefix + 'attempts/supplied010_original/Earlier010Actual196.lean'
        self.bad_audit = self.prefix + 'attempts/supplied010_original/ImportedFullAudit.lean'
        self.pin(self.copy_src, self.read(self.src))
        self.pin(self.copy_audit, self.read(self.audit))
        malformed = (self.pin(self.bad_src, b'malformed source'), self.pin(self.bad_audit, b'malformed audit'))
        for name, value in [('EARLIER010_METADATA', metadata), ('EARLIER010_PROVIDERS', providers),
                            ('EARLIER010_CHECKED', checked), ('EARLIER010_MALFORMED', malformed)]:
            patcher = mock.patch.object(archive, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.active = {'lean/' + m.replace('.', '/') + '.lean' for m in providers}
        self.provider = next(iter(self.active))

    def read(self, name):
        return (self.root / name).read_bytes()

    def pin(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return archive.git_blob(data), archive.digest(data)

    def save(self):
        self.pin(archive.MANIFEST, json.dumps(self.manifest).encode())

    def paths(self):
        return {p.relative_to(self.root).as_posix() for p in self.root.rglob('*') if p.is_file()}

    def load(self):
        return archive.load(self.root, self.paths())

    def test_exact_roles_and_count(self):
        roles = Counter(role for role, _ in self.load().values())
        self.assertEqual(roles, {
            'archived-independently-checked-source': 4,
            'archived-original-audit-input': 4,
            'archived-corrected-duplicate-source': 1,
            'archived-corrected-duplicate-audit-input': 1,
            'archived-malformed-unexecuted-source': 1,
            'archived-malformed-unexecuted-audit-input': 1,
        })
        self.assertEqual(archive.partition(self.paths(), self.active, self.load()), self.active)

    def test_all_roles_require_exact_bytes_and_presence(self):
        for name in self.load():
            with self.subTest(name=name):
                raw = self.read(name)
                self.pin(name, raw + b'altered')
                with self.assertRaisesRegex(ValueError, 'historical evidence bytes differ'):
                    self.load()
                (self.root / name).unlink()
                with self.assertRaisesRegex(ValueError, 'missing pinned file'):
                    self.load()
                self.pin(name, raw)

    def test_all_providers_and_native_receipts_are_bound(self):
        names = list(self.active) + [self.prefix + n for n in archive.EARLIER010_METADATA]
        for name in names:
            with self.subTest(name=name):
                raw = self.read(name)
                self.pin(name, raw + b'altered')
                with self.assertRaisesRegex(ValueError, 'historical evidence bytes differ'):
                    self.load()
                self.pin(name, raw)
        # Canonical active providers may have changed independently. Only the
        # fixed historical copies satisfy these original receipt pins.
        for name in sorted(self.active):
            retained = archive.HISTORICAL_PROVIDER_PATHS[name]
            self.pin(retained, self.read(name))
            self.pin(name, b'current active source has a different identity')
        self.assertEqual(len(self.load()), 12)
        for name in sorted(self.active):
            retained = archive.HISTORICAL_PROVIDER_PATHS[name]
            saved = self.read(retained)
            self.pin(retained, saved + b'altered')
            with self.assertRaisesRegex(ValueError, 'historical evidence bytes differ'):
                self.load()
            self.pin(retained, saved)

    def test_malformed_originals_cannot_be_substituted_with_corrected_pair(self):
        self.pin(self.bad_src, self.read(self.src))
        self.pin(self.bad_audit, self.read(self.audit))
        with self.assertRaisesRegex(ValueError, 'historical evidence bytes differ'):
            self.load()

    def test_no_unlisted_raw_path_or_active_overlap(self):
        self.pin(self.prefix + 'another.lean', b'')
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), self.active, self.load())
        with self.assertRaisesRegex(ValueError, 'archive overlaps active registry'):
            archive.partition(self.paths(), self.active | {self.src}, self.load())

    def test_inert_audit_imports_still_checked_and_no_active_import_satisfaction(self):
        records = self.load()
        module = archive.EARLIER010_NAMESPACE + 'Earlier010Actual196'
        module_path = lambda m: 'lean/' + m.replace('.', '/') + '.lean'
        imports = [(p, module) for p in (self.audit, self.copy_audit, self.bad_audit)]
        archive.check_imports(imports, self.active, records, module_path)
        for p in records:
            with self.subTest(path=p):
                with self.assertRaisesRegex(ValueError, 'outside pinned checkpoint closure'):
                    archive.check_imports([(p, 'P196.Unknown')], self.active, records, module_path)
        with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'):
            archive.check_imports([(self.provider, module)], self.active, records, module_path)

    def test_explicit_exact_scope_and_no_duplicate_entry(self):
        self.entry['original_head'] = '0' * 40
        self.save()
        with self.assertRaisesRegex(ValueError, 'earlier010 manifest scope differs'):
            self.load()
        self.entry.update(archive.EARLIER010_ENTRY)
        self.manifest['checkpoints'].append(dict(self.entry))
        self.save()
        with self.assertRaisesRegex(ValueError, 'duplicate archived path'):
            self.load()
        self.manifest['checkpoints'] = []
        self.save()
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), self.active, self.load())


if __name__ == '__main__':
    unittest.main()
