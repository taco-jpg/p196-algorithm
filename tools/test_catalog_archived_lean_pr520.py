"""PR520 original author receipts do not confer independent or active acceptance."""
import json
from pathlib import Path
import tempfile
import unittest

import catalog_archived_lean as archive


class OriginalReceiptTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.entries = [self.fixture(True), self.fixture(False)]
        self.save()

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = content if isinstance(content, bytes) else (json.dumps(content) + '\n').encode()
        path.write_bytes(raw)
        return archive.git_blob(raw)

    def read(self, name):
        return json.loads((self.root / name).read_bytes())

    def fixture(self, k3):
        prefix = 'research/checkpoints/manager529-' + ('k3-mandatory-fields' if k3 else 'terminal-tail-head')
        count = 2 if k3 else 4
        files, modules, stages, audits, roles, blobs = [], {}, {}, {}, {}, {}
        for i in range(count + (1 if k3 else 3)):
            src = i < count
            rel = ('P196/Example/Module' + str(i) if src else 'Audit' + str(i)) + '.lean'
            name = prefix + '/' + rel
            raw = b'import P196.Provider\n'
            sha, blob = archive.digest(raw), self.write(name, raw)
            blobs[name] = blob
            roles[name] = 'archived-original-checked-source' if src else 'archived-original-audit-input'
            if k3:
                files.append(dict(original_path=rel, checkpoint_path=rel, storage='raw',
                                  original_sha256=sha, stored_sha256=sha, original_bytes=len(raw), stored_bytes=len(raw), git_blob=blob))
            else:
                files.append(dict(path=name, relative=rel, sha256=sha, bytes=len(raw), git_blob=blob))
            if src:
                modules[rel] = dict(module=rel[:-5].replace('/', '.'), source_path=rel,
                                    source='/old/' + rel, source_sha256=sha, object_sha256='a' * 64)
                commands = [('compile', ['lean', '-o', rel[:-5] + '.olean', rel], 'a' * 64),
                            ('replay', ['lean4checker', rel[:-5].replace('/', '.')], 'a' * 64)]
            else:
                audits[rel] = sha
                commands = [('audit', ['lean', rel], None)]
            for label, argv, obj in commands:
                stage = f'{i}_{label}'
                stages[stage] = dict(stage=stage, returncode=0, source='/old/' + rel,
                                     source_sha256=sha, source_sha256_after=sha, argv=argv, object_sha256=obj)
        # .lean.txt is explicitly outside the raw Lean registry.
        self.write(prefix + '/SourceOnly.lean.txt', b'import P196.Unknown\n')
        providers = []
        for ext in ('lean', 'olean'):
            rel = 'P196/Provider.' + ext
            providers.append(dict(path=rel, copied_without_native_execution=True, sha256='b' * 64) if k3 else
                             dict(destination='/old/' + rel, operation='UNCHANGED_REUSE', sha256='b' * 64))
        if k3:
            summary = []
            for stage, data in stages.items():
                receipt = 'logs/' + stage + '.json'
                self.write(prefix + '/' + receipt, data)
                summary.append(dict(stage=stage, returncode=0, receipt=receipt,
                                    receipt_sha256=archive.digest((self.root / prefix / receipt).read_bytes())))
            # Original failed attempt remains in the result, never credited.
            summary.append(dict(stage='failed', returncode=1))
            result = dict(status='COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_FULL_IMPORTED_CONTRACT_AUDIT_PASS',
                          modules=list(modules.values()), stages=summary)
        else:
            result = dict(status='FOUR_NEW_MODULES_COMPILE_REPLAY_FULL_CONTRACT_AUDITS_PASS',
                          modules=modules, stages=stages, audit_sources=audits)
        pins = {}
        for name, body in [('MANIFEST.json', {'original_files' if k3 else 'files': files}),
                           ('RESULT.json', result), ('DEPENDENCIES.json', {'providers': providers})]:
            pins[name] = self.write(prefix + '/' + name, body)
        return dict(root=prefix, layout='manager529-k3' if k3 else 'manager529-tail', original_head='c' * 40,
                    evidence_git_blobs=pins, provider_count=1, git_blobs=blobs, roles=roles)

    def save(self):
        self.write(archive.MANIFEST, dict(schema=1, checkpoints=self.entries))

    def paths(self):
        return {p.relative_to(self.root).as_posix() for p in self.root.rglob('*') if p.is_file()}

    def load(self):
        return archive.load(self.root, self.paths())

    def test_exact_roles_inert_and_imports(self):
        result = self.load()
        roles = [v[0] for v in result.values()]
        self.assertEqual(roles.count('archived-original-checked-source'), 6)
        self.assertEqual(roles.count('archived-original-audit-input'), 4)
        self.assertNotIn('archived-independently-checked-source', roles)
        self.assertEqual(archive.partition(self.paths(), set(), result), set())
        archive.check_imports([(p, 'P196.Provider') for p in result], set(), result, lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_changed_or_missing_raw_fails(self):
        path = next(iter(self.entries[0]['git_blobs']))
        self.write(path, b'altered')
        with self.assertRaisesRegex(ValueError, 'historical source bytes differ'):
            self.load()
        (self.root / path).unlink()
        with self.assertRaisesRegex(ValueError, 'missing pinned file'):
            self.load()

    def test_role_cannot_be_promoted(self):
        for role in ('archived-independently-checked-source', 'archived-original-audit-input'):
            entry = self.entries[0]
            path = next(p for p, r in entry['roles'].items() if r == 'archived-original-checked-source')
            entry['roles'][path] = role
            self.save()
            with self.assertRaisesRegex(ValueError, 'original role differs'):
                self.load()
            entry['roles'][path] = 'archived-original-checked-source'

    def test_receipt_and_provider_pin_fail_closed(self):
        for name in ('MANIFEST.json', 'RESULT.json', 'DEPENDENCIES.json'):
            path = self.entries[0]['root'] + '/' + name
            before = (self.root / path).read_bytes()
            self.write(path, before + b' ')
            with self.assertRaisesRegex(ValueError, 'original evidence bytes differ'):
                self.load()
            self.write(path, before)

    def test_failed_stage_cannot_be_credited_even_if_result_repinned(self):
        entry = self.entries[1]
        path = entry['root'] + '/RESULT.json'
        result = self.read(path)
        result['stages']['0_replay']['returncode'] = 1
        entry['evidence_git_blobs']['RESULT.json'] = self.write(path, result)
        self.save()
        with self.assertRaisesRegex(ValueError, 'original compile/replay pair absent'):
            self.load()

    def test_stage_receipt_hash_is_bound(self):
        entry = self.entries[0]
        self.write(entry['root'] + '/logs/0_compile.json', {})
        with self.assertRaisesRegex(ValueError, 'original stage receipt differs'):
            self.load()

    def test_audit_is_not_module_even_if_role_edited(self):
        entry = self.entries[1]
        path = next(p for p, r in entry['roles'].items() if r == 'archived-original-audit-input')
        entry['roles'][path] = 'archived-original-checked-source'
        self.save()
        with self.assertRaisesRegex(ValueError, 'original role differs'):
            self.load()

    def test_unknown_raw_and_active_archive_overlap_fail(self):
        records = self.load()
        with self.assertRaisesRegex(ValueError, 'archive overlaps active registry'):
            archive.partition(self.paths(), {next(iter(records))}, records)
        self.write(self.entries[0]['root'] + '/Unlisted.lean', b'')
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), set(), records)

    def test_archive_cannot_supply_active_import_and_closure_is_bounded(self):
        records = self.load()
        with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'):
            archive.check_imports([('lean/P196/Active.lean', 'P196.Example.Module0')], {'lean/P196/Active.lean'}, records,
                                  lambda m: 'lean/' + m.replace('.', '/') + '.lean')
        with self.assertRaisesRegex(ValueError, 'outside pinned checkpoint closure'):
            archive.check_imports([(next(iter(records)), 'P196.Unpinned')], set(), records,
                                  lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_unknown_layout_rejected(self):
        self.entries[0]['layout'] = 'unknown'
        self.save()
        with self.assertRaisesRegex(ValueError, 'unknown archive receipt layout'):
            self.load()


if __name__ == '__main__':
    unittest.main()
