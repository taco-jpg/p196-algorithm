"""Bounded same-ZIP snapshot aliases preserve exact source occurrence scope."""
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import check_references as references


class ArchiveMemberAliasTests(unittest.TestCase):
    archive = 'evidence.zip'
    member = 'preflight/README.md'
    target = 'docs/history/physical_migration.json'
    snapshot = 'preservation/snapshots/before/' + target
    observation = 'preflight/integration-map-observation.json'
    registry = 'docs/ARCHIVE_MEMBER_ALIASES.json'

    @staticmethod
    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def put(self, root, name, data):
        p = root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)

    def zip_bytes(self, entries):
        buffer = io.BytesIO()
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', UserWarning)
            with zipfile.ZipFile(buffer, 'w') as archive:
                for name, body in entries:
                    archive.writestr(name, body)
        return buffer.getvalue()

    def ledger(self, root, value):
        self.put(root, self.registry, (json.dumps(value) + '\n').encode())

    def build(self, body=None, snapshot=None, extra=()):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        body = body or b'# Preflight\nCanonical `docs/history/physical_migration.json`.\n'
        snapshot = snapshot or b'{"base_commit":"fixture","moves":[]}\n'
        observed = json.dumps({'bytes': len(snapshot), 'sha256': self.digest(snapshot)}).encode()
        entries = [(self.member, body), (self.snapshot, snapshot), (self.observation, observed), *extra]
        archive = self.zip_bytes(entries)
        self.put(root, self.archive, archive)
        row = {'id': 'snapshot-fixture', 'archive_path': self.archive, 'archive_sha256': self.digest(archive),
               'member_path': self.member, 'member_sha256': self.digest(body), 'member_bytes': len(body),
               'logical_base': '.', 'line': 2, 'kind': 'source-path', 'target': self.target, 'occurrences': 1,
               'snapshot_member_path': self.snapshot, 'snapshot_sha256': self.digest(snapshot), 'snapshot_bytes': len(snapshot),
               'observation_member_path': self.observation, 'observation_sha256': self.digest(observed),
               'reason': 'Exact source occurrence and retained same-ZIP snapshot fixture.'}
        ledger = {'schema_version': 1, 'aliases': [row]}
        self.ledger(root, ledger)
        return root, ledger, entries

    def replace_archive(self, root, ledger, entries):
        raw = self.zip_bytes(entries)
        self.put(root, self.archive, raw)
        ledger['aliases'][0]['archive_sha256'] = self.digest(raw)
        self.ledger(root, ledger)

    def rows(self, report, member=None):
        source = self.archive + '!' + (member or self.member)
        return [r for r in report['references'] if r['source'] == source]

    def test_exact_snapshot_resolution_preserves_source_and_archive_bytes(self):
        root, ledger, _ = self.build()
        before = {p: (root / p).read_bytes() for p in (self.archive, self.registry)}
        report = references.check(root)
        rows = self.rows(report)
        self.assertEqual(len(rows), 1)
        self.assertEqual((rows[0]['line'], rows[0]['kind'], rows[0]['target']), (2, 'archived-source-path', self.target))
        self.assertEqual(rows[0]['status'], 'archive-resolved')
        self.assertEqual(rows[0]['resolved'], self.archive + '!' + self.snapshot)
        self.assertEqual(rows[0]['reference_context'], ledger['aliases'][0])
        self.assertIn('no current source or native acceptance', rows[0]['reference_context_scope'])
        self.assertEqual(before, {p: (root / p).read_bytes() for p in before})

    def test_no_ledger_keeps_original_missing_archive_path(self):
        root, _, _ = self.build()
        (root / self.registry).unlink()
        self.assertEqual(self.rows(references.check(root))[0]['status'], 'missing-archive-path')

    def test_missing_source_snapshot_or_observation_fails(self):
        for name in (self.member, self.snapshot, self.observation):
            with self.subTest(name=name):
                root, ledger, entries = self.build()
                self.replace_archive(root, ledger, [(n, b) for n, b in entries if n != name])
                with self.assertRaisesRegex(ValueError, 'regular member'):
                    references.check(root)

    def test_duplicate_and_case_ambiguous_members_fail(self):
        for name in (self.member, self.snapshot, self.observation):
            for duplicate in (name, name.upper()):
                with self.subTest(name=name, duplicate=duplicate):
                    root, ledger, entries = self.build()
                    self.replace_archive(root, ledger, entries + [(duplicate, b'conflicting bytes')])
                    with self.assertRaisesRegex(ValueError, 'ambiguous'):
                        references.check(root)

    def test_symlink_and_directory_bound_members_fail(self):
        for name in (self.member, self.snapshot, self.observation):
            for file_mode in (0o120777, 0o040755):
                with self.subTest(name=name, mode=file_mode):
                    root, ledger, entries = self.build()
                    info = zipfile.ZipInfo(name); info.external_attr = file_mode << 16
                    self.replace_archive(root, ledger, [(info if n == name else n, b) for n, b in entries])
                    with self.assertRaisesRegex(ValueError, 'regular member'):
                        references.check(root)

    def test_archive_or_individual_digest_mismatch_fails(self):
        for field in ('archive_sha256', 'member_sha256', 'snapshot_sha256', 'observation_sha256'):
            with self.subTest(field=field):
                root, ledger, _ = self.build()
                ledger['aliases'][0][field] = '0' * 64
                self.ledger(root, ledger)
                with self.assertRaises(ValueError): references.check(root)

    def test_changed_archive_envelope_is_rejected(self):
        root, _, _ = self.build()
        with zipfile.ZipFile(root / self.archive, 'a') as archive:
            archive.comment = b'new envelope'
        with self.assertRaisesRegex(ValueError, 'archive hash mismatch'): references.check(root)

    def test_refreshed_envelope_digest_does_not_hide_changed_bound_member(self):
        for name in (self.member, self.snapshot, self.observation):
            with self.subTest(name=name):
                root, ledger, entries = self.build()
                self.replace_archive(root, ledger, [(n, b.replace(b'fixture', b'changed') if n == name else b)
                                                      for n, b in entries])
                # The source does not contain fixture, so use an equal-sized substantive edit.
                if name == self.member:
                    self.replace_archive(root, ledger, [(n, b.replace(b'Canonical', b'Different') if n == name else b)
                                                          for n, b in entries])
                elif name == self.observation:
                    self.replace_archive(root, ledger, [(n, b.replace(b'"bytes"', b'"other"') if n == name else b)
                                                          for n, b in entries])
                with self.assertRaises(ValueError): references.check(root)

    def test_rehashed_observation_must_still_bind_the_actual_snapshot(self):
        root, ledger, entries = self.build()
        changed = json.dumps({'bytes': ledger['aliases'][0]['snapshot_bytes'], 'sha256': '0' * 64}).encode()
        ledger['aliases'][0]['observation_sha256'] = self.digest(changed)
        self.replace_archive(root, ledger, [(n, changed if n == self.observation else b) for n, b in entries])
        with self.assertRaisesRegex(ValueError, 'observation does not bind'): references.check(root)

    def test_occurrence_line_kind_count_and_logical_base_are_exact(self):
        mutations = {'line': 3, 'kind': 'markdown-link', 'occurrences': 2, 'logical_base': 'preflight',
                     'target': 'docs/history/other.json'}
        for field, value in mutations.items():
            with self.subTest(field=field):
                root, ledger, _ = self.build(); ledger['aliases'][0][field] = value; self.ledger(root, ledger)
                with self.assertRaises(ValueError): references.check(root)
        root, _, _ = self.build(body=b'# Preflight\n`docs/history/physical_migration.json` and `docs/history/physical_migration.json`.\n')
        with self.assertRaisesRegex(ValueError, 'occurrence missing or ambiguous'): references.check(root)

    def test_unlisted_occurrence_and_other_member_remain_unresolved(self):
        body = b'# Preflight\nCanonical `docs/history/physical_migration.json`.\nAgain `docs/history/physical_migration.json`.\n'
        root, _, _ = self.build(body=body, extra=[('other/README.md', b'`docs/history/physical_migration.json`\n')])
        report = references.check(root)
        self.assertEqual([r['status'] for r in self.rows(report)], ['archive-resolved', 'missing-archive-path'])
        self.assertEqual(self.rows(report, 'other/README.md')[0]['status'], 'missing-archive-path')

    def test_other_zip_and_current_files_cannot_replace_missing_same_zip_target(self):
        # A current ordinary file is present; no separate migration ledger is needed.
        self.target = 'docs/history/retained.json'
        self.snapshot = 'preservation/snapshots/before/' + self.target
        root, ledger, entries = self.build(body=b'# Preflight\nCanonical `docs/history/retained.json`.\n')
        self.put(root, self.target, b'{"unrelated":"current"}\n')
        self.put(root, 'other.zip', self.zip_bytes([(self.snapshot, entries[1][1])]))
        self.replace_archive(root, ledger, [(n, b) for n, b in entries if n != self.snapshot])
        with self.assertRaisesRegex(ValueError, 'regular member'): references.check(root)

    def test_unsafe_paths_fragments_and_wrong_snapshot_namespace_fail(self):
        for field in ('archive_path', 'member_path', 'target', 'snapshot_member_path', 'observation_member_path'):
            for value in ('../escape', '/absolute', 'a//b', 'a%2fb', 'a!b', 'a#L1', 'a?query'):
                with self.subTest(field=field, value=value):
                    root, ledger, _ = self.build(); ledger['aliases'][0][field] = value; self.ledger(root, ledger)
                    with self.assertRaises(ValueError): references.check(root)
        root, ledger, _ = self.build(); ledger['aliases'][0]['snapshot_member_path'] = 'other/' + self.target; self.ledger(root, ledger)
        with self.assertRaises(ValueError): references.check(root)

    def test_duplicate_aliases_keys_and_strict_schema_fail(self):
        mutations = [lambda d: d.update(schema_version=True), lambda d: d.update(extra=[]),
                     lambda d: d.update(aliases={}), lambda d: d['aliases'][0].update(line=True),
                     lambda d: d['aliases'][0].update(snapshot_bytes=0), lambda d: d['aliases'][0].update(unknown='x'),
                     lambda d: d['aliases'][0].pop('reason'), lambda d: d['aliases'][0].update(member_sha256='BAD'),
                     lambda d: d['aliases'].append(deepcopy(d['aliases'][0]))]
        for mutate in mutations:
            root, ledger, _ = self.build(); mutate(ledger); self.ledger(root, ledger)
            with self.assertRaises(ValueError): references.check(root)
        root, _, _ = self.build(); self.put(root, self.registry, b'{"schema_version":1,"schema_version":1,"aliases":[]}')
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'): references.check(root)

    def test_context_member_and_snapshot_alias_cannot_overlap(self):
        root, ledger, entries = self.build(); source = entries[0][1]
        self.put(root, 'docs/page.md', source)
        context = {'schema_version': 1, 'contexts': [{'id': 'current-page', 'archive_path': self.archive,
                    'archive_sha256': ledger['aliases'][0]['archive_sha256'], 'member_path': self.member,
                    'member_sha256': self.digest(source), 'context_document': 'docs/page.md',
                    'context_sha256': self.digest(source), 'reason': 'Exact page fixture.'}]}
        self.put(root, 'docs/ARCHIVE_REFERENCE_CONTEXTS.json', json.dumps(context).encode())
        with self.assertRaisesRegex(ValueError, 'same-ZIP before snapshot'): references.check(root)

    def test_snapshot_hashing_uses_bounded_reads(self):
        root, _, _ = self.build(snapshot=b'large retained fixture\n' * 100000)
        reads = []; original = zipfile.ZipExtFile.read
        def monitored(stream, size=-1):
            if stream.name == self.snapshot:
                reads.append(size)
            return original(stream, size)
        with patch.object(zipfile.ZipExtFile, 'read', monitored):
            self.assertEqual(self.rows(references.check(root))[0]['status'], 'archive-resolved')
        self.assertGreater(len(reads), 2)
        self.assertEqual(set(reads), {1024 * 1024})


if __name__ == '__main__':
    unittest.main()
