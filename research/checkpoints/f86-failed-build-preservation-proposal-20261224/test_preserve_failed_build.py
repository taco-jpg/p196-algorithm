"""Synthetic files only. No genuine .olean, Lean process, repository or cache is used."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('failure_snapshot_proposal', HERE / 'preserve_failed_build.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)

class SyntheticSnapshots(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='f86-failure-snapshot-synthetic-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.repo = self.root / 'repo'
        self.build = self.repo / 'lean/.lake/build'
        self.lib = self.build / 'lib/lean/P196'
        self.lib.mkdir(parents=True)
        self.c = self.build / 'ir/P196/Dummy.c'
        self.c.parent.mkdir(parents=True)
        self.c.write_bytes(b'/* SYNTHETIC, NOT A REAL BUILD */\n')
        self.obj = self.lib / 'Dummy.olean'
        self.obj.write_bytes(b'SYNTHETIC: NOT A LEAN OBJECT\x00\x01\n')
        self.obj.chmod(0o440)
        self.trace = self.lib / 'Dummy.trace'
        self.trace.write_bytes(b'{"synthetic":true}\n')
        self.lib.chmod(0o750)
        (self.build / '.env').write_bytes(b'SYNTHETIC_SECRET_DO_NOT_COPY')
        (self.build / '.git').mkdir()
        (self.build / '.git/config').write_bytes(b'SYNTHETIC_CREDENTIAL_DO_NOT_COPY')
        other = self.build / 'lib/lean/Other.olean'
        other.write_bytes(b'UNRELATED_SYNTHETIC_MODULE')
        self.receipts = self.root / 'receipts'
        self.round = self.receipts / 'round_0001'
        self.round.mkdir(parents=True)
        self.modules = ['P196.Synthetic.M' + str(n) for n in range(172)]
        self.build_data = {'status': 'ACTUAL_BUILD_FAILED', 'exit_code': 1,
            'source_commit': 'b' * 40, 'modules': self.modules,
            'elapsed_seconds': 1.0, 'log_bytes': 0, 'log_sha256': 'e' * 64,
            'official_replay_performed_by_this_helper': False, 'P196_resolved': False}
        self.source_data = {'status': 'FIXED_SOURCE_PREPARED_GATE_NOT_YET_RUN',
            'publication_attempted': False, 'commit': 'b' * 40,
            'bootstrap': 'a' * 40, 'source_module_count': 172,
            'P196_resolved': False, 'base': 'd' * 40, 'base_source_preserved': True,
            'main_read_or_merged_before_compile': False, 'parents': ['a' * 40],
            'payload_paths': 172, 'round': 1, 'tree': 'f' * 40}
        self.write_receipts()
        self.out = self.root / 'snapshot'
        self.args = argparse.Namespace(repository=str(self.repo), receipts=str(self.receipts),
            output=str(self.out), build_receipt='round_0001/full_build_receipt.json',
            source_receipt='round_0001/source_receipt.json', bootstrap='a' * 40,
            run_id='123', run_attempt='1', step_outcome='failure', expected_modules=172)

    def write_receipts(self):
        (self.round / 'full_build_receipt.json').write_text(json.dumps(self.build_data) + '\n')
        (self.round / 'source_receipt.json').write_text(json.dumps(self.source_data) + '\n')

    def failed(self, pattern=None, kinds=helper.Refusal):
        with self.assertRaises(kinds) as got:
            helper.capture(self.args)
        if pattern:
            self.assertIn(pattern, str(got.exception))
        self.assertFalse((self.out / 'MANIFEST.json').exists())
        if (self.out / 'CAPTURE_FAILURE.json').exists():
            record = json.loads((self.out / 'CAPTURE_FAILURE.json').read_text())
            self.assertFalse(record['capture_complete'])
            self.assertFalse(record['kernel_acceptance_claimed'])

    def test_exact_bytes_modes_receipts_and_unaccepted_status(self):
        before = {p: p.read_bytes() for p in [self.obj, self.trace, self.c]}
        result = helper.capture(self.args)
        self.assertEqual(result['status'], 'UNACCEPTED_PARTIAL_BUILD_SNAPSHOT')
        self.assertTrue(result['capture_complete'])
        for field in ['atomic_filesystem_snapshot', 'object_source_binding_verified',
                      'kernel_acceptance_claimed', 'official_replay_claimed',
                      'accepted_export', 'restore_performed']:
            self.assertFalse(result[field])
        self.assertEqual(len(result['files']), 5)
        for relative, row in result['files'].items():
            p = self.out / relative
            data = p.read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), row['sha256'])
            self.assertEqual(len(data), row['bytes'])
            self.assertEqual(format(stat.S_IMODE(p.stat().st_mode), '04o'), row['mode'])
        self.assertEqual(stat.S_IMODE((self.out / 'build/lib/lean/P196').stat().st_mode), 0o750)
        for p, data in before.items():
            self.assertEqual(p.read_bytes(), data)
        for name in ['full_build_receipt.json', 'source_receipt.json']:
            self.assertEqual((self.out / 'receipts' / name).read_bytes(), (self.round / name).read_bytes())
        self.assertFalse((self.out / 'build/.env').exists())
        self.assertFalse((self.out / 'build/.git').exists())
        self.assertFalse((self.out / 'build/lib/lean/Other.olean').exists())
        self.assertEqual({r['path'] for r in result['excluded']}, {'.env', '.git', 'lib/lean/Other.olean'})

    def test_success_or_cancelled_step_is_not_eligible(self):
        for outcome in ['success', 'cancelled', 'skipped']:
            with self.subTest(outcome=outcome):
                self.args.step_outcome = outcome
                self.failed('ONLY_FAILED_STEP_IS_ELIGIBLE')
                self.assertFalse(self.out.exists())

    def test_successful_build_or_boolean_exit_is_not_failure(self):
        for value in [0, True]:
            with self.subTest(value=value):
                self.build_data['exit_code'] = value
                self.write_receipts()
                self.failed('NO_RECORDED_NONZERO_BUILD_EXIT')
                self.assertFalse(self.out.exists())

    def test_bootstrap_and_source_receipts_must_match(self):
        self.source_data['bootstrap'] = 'c' * 40
        self.write_receipts()
        self.failed('SOURCE_RECEIPT_IDENTITY_MISMATCH')

    def test_unexpected_receipt_fields_are_not_copied(self):
        self.source_data['credential'] = 'SYNTHETIC_DO_NOT_COPY'
        self.write_receipts()
        self.failed('UNEXPECTED_SOURCE_RECEIPT_FIELDS')
        self.assertFalse(self.out.exists())

    def test_receipt_parent_traversal_is_rejected(self):
        self.args.build_receipt = '../round_0001/full_build_receipt.json'
        self.failed('NONCANONICAL_PATH')

    def test_symlink_file_is_not_followed(self):
        secret = self.root / 'private'
        secret.write_bytes(b'SYNTHETIC_PRIVATE_SENTINEL')
        (self.lib / 'Alias.olean').symlink_to(secret)
        self.failed('SYMLINK_REJECTED')
        self.assertEqual(secret.read_bytes(), b'SYNTHETIC_PRIVATE_SENTINEL')
        self.assertFalse(any(p.name == 'Alias.olean' for p in self.out.rglob('*')))

    def test_symlink_build_ancestor_is_rejected(self):
        lake = self.repo / 'lean/.lake'
        moved = self.root / 'other-lake'
        lake.rename(moved)
        lake.symlink_to(moved, target_is_directory=True)
        self.failed(kinds=OSError)

    def test_hardlink_is_rejected(self):
        extra = self.root / 'linked-source'
        extra.write_bytes(b'SYNTHETIC_EXTERNAL_HARDLINK')
        os.link(extra, self.lib / 'Linked.olean')
        self.failed('HARDLINK_REJECTED')

    def test_fifo_is_rejected_without_opening(self):
        os.mkfifo(self.lib / 'Pipe.olean')
        self.failed('NONREGULAR_FILE')

    def test_special_permission_bits_are_rejected(self):
        self.trace.chmod(0o4644)
        self.failed('SPECIAL_MODE_REJECTED')

    def test_copy_detects_mid_copy_content_change(self):
        original = helper.copy_stream
        def mutate(sourcefd, targetfd, limit):
            result = original(sourcefd, targetfd, limit)
            self.c.write_bytes(b'CHANGED_SYNTHETIC_SOURCE\n')
            return result
        with patch.object(helper, 'copy_stream', mutate):
            self.failed('SOURCE_CHANGED_DURING_COPY')
        self.assertFalse((self.out / 'build/ir/P196/Dummy.c').exists())

    def test_copy_detects_same_name_inode_replacement(self):
        original = helper.copy_stream
        def replace(sourcefd, targetfd, limit):
            result = original(sourcefd, targetfd, limit)
            replacement = self.c.with_name('replacement')
            replacement.write_bytes(self.c.read_bytes())
            os.replace(replacement, self.c)
            return result
        with patch.object(helper, 'copy_stream', replace):
            self.failed(kinds=helper.Refusal)

    def test_final_inventory_detects_new_output(self):
        original = helper.inventory
        count = 0
        def change(fd):
            nonlocal count
            count += 1
            if count == 2:
                (self.lib / 'New.olean').write_bytes(b'NEW_SYNTHETIC_OUTPUT')
            return original(fd)
        with patch.object(helper, 'inventory', change):
            self.failed('BUILD_TREE_CHANGED_DURING_CAPTURE')

    def test_final_receipt_comparison_detects_mutation(self):
        original = helper.copy_stream
        changed = False
        def mutate(sourcefd, targetfd, limit):
            nonlocal changed
            result = original(sourcefd, targetfd, limit)
            if not changed:
                p = self.round / 'source_receipt.json'
                p.write_bytes(p.read_bytes() + b'\n')
                changed = True
            return result
        with patch.object(helper, 'copy_stream', mutate):
            self.failed('RECEIPTS_CHANGED_DURING_CAPTURE')

    def test_build_root_rebinding_is_detected(self):
        original = helper.inventory
        count = 0
        def replace_root(fd):
            nonlocal count
            count += 1
            result = original(fd)
            if count == 2:
                self.build.rename(self.root / 'old-build')
                self.build.mkdir()
            return result
        with patch.object(helper, 'inventory', replace_root):
            self.failed('BUILD_ROOT_REBOUND_DURING_CAPTURE')

    def test_snapshot_budget_refuses_before_payload_copy(self):
        with patch.object(helper, 'MAX_TOTAL_BYTES', 1):
            self.failed('SNAPSHOT_BUDGET_EXCEEDED')
        self.assertFalse((self.out / 'build').exists())

    def test_output_overlap_and_existing_output_are_rejected(self):
        self.args.output = str(self.repo / 'snapshot')
        self.failed('OUTPUT_SOURCE_OVERLAP')
        self.args.output = str(self.out)
        self.out.mkdir()
        sentinel = self.out / 'keep'
        sentinel.write_bytes(b'UNCHANGED')
        self.failed(kinds=FileExistsError)
        self.assertEqual(sentinel.read_bytes(), b'UNCHANGED')

    def test_only_the_recognized_repository_namespace_is_selected(self):
        allowed = ['lib/lean/P196.olean', 'lib/lean/P196/X.olean.hash',
                   'lib/lean/P196/X.ilean.trace', 'ir/P196/X.c', 'ir/P196/X.c.trace']
        rejected = ['lib/lean/Other/X.olean', 'lib/lean/P196/X.lean', 'lib/lean/P196/.env',
                    'bin/p196', 'ir/P196/X.c.o', 'lib/lean/P196/X.olean.backup']
        for p in allowed:
            self.assertTrue(helper.selected(p), p)
        for p in rejected:
            self.assertFalse(helper.selected(p), p)

if __name__ == '__main__':
    unittest.main(verbosity=2)
