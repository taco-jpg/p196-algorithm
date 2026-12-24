"""Exercise resource-option rejection without running research compilations."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class ReplayBatchOptionTests(unittest.TestCase):
    def test_invalid_replay_batches_fail_before_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools').mkdir(); (root / 'lean').mkdir()
            for name in ('verify.py', 'lean_source.py', 'registry_fragments.py'):
                shutil.copyfile(Path(__file__).parent / name, root / 'tools' / name)
            (root / 'lean/registry.json').write_text(json.dumps({
                'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'projects': {}}))
            for option, value in ((option, value)
                                  for option in ('KERNEL_REPLAY_BATCH_SIZE', 'KERNEL_REPLAY_CHUNK_SIZE')
                                  for value in ('0', '-1', 'invalid')):
                with self.subTest(option=option, batch=value):
                    report = root / 'report.json'
                    env = {k: v for k, v in os.environ.items()
                           if k not in ('KERNEL_REPLAY_BATCH_SIZE', 'KERNEL_REPLAY_CHUNK_SIZE')}
                    env[option] = value
                    result = subprocess.run([sys.executable, str(root / 'tools/verify.py'),
                        '--report-json', str(report), '--rules-only'],
                        env=env, capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('must be a positive integer', result.stderr)
                    evidence = json.loads(report.read_text())
                    self.assertEqual(evidence['status'], 'failed')
                    self.assertNotIn('build', evidence['phases'])

    def test_alias_agreement_and_disagreement_are_explicit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools').mkdir(); (root / 'lean').mkdir()
            for name in ('verify.py', 'lean_source.py', 'registry_fragments.py'):
                shutil.copyfile(Path(__file__).parent / name, root / 'tools' / name)
            (root / 'lean/registry.json').write_text(json.dumps({
                'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'projects': {}}))
            (root / 'lean/lean-toolchain').write_text('leanprover/lean4:v4.19.0\n')
            cases = [({'KERNEL_REPLAY_CHUNK_SIZE': '1'}, True),
                     ({'KERNEL_REPLAY_BATCH_SIZE': '1', 'KERNEL_REPLAY_CHUNK_SIZE': '1'}, True),
                     ({'KERNEL_REPLAY_BATCH_SIZE': '1', 'KERNEL_REPLAY_CHUNK_SIZE': '2'}, False)]
            for options, valid in cases:
                with self.subTest(options=options):
                    report = root / 'report.json'
                    env = {k: v for k, v in os.environ.items()
                           if k not in ('KERNEL_REPLAY_BATCH_SIZE', 'KERNEL_REPLAY_CHUNK_SIZE')}
                    env.update(options)
                    result = subprocess.run([sys.executable, str(root / 'tools/verify.py'),
                        '--report-json', str(report), '--rules-only'],
                        env=env, capture_output=True, text=True)
                    evidence = json.loads(report.read_text())
                    if valid:
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                        self.assertEqual(evidence['kernel_replay_batch_size'], 1)
                        self.assertEqual(evidence['phases']['build']['status'], 'not-run')
                    else:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn('must agree', result.stderr)
                        self.assertEqual(evidence['status'], 'failed')
                        self.assertNotIn('build', evidence['phases'])


if __name__ == '__main__':
    unittest.main()
