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
            for name in ('verify.py', 'lean_source.py'):
                shutil.copyfile(Path(__file__).parent / name, root / 'tools' / name)
            (root / 'lean/registry.json').write_text(json.dumps({
                'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'projects': {}}))
            for value in ('0', '-1', 'invalid'):
                with self.subTest(batch=value):
                    report = root / 'report.json'
                    result = subprocess.run([sys.executable, str(root / 'tools/verify.py'),
                        '--report-json', str(report), '--rules-only'],
                        env=dict(os.environ, KERNEL_REPLAY_BATCH_SIZE=value), capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('must be a positive integer', result.stderr)
                    evidence = json.loads(report.read_text())
                    self.assertEqual(evidence['status'], 'failed')
                    self.assertNotIn('build', evidence['phases'])


if __name__ == '__main__':
    unittest.main()
