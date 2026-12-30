"""Path-only guard regression; no retained payload clone needed."""
from pathlib import Path
import subprocess
import tempfile
import unittest
import checkpoint_snapshot_guard as guard

ROOT = 'research/checkpoints/494839-native44-retained-original43/'
# Actual CP434 marker paths and observed counts from 0d833412:90,435
# files, 6,590 lean/P196/*.lean, 25 workflows, 220 registry JSON files.
# Synthetic filler reproduces the shape and threshold; separate exact
# metadata-only historical check uses the original tagged tree.
def snapshot(root=ROOT, total=1000, lean=100, workflows=3):
    paths = {root + 'README.md', root + 'lean/registry.json',
             root + 'docs/ARCHIVE_CONTENTS.md', root + 'tools/verify.py'}
    paths |= {root + f'lean/P196/Module{i}.lean' for i in range(lean)}
    paths |= {root + f'.github/workflows/workflow{i}.yml' for i in range(workflows)}
    paths |= {root + f'research/evidence/file{i}.json' for i in range(total-len(paths))}
    return paths


class GuardTests(unittest.TestCase):
    def test_shape_at_threshold_is_rejected(self):
        with self.assertRaisesRegex(ValueError, '1,000 paths.*100 nested Lean sources'):
            guard.require_no_nested_snapshot(snapshot())

    def test_cp434_shape_and_observed_counts(self):
        paths = snapshot(total=90435-219, lean=6590, workflows=25)
        paths |= {ROOT + f'lean/registry.d/shard{i}.json' for i in range(219)}
        findings = guard.detect(paths)
        self.assertEqual([(r['root'],r['paths'],r['lean_files'],r['workflow_files'],r['registry_files']) for r in findings],
                         [(ROOT[:-1],90435,6590,25,220)])

    def test_deeper_root_and_duplicate_inputs(self):
        root = 'research/checkpoints/frozen/snapshot/repository/'
        paths = snapshot(root)
        result = guard.detect([*paths, *paths])
        self.assertEqual([(row['root'],row['paths']) for row in result], [(root[:-1],1000)])

    def test_compact_originals_and_manifest_allowed(self):
        paths = {ROOT + 'CUSTODY_MANIFEST.json', ROOT + 'README.md'}
        paths |= {ROOT + f'originals/lean/P196/Provider{i}.lean' for i in range(2000)}
        self.assertFalse(guard.detect(paths))

    def test_scoped_many_files_not_repository(self):
        paths = {ROOT + f'evidence/file{i}.log' for i in range(12500)}
        paths |= {ROOT + 'README.md', ROOT + 'lean/registry.json', ROOT + 'lean/P196/A.lean'}
        self.assertFalse(guard.detect(paths))

    def test_one_small_repo_fixture_allowed(self):
        self.assertFalse(guard.detect(snapshot(total=999)))

    def test_unrelated_checkpoint_markers_not_combined(self):
        a = snapshot(root='research/checkpoints/a/')
        paths = {name for name in a if '/.github/' not in name}
        paths |= {name.replace('/a/', '/b/', 1) for name in a if '/.github/' in name}
        self.assertFalse(guard.detect(paths))

    def test_canonical_subject_root_has_the_same_guard(self):
        root = 'research/automata/incoming-widths/source-history/frozen-original/'
        result = guard.detect(snapshot(root=root))
        self.assertEqual([(row['root'], row['paths'], row['lean_files'],
                           row['workflow_files'], row['registry_files']) for row in result],
                         [(root[:-1], 1000, 100, 3, 1)])
        with self.assertRaisesRegex(ValueError, '1,000 paths.*100 nested Lean sources'):
            guard.require_no_nested_snapshot(snapshot(root=root))
        self.assertFalse(guard.detect(snapshot(root=root, total=999)))

    def test_prepublication_index_sees_untracked_and_deleted(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(['git','init','-q',tmp], check=True)
            paths = snapshot()
            for name in paths:
                p = root / name
                p.parent.mkdir(parents=True,exist_ok=True)
                p.touch()
            self.assertEqual(set(guard.git_paths(root)),paths)
            subprocess.run(['git','-C',tmp,'add','.'],check=True)
            (root / (ROOT+'README.md')).unlink()
            self.assertNotIn(ROOT+'README.md',guard.git_paths(root))
            self.assertFalse(guard.detect(guard.git_paths(root)))


if __name__ == '__main__':
    unittest.main()
