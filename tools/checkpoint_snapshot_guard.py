#!/usr/bin/env python3
"""Reject checkout-sized nested repository snapshots before catalogue/audit work.

Only path metadata is read. Exact frozen Git history remains valid custody;
this guard concerns copies in the current working tree, not retained tags.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import subprocess

PREFIX = 'research/checkpoints/'
MIN_FILES = 1000
MIN_LEAN = 100
MIN_WORKFLOWS = 3
MIN_BROAD_DIRS = 2
BROAD = {'docs', 'reports', 'results', 'calculation', 'research', 'tools'}


def detect(paths):
    """Return deterministic findings for repository-shaped, large loose snapshots.

    Identify a nested repo root by exact Lean, workflow, registry and README
    layout; count unique actual paths underneath it without opening any blob.
    Scope below research/checkpoints/<checkpoint>, including deeper nesting.
    Large scoped evidence, standalone original Lean files, compact manifests,
    and historical tags are not forbidden merely because of their size/name.
    """
    files = {name for name in paths if name.startswith(PREFIX)}
    anchors = defaultdict(Counter)
    for name in files:
        parts = name[len(PREFIX):].split('/')
        for i in range(1, len(parts)):
            tail = parts[i:]
            key = PREFIX + '/'.join(parts[:i])
            if tail[:2] == ['lean', 'P196'] and len(tail) > 2 and tail[-1].endswith('.lean'):
                anchors[key]['lean_files'] += 1
            elif tail[:2] == ['.github', 'workflows'] and len(tail) == 3 and tail[-1].endswith(('.yml', '.yaml')):
                anchors[key]['workflow_files'] += 1
            elif tail == ['lean', 'registry.json']:
                anchors[key]['registry_files'] += 1
            elif tail[:2] == ['lean', 'registry.d'] and len(tail) == 3 and tail[-1].endswith('.json'):
                anchors[key]['registry_files'] += 1
            elif tail == ['README.md']:
                anchors[key]['readme_files'] += 1
    candidates = {key for key, count in anchors.items()
                  if count['lean_files'] >= MIN_LEAN
                  and count['workflow_files'] >= MIN_WORKFLOWS
                  and count['registry_files'] and count['readme_files']}
    if not candidates:
        return []
    sizes = Counter()
    broad = defaultdict(set)
    for name in files:
        parts = name[len(PREFIX):].split('/')
        for i in range(1, len(parts)):
            key = PREFIX + '/'.join(parts[:i])
            if key in candidates:
                sizes[key] += 1
                if parts[i] in BROAD and len(parts) > i+1:
                    broad[key].add(parts[i])
    return [dict(root=key, paths=sizes[key], **dict(anchors[key]),
                 broad_directories=sorted(broad[key]))
            for key in sorted(candidates)
            if sizes[key] >= MIN_FILES and len(broad[key]) >= MIN_BROAD_DIRS]


def require_no_nested_snapshot(paths):
    findings = detect(paths)
    if findings:
        lines = [f"{row['root']}: {row['paths']:,} paths, {row['lean_files']:,} nested Lean sources, "
                 f"{row['workflow_files']} workflows, {row['registry_files']} registry files, README; "
                 f"repository directories {', '.join(row['broad_directories'])}"
                 for row in findings]
        raise ValueError('Loose nested repository snapshot is not permitted in a checkpoint. '
                         'Preserve exact source in a retained Git tag and use a compact '
                         'p196-git-frozen-snapshot-v1 custody manifest verified by the checkpoint audit. '
                         'Do not delete originals without verified custody.\n' + '\n'.join(lines))


def git_paths(root, tree=None):
    args = ['git', '-C', str(root)]
    if tree is not None:
        raw = subprocess.check_output(args + ['ls-tree', '-r', '--name-only', '-z', tree, '--', PREFIX])
        return [name for name in raw.decode().split('\0') if name]
    raw = subprocess.check_output(args + ['ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', PREFIX])
    deleted = set(subprocess.check_output(args + ['ls-files', '-z', '--deleted', '--', PREFIX]).decode().split('\0'))
    return [name for name in raw.decode().split('\0') if name and name not in deleted]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--tree', help='inspect a historical Git tree (metadata-only diagnostic)')
    args = parser.parse_args()
    try:
        require_no_nested_snapshot(git_paths(args.repo, args.tree))
    except ValueError as error:
        parser.exit(1, str(error) + '\n')
    print('Checkpoint snapshot guard: passed (path metadata only).')


if __name__ == '__main__':
    main()
