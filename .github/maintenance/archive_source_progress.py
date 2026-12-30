"""Move exact source-progress snapshots into the Git-backed research archive."""
import collections
import json
from pathlib import Path
import subprocess
import sys

SOURCE = 'e5cf080527138839260d082b26ee328f296a674e'
SNAPSHOTS = (
    'research/checkpoints/494839-source-progress-cp431',
    'research/checkpoints/494839-source-progress-cp432',
    'research/checkpoints/494839-source-progress-cp433',
)
ARCHIVE = Path('docs/history/research/carry-boundaries')
REPO = 'https://github.com/taco-jpg/p196-algorithm'

def git(*args):
    return subprocess.check_output(['git', *args])

def entries(ref, *paths):
    files = {}
    for record in git('ls-tree', '-rz', '--full-tree', ref, '--', *paths).split(b'\0'):
        if not record:
            continue
        meta, name = record.split(b'\t', 1)
        mode, kind, blob = meta.decode().split()
        if kind != 'blob' or mode not in {'100644', '100755'}:
            raise ValueError('Unexpected archived Git mode: ' + name.decode())
        files[name.decode()] = (mode, blob)
    return files

def archive(base):
    original = entries(SOURCE, *SNAPSHOTS)
    current = entries(base, *SNAPSHOTS)
    if current != original or len(current) != 188:
        raise ValueError('A source-progress snapshot changed and needs review')
    contents = collections.Counter(original.values())
    manifest = dict(
        schema='p196-git-restoration-v1',
        source_commit=SOURCE,
        scope='Exact decimal scalar-boundary source-progress packets. These are retained source drafts and original evidence. No proof status is inferred from archiving.',
        file_count=len(original),
        distinct_mode_and_blob_pairs=len(contents),
        paths=[dict(path=path, git_mode=mode, git_blob=blob)
               for path, (mode, blob) in original.items()],
    )
    ARCHIVE.mkdir(parents=True, exist_ok=True)
    location = ARCHIVE / 'scalar-boundary-source-snapshots.json'
    location.write_text(json.dumps(manifest, indent=2) + '\n')
    lines = [
        '# Decimal scalar-boundary source snapshots',
        '',
        'The [restoration manifest](scalar-boundary-source-snapshots.json) records the',
        f'original Git paths, blobs and modes of {len(original)} files. The exact source,',
        'logs, checkpoint metadata and rejected revisions remain available at the',
        f'[pinned Git revision]({REPO}/tree/{SOURCE}).',
        '',
        '| Subject | Archived source and evidence |',
        '| --- | --- |',
    ]
    subjects = (
        'Incoming phase-57 and phase-61 source drafts',
        'Original native verification results and proposed source repairs',
        'Later phase refinements and independent source reviews',
    )
    for subject, path in zip(subjects, SNAPSHOTS, strict=True):
        lines.append(f'| {subject} | [Exact files]({REPO}/tree/{SOURCE}/{path}) |')
    lines.extend([
        '',
        'Restore the exact research environment in a detached worktree.',
        '',
        '\x60\x60\x60sh',
        f'git fetch --no-tags --depth=1 origin {SOURCE}',
        f'git worktree add --detach ../p196-scalar-boundary-replay {SOURCE}',
        '\x60\x60\x60',
        '',
        'The archived checkpoint instructions apply within that worktree.',
        '',
    ])
    (ARCHIVE / 'scalar-boundary-source-snapshots.md').write_text('\n'.join(lines))
    # The original paths are still reachable through the exact parent tree.
    subprocess.run(['git', 'rm', '-r', '-q', '--', *SNAPSHOTS], check=True)
    print('Archived', len(original), 'paths through', SOURCE, flush=True)

if __name__ == '__main__':
    archive(sys.argv[1])
