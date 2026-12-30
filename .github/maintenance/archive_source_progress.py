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
    'research/checkpoints/494839-native43-evidence-52651592740',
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
    if current != original or len(current) != 1560:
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
        'Original terminal-family verification artifacts and runtime evidence',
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


def update_links():
    import hashlib
    documents = [["research/checkpoints/f86-spatial-three-charge-20261224/DERIVATION.md","829ae9a4a08b931b8830f78c7895b9c4770d9cd0"],["research/checkpoints/f86-spatial-three-charge-20261224/README.md","8db0c14b70efeb2f90c5204aec245e538105fe1f"],["research/checkpoints/f86-spatial-three-left-charge-20261224/DERIVATION.md","1ab2e767d87c6006a41b89a43950fdc6fc216301"],["research/checkpoints/f86-spatial-three-left-charge-20261224/README.md","97e8f9ad4c61e9e596322260ea2c04254dd6a327"],["research/checkpoints/f86-spatial-three-right-root-eight-20261224/GLUING_CHECK.md","6de7943651522df79facc175d3b8deb32ae8a1b2"]]
    moves = {
        b'../../../results/PeriodicCapSpatialThreeCharge.md':
            b'../../../results/digit-carry/cap-charge/spatial-three-right-mod11.md',
        b'../../../results/PeriodicCapSpatialThreeLeftCharge.md':
            b'../../../results/digit-carry/cap-charge/spatial-three-left-mod11.md',
    }
    changes = 0
    for name, expected in documents:
        path = Path(name)
        raw = path.read_bytes()
        if hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() != expected:
            raise ValueError('Historical navigation changed concurrently: ' + name)
        after = raw
        for old, new in moves.items():
            changes += after.count(old)
            after = after.replace(old, new)
        path.write_bytes(after)
    if changes != 6:
        raise ValueError('Expected six exact result-link updates')

if __name__ == '__main__':
    archive(sys.argv[1])
    update_links()
