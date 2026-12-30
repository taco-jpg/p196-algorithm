import csv
from pathlib import Path
import subprocess

root = 'research/checkpoints/2fda-native-symbolic'
index = Path(root) / 'execution-log-restoration.tsv'
archive = '9465c9f7bb63a5179c392737f5e1a66fe82ad4cb'


def git(*args, data=None):
    return subprocess.check_output(['git', '--no-replace-objects', *args], input=data)


def files(revision):
    result = {}
    for entry in git('ls-tree', '-rz', revision, '--', 'research/checkpoints').split(b'\0'):
        if entry:
            metadata, raw_name = entry.split(b'\t', 1)
            mode, kind, oid = metadata.decode().split()
            if kind == 'blob':
                result[raw_name.decode()] = (mode, oid)
    return result


original = files(archive)
latest = files('HEAD')
with index.open(newline='') as handle:
    rows = list(csv.DictReader(handle, delimiter='\t'))
removed = {row['original_path'] for row in rows}
assert len(rows) == len(removed) == 216
canonical = {}
for path, identity in sorted(latest.items(), key=lambda pair: ('/full-originals/' in pair[0], len(pair[0]), pair[0])):
    if path not in removed:
        canonical.setdefault(identity, path)
staged = []
for row in rows:
    prior = row['original_path']
    identity = (row['git_mode'], row['git_blob'])
    assert original[prior] == identity, prior
    if prior in latest:
        assert latest[prior] == identity, prior
        staged.append(prior)
    retained = row['retained_identical_copy']
    if latest.get(retained) != identity or retained in removed:
        row['retained_identical_copy'] = canonical[identity]
with index.open('w', newline='') as handle:
    writer = csv.DictWriter(handle, fieldnames=['original_path','git_mode','git_blob','bytes','retained_identical_copy'], delimiter='\t', lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
if staged:
    git('rm', '--pathspec-from-file=-', '--pathspec-file-nul', data=b''.join(path.encode() + b'\0' for path in sorted(staged)))
git('add', '--', str(index))
print(f'{len(staged)} exact duplicate paths removed. {len(rows)-len(staged)} previously retired paths linked to their exact bytes.')
