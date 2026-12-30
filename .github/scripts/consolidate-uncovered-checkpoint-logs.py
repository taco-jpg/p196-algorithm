import hashlib
import json
import os
from pathlib import Path
import subprocess

history = Path('research/checkpoints/2fda-native-symbolic')
source_ref = 'refs/tags/p196-cp434-exact-retained-snapshot-20261230T023300Z'
source_commit = '0d83341252c10cd8648628beb419f62e83c37ae7'


def git(*args, data=None):
    return subprocess.check_output(['git', '--no-replace-objects', *args], input=data)


def git_objects(revision):
    result = {}
    for row in git('ls-tree','-rz',revision,'--','research/checkpoints').split(b'\0'):
        if row:
            entry, name = row.split(b'\t', 1)
            mode, kind, blob = entry.decode().split()
            if kind == 'blob':
                result[name.decode()] = (mode, blob)
    return result


assert git('rev-parse', source_ref+'^{commit}').decode().strip() == source_commit
sources = git_objects(source_commit)
current = git_objects('HEAD')
tracked = {entry['path'] for f in history.glob('frozen-duplicate-custody*-manifest.json')
           for entry in json.loads(f.read_bytes())['entries']}
candidates = json.loads((Path(os.environ['RUNNER_TEMP'])/'remaining-exact-archives.json').read_bytes())
selected = {
    row['path']:row for row in candidates
    if row['path'] not in tracked and current.get(row['path']) == (row['mode'], row['blob'])
    and sources.get(row['path']) == (row['mode'], row['blob'])
}
canonical = {}
for name, identity in sorted(current.items(), key=lambda pair: ('/full-originals/' in pair[0], len(pair[0]), pair[0])):
    if name not in selected:
        canonical.setdefault(identity,name)
entries = []
for name, row in sorted(selected.items()):
    proof = canonical.get((row['mode'], row['blob']))
    if proof is None:
        continue
    raw = Path(name).read_bytes()
    assert len(raw) == row['bytes'], name
    assert raw == Path(proof).read_bytes(), name
    assert row['blob'] == hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(), name
    entries.append({'path':name,'source_path':name,'mode':row['mode'],'git_blob':row['blob'],
                    'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),
                    'role':'Exact closed-checkpoint duplicate with a retained identical file at '+proof})
if not entries:
    raise SystemExit('No additional exact aliases with both a pinned source and a live copy')
filename = history/'frozen-duplicate-custody-batch3-manifest.json'
assert not filename.exists()
document = {'schema':'p196-git-evidence-reuse-v1','repository':'taco-jpg/p196-algorithm','source_ref':source_ref,'source_commit':source_commit,
            'command':'Restore exact historical duplicate paths into a new directory. Original checkpoint status and unique bytes are preserved.',
            'toolchain':'Git blob and SHA-256 checks only. This is historical custody metadata.', 'entries': entries}
filename.write_text(json.dumps(document, indent=2, sort_keys=True)+'\n')
git('rm','--pathspec-from-file=-','--pathspec-file-nul',data=b''.join(entry['path'].encode()+b'\0' for entry in entries))
notes = history/'FROZEN_DUPLICATE_CUSTODY.md'
with notes.open('a') as handle:
    handle.write(f'\n## Third frozen-duplicate batch\n\nThe [third custody manifest]({filename.name}) covers {len(entries)} additional exact duplicate checkpoint paths. Each entry binds the original path to a pinned source and an identical live copy. Use the same restoration command with the third manifest. All previous manifests remain authoritative for their original entries.\n')
git('add','--',str(filename),str(notes))
print(f'Retired {len(entries)} additional exact copies distinct from the published custody manifests.')
