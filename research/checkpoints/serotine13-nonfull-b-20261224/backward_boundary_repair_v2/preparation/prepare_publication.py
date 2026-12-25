"""Prepare an unattached release child; retain and retire the actual failed workflow."""
from pathlib import Path
import hashlib, json

root = Path(__file__).resolve().parent.parent
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/backward_boundary_repair_v2'
known = set(json.loads((root / 'preparation/known_git_blobs.json').read_bytes()))
paths = [p for p in (root / 'gate').rglob('*') if p.is_file()]
paths += [root / 'packet.tar.gz', root / 'README.md']
paths += [p for p in (root / 'ci').rglob('*') if p.is_file()
    and 'frozen_packet' not in p.relative_to(root / 'ci').parts
    and p.relative_to(root / 'ci').as_posix() != 'archive_preflight/pins.json']
paths += [p for p in (root / 'preparation').iterdir() if p.is_file()
    and p.name not in ['publication_input.json', 'publication_readback.json']]
rows = []
for path in sorted(set(paths)):
    assert not path.is_symlink()
    raw = path.read_bytes()
    relative = path.relative_to(root).as_posix()
    git = hashlib.sha1(b'blob ' + str(len(raw)).encode() + bytes([0]) + raw).hexdigest()
    row = dict(path=prefix + '/' + relative, relative_path=relative, local=str(path),
        bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(), git_blob=git)
    if git in known:
        row['encoding'] = 'existing_git_blob'
    elif path.suffix == '.gz':
        row['encoding'] = 'base64'
    else:
        row.update(encoding='utf-8', content=raw.decode())
    rows.append(row)
workflow = next(row for row in rows if row['relative_path'] == 'ci/serotine13-backward-boundary-repair-v2.yml')
report = dict(status='RELEASED_FIFTEEN_INPUTS_NATIVE_PENDING_NO_REF_MUTATION',
    repository='taco-jpg/p196-algorithm', parent_sha='60d4132989d19868d9fc1f25d52f93971ff32f8e',
    base_tree_sha='53f79fa1d5371174259c811258d1fa1161d8cbb5', prefix=prefix,
    new_modules=15, new_endpoints=35, accepted_dependencies=186,
    proof_native_processes=0, ref_mutations=0, rows=rows,
    workflow=dict(workflow, path='.github/workflows/serotine13-backward-boundary-repair-v2.yml'),
    retired_workflow=dict(old_path='.github/workflows/serotine13-backward-boundary-v1.yml',
        new_path='.github/workflows/serotine13-backward-boundary-v1.completed51712209722.yml.txt',
        git_blob='d0e6018e53994dd68fe83fe8ecce854932edbb44'))
out = root / 'preparation/publication_input.json'
out.write_text(json.dumps(report, separators=(',', ':')))
print(json.dumps(dict(rows=len(rows), payload_bytes=out.stat().st_size,
    workflow_git_blob=workflow['git_blob'], binaries=[{key: row[key]
        for key in ['relative_path', 'bytes', 'sha256', 'git_blob']}
        for row in rows if row['encoding'] == 'base64'])))
