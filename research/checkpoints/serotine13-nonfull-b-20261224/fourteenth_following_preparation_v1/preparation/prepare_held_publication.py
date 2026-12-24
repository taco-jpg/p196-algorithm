from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_following_v1'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_following_preparation_v1'
sha = lambda raw: hashlib.sha256(raw).hexdigest()

def row(path, local):
    raw = local.read_bytes()
    result = dict(path=PREFIX + '/' + path, relative_path=path, local=str(local),
        bytes=len(raw), sha256=sha(raw),
        git_blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest())
    if path.endswith('.tar.gz'):
        result['encoding'] = 'base64'
    else:
        result.update(encoding='utf-8', content=raw.decode('utf-8'))
    return result

p = json.loads((GATE / 'pins.json').read_text())
r = json.loads((CI / 'package_receipt.json').read_text())
assert p['preparation_hold'] is True and r['source_preflight_exit'] == 0
assert r['new_native_processes'] == 0 and r['scope'] == [21, 43]
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for name in ['MANIFEST.json', 'package_receipt.json', 'serotine13-fourteenth-following.yml.txt',
    'controller_delta.json', 'runner.py.diff', 'accepted_research.py.diff', 'accepted_phase.py.diff',
    'archive_materialization.json', 'archive_preflight_execution.json',
    'archive_preflight.stdout', 'archive_preflight.stderr', 'archive_preflight/receipt.json']:
    rows.append(row('ci/' + name, CI / name))
for local in sorted((CI / 'source_reviews').rglob('*')):
    if local.is_file():
        rows.append(row('ci/source_reviews/' + local.relative_to(CI / 'source_reviews').as_posix(), local))
for local in sorted((BASE / 'preparation').glob('*.py')):
    rows.append(row('preparation/' + local.name, local))
for local in sorted(CI.glob('root*review*.json')):
    rows.append(row('ci/' + local.name, local))
assert len({r['path'] for r in rows}) == len(rows)
publication = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='240955fc8ea8bfb34f6e5d9c3ed514f440b2516e',
    base_tree_sha='78ce427904c20096014904cb6c2e6ebd3d6df004',
    status='HELD_SOURCE_ONLY_NEW_NATIVE_PENDING', scope=[21, 43],
    accepted_closure=[93, 68, 7, 1], native_processes=0, ref_mutations=0,
    rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(publication, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), source_bytes=sum(r['bytes'] for r in rows),
    publication_input_bytes=(CI / 'publication_input.json').stat().st_size,
    binary_files=sum(r['encoding'] == 'base64' for r in rows),
    publication_input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
