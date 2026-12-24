from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
HELD = R / 'nonfull_b_fourteenth_following_v1'
BASE = R / 'nonfull_b_fourteenth_following_release_v1'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_following_v1'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
prior = json.loads((HELD / 'ci/publication_input.json').read_text())
known = {r['git_blob'] for r in prior['rows']}
known.add('2cc4c5ad5f90eda7b947438d62b9b26366aa825c')

def row(path, local, external=False):
    raw = local.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    result = dict(path=path if external else PREFIX + '/' + path,
        relative_path=None if external else path, local=str(local), bytes=len(raw),
        sha256=sha(raw), git_blob=blob)
    if blob in known:
        result['encoding'] = 'existing_git_blob'
    elif path.endswith('.tar.gz'):
        result['encoding'] = 'base64'
    else:
        result.update(encoding='utf-8', content=raw.decode('utf-8'))
    return result

p = json.loads((GATE / 'pins.json').read_text())
r = json.loads((CI / 'release_binding.json').read_text())
assert p['preparation_hold'] is False and r['source_preflight_exit'] == 0
assert r['new_native_processes'] == 0 and r['scope'] == [21, 43]
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for local in sorted(CI.iterdir()):
    if local.is_file() and local.name not in ['packet.tar.gz', 'publication_input.json', 'publication_readback.json']:
        rows.append(row('ci/' + local.name, local))
rows.append(row('ci/archive_preflight/receipt.json', CI / 'archive_preflight/receipt.json'))
for name in ['release_after_review.py', 'prepare_release_publication.py']:
    rows.append(row('preparation/' + name, HELD / 'preparation' / name))
old_workflow = R / 'nonfull_b_thirteenth_controls_canonical_residue_release_v4_complete/ci/serotine13-thirteenth-controls-canonical-residue.yml'
retired = row('.github/workflows/serotine13-thirteenth-controls-canonical-residue.completed51687877016.yml.txt', old_workflow, True)
assert retired['git_blob'] == '2cc4c5ad5f90eda7b947438d62b9b26366aa825c'
rows.append(retired)
rows.append(row('.github/workflows/serotine13-fourteenth-following.yml', CI / 'serotine13-fourteenth-following.yml', True))
assert len({r['path'] for r in rows}) == len(rows)
result = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='a87eee753f7d1a0c5094cba0f3bc56424e64587e',
    base_tree_sha='2753d998a87533342e1029b04fd26937a1b1b6fd',
    status='REVIEWED_RELEASE_CANDIDATE_NATIVE_PENDING', scope=[21, 43],
    accepted_closure=[93, 68, 7, 1], native_processes=0, ref_mutations=0,
    delete_paths=['.github/workflows/serotine13-thirteenth-controls-canonical-residue.yml'], rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(result, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), already_reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    binary_files=sum(r['encoding']=='base64' for r in rows),
    publication_input_bytes=(CI / 'publication_input.json').stat().st_size,
    publication_input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
