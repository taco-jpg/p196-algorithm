from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
HELD = R / 'nonfull_b_sharp_controls_v1'
BASE = R / 'nonfull_b_sharp_controls_release_v1'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/sharp_controls_v1'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
prior = json.loads((HELD / 'ci/publication_input.json').read_text())
known = {r['git_blob'] for r in prior['rows']}
known.add('5f96287420d1ee9fca0419a12eed16f47a75b97d')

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
assert r['new_native_processes'] == 0 and r['scope'] == [12, 50]
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for local in sorted(CI.iterdir()):
    if local.is_file() and local.name not in ['packet.tar.gz', 'publication_input.json', 'publication_readback.json']:
        rows.append(row('ci/' + local.name, local))
rows.append(row('ci/archive_preflight/receipt.json', CI / 'archive_preflight/receipt.json'))
for name in ['release_after_review.py', 'prepare_release_publication.py']:
    rows.append(row('preparation/' + name, HELD / 'preparation' / name))
old_workflow = R / 'nonfull_b_fourteenth_center_continuation_release_v6/ci/serotine13-fourteenth-center-continuation-v6.yml'
retired = row('.github/workflows/serotine13-fourteenth-center-continuation-v6.completed51702638104.yml.txt', old_workflow, True)
assert retired['git_blob'] == '5f96287420d1ee9fca0419a12eed16f47a75b97d'
rows.append(retired)
rows.append(row('.github/workflows/serotine13-sharp-controls-v1.yml', CI / 'serotine13-sharp-controls-v1.yml', True))
assert len({r['path'] for r in rows}) == len(rows)
result = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha=json.loads((HELD / 'ci/publication_readback.json').read_text())['commit'],
    base_tree_sha=json.loads((HELD / 'ci/publication_readback.json').read_text())['tree'],
    status='REVIEWED_RELEASE_CANDIDATE_NATIVE_PENDING', scope=[12, 50],
    accepted_closure=[93, 79, 7, 1, 3], native_processes=0, ref_mutations=0,
    delete_paths=['.github/workflows/serotine13-fourteenth-center-continuation-v6.yml'], rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(result, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), already_reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    binary_files=sum(r['encoding']=='base64' for r in rows),
    publication_input_bytes=(CI / 'publication_input.json').stat().st_size,
    publication_input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
