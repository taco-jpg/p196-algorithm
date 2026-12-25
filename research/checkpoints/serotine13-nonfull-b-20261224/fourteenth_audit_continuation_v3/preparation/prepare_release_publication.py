from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
HELD = R / 'nonfull_b_fourteenth_audit_continuation_v3'
BASE = R / 'nonfull_b_fourteenth_audit_continuation_release_v3'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_audit_continuation_v3'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
prior = json.loads((HELD / 'ci/publication_input.json').read_text())
known = {r['git_blob'] for r in prior['rows']}
known.add('b5cc0b9b223d1c915c1c6e9f32776626f1b712a3')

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
for name in ['release_after_review.py', 'prepare_release_publication.py', 'audit_selective_actual_run.py']:
    rows.append(row('preparation/' + name, HELD / 'preparation' / name))
old_workflow = R / 'nonfull_b_fourteenth_following_provenance_release_v2/ci/serotine13-fourteenth-following-provenance.yml'
retired = row('.github/workflows/serotine13-fourteenth-following-provenance.completed51691883935.yml.txt', old_workflow, True)
assert retired['git_blob'] == 'b5cc0b9b223d1c915c1c6e9f32776626f1b712a3'
rows.append(retired)
rows.append(row('.github/workflows/serotine13-fourteenth-audit-continuation.yml', CI / 'serotine13-fourteenth-audit-continuation.yml', True))
assert len({r['path'] for r in rows}) == len(rows)
result = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='c65ae1930b2a07afd52c8bd355c1efd30e2bccb0',
    base_tree_sha='5e15955d6f9271fd8b77883c75e1e85ef0c92546',
    status='REVIEWED_RELEASE_CANDIDATE_NATIVE_PENDING', scope=[21, 43],
    accepted_closure=[93, 68, 7, 1], native_processes=0, ref_mutations=0,
    delete_paths=['.github/workflows/serotine13-fourteenth-following-provenance.yml'], rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(result, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), already_reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    binary_files=sum(r['encoding']=='base64' for r in rows),
    publication_input_bytes=(CI / 'publication_input.json').stat().st_size,
    publication_input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
