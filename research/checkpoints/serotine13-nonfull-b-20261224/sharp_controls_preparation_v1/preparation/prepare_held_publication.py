from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_sharp_controls_v1'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/sharp_controls_preparation_v1'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
p = json.loads((GATE/'pins.json').read_text())
package = json.loads((CI/'package_receipt.json').read_text())
assert p['preparation_hold'] is True and package['source_preflight_exit'] == 0
assert package['scope'] == [12,50] and package['new_native_processes'] == 0
known = set()
for name in [
    'nonfull_b_fourteenth_center_run51702638104/publication_input.json',
    'nonfull_b_fourteenth_center_continuation_release_v6/ci/publication_input.json',
    'nonfull_b_fourteenth_center_continuation_v6/ci/publication_input.json',
]:
    known.update(row['git_blob'] for row in json.loads((R/name).read_text())['rows'])
paths = [('gate/'+name,GATE/name) for name in sorted(list(p['prepared_files'])+['pins.json'])]
paths.append(('packet.tar.gz',CI/'packet.tar.gz'))
excluded = {'materialized_packet','archive_preflight_work','selected_identity_work','source_preflight_work'}
for file in sorted(CI.rglob('*')):
    if not file.is_file(): continue
    relative = file.relative_to(CI)
    if relative.parts[0] in excluded: continue
    if 'frozen_packet' in relative.parts: continue
    if relative.as_posix() in ['packet.tar.gz','publication_input.json','publication_readback.json']: continue
    paths.append(('ci/'+relative.as_posix(),file))
for file in sorted((BASE/'preparation').rglob('*')):
    if file.is_file() and '__pycache__' not in file.parts:
        paths.append(('preparation/'+file.relative_to(BASE/'preparation').as_posix(),file))
assert len(paths)==len({name for name,_ in paths})
rows=[]
for name,file in paths:
    raw=file.read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    row=dict(path=PREFIX+'/'+name,relative_path=name,local=str(file),bytes=len(raw),sha256=sha(raw),git_blob=blob)
    if blob in known: row['encoding']='existing_git_blob'
    elif name.endswith(('.gz','.zip','.olean')): row['encoding']='base64'
    else: row.update(encoding='utf-8',content=raw.decode())
    rows.append(row)
result=dict(repository='taco-jpg/p196-algorithm',prefix=PREFIX,
    parent_sha='8819d16cee845511a91a319d927806df1cb78c4c',
    base_tree_sha='832ac42bc4e2b9b0e87cdc09da973a7ac956ac94',
    status='HELD_FIXED12_NATIVE_PENDING',scope=[12,50],
    accepted_closure=[93,79,7,1,3],native_processes=0,ref_mutations=0,rows=rows)
(CI/'publication_input.json').write_text(json.dumps(result,sort_keys=True)+'\n')
print(json.dumps(dict(files=len(rows),already_reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    binary_files=sum(r['encoding']=='base64' for r in rows),input_bytes=(CI/'publication_input.json').stat().st_size,
    input_sha256=sha((CI/'publication_input.json').read_bytes()))))
