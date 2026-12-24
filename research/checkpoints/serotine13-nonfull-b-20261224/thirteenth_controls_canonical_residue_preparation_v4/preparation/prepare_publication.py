from pathlib import Path
import hashlib
import json

root = Path('/workspace/scratch/4b38b451f007/nonfull_b_thirteenth_controls_canonical_residue_v4')
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_controls_canonical_residue_preparation_v4'
chosen = []
for p in sorted(root.rglob('*')):
    if not p.is_file() or '__pycache__' in p.parts:
        continue
    rel = p.relative_to(root).as_posix()
    if rel.startswith('ci/source_preflight/frozen_packet/') or rel.startswith('ci/source_preflight_work/'):
        continue
    if rel.startswith('preparation/build_attempt1/') and not rel.endswith('/failure.json'):
        continue
    if rel.startswith('gate/accepted_research_sources/') and not rel.endswith('/BTwelfthResidueSignature.lean.txt'):
        continue
    if rel in ['ci/publication_input.json', 'ci/publication_readback.json']:
        continue
    raw = p.read_bytes()
    binary = p.suffix in ['.gz', '.zip', '.olean']
    row = dict(path=prefix+'/'+rel, relative_path=rel, local=str(p), bytes=len(raw),
        sha256=hashlib.sha256(raw).hexdigest(), encoding='base64' if binary else 'utf-8',
        git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
    if not binary:
        row['content'] = raw.decode()
    chosen.append(row)
data = dict(repository='taco-jpg/p196-algorithm',
    parent_sha='2f727a5340ef0eb2049d8516d2f43dc1405e0fdf',
    base_tree_sha='1f6842f8637a8dda23a4f74498c07fe4e0612e6c', prefix=prefix,
    message='research: checkpoint held selective twelve-module canonical-residue continuation', files=chosen)
(root/'ci/publication_input.json').write_text(json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n')
print(json.dumps(dict(files=len(chosen), bytes=sum(r['bytes'] for r in chosen),
    input_characters=len((root/'ci/publication_input.json').read_text()),
    root_review_included=any(r['relative_path']=='ci/root_controller_source_review.json' for r in chosen))))
