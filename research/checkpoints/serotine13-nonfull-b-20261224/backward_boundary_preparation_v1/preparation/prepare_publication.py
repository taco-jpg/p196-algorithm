#!/usr/bin/env python3
"""Prepare an unattached held-source checkpoint; no branch or workflow mutation."""
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent.parent
prefix='research/checkpoints/serotine13-nonfull-b-20261224/backward_boundary_preparation_v1'
known=set(json.loads((root/'preparation/known_git_blobs.json').read_bytes()))
paths=list((root/'gate').rglob('*'))
paths += [root/'packet.tar.gz']
paths += [p for p in (root/'ci').rglob('*') if p.is_file() and 'frozen_packet' not in p.relative_to(root/'ci').parts and p.name!='pins.json']
paths += [p for p in (root/'preparation').iterdir() if p.is_file() and p.name not in ['publication_input.json','publication_readback.json']]
rows=[]
for p in sorted(set(paths)):
 if not p.is_file():continue
 assert not p.is_symlink()
 raw=p.read_bytes();relative=str(p.relative_to(root));git=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 row={'path':prefix+'/'+relative,'relative_path':relative,'local':str(p),'bytes':len(raw),
      'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':git}
 if git in known:row['encoding']='existing_git_blob'
 elif p.suffix=='.gz':row['encoding']='base64'
 else:row['encoding']='utf-8';row['content']=raw.decode('utf-8')
 rows.append(row)
assert len({r['path'] for r in rows})==len(rows)
payload={'status':'HELD_PACKET_REVIEW_PENDING_NO_NATIVE','repository':'taco-jpg/p196-algorithm',
 'parent_sha':'515b3b0ffa74a912323e0f0602bb33f8b1663b95','additional_parent_shas':['8adf06dee1af220543029109b9c91e5cac19cdb0'],
 'base_tree_sha':'ebe6a28823cb8965342f946eb024b2f756f8d9bc','prefix':prefix,'new_modules':15,'new_endpoints':35,
 'accepted_dependencies':186,'proof_native_processes':0,'ref_mutations':0,'rows':rows}
out=root/'preparation/publication_input.json';out.write_text(json.dumps(payload,separators=(',',':')))
print(json.dumps({'rows':len(rows),'bytes':out.stat().st_size,'binary_rows':[{k:r[k] for k in ['relative_path','bytes','sha256','git_blob']} for r in rows if r['encoding']=='base64']}))
