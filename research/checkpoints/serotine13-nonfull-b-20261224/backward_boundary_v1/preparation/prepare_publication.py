#!/usr/bin/env python3
"""Prepare the reviewed release as an unattached commit, with no ref mutation."""
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent.parent
prefix='research/checkpoints/serotine13-nonfull-b-20261224/backward_boundary_v1'
known=set(json.loads((root/'preparation/known_git_blobs.json').read_bytes()))
known.add('55a41a10de3eb7c0a5b8962bb1e518d7beb5c9ee')
paths=list((root/'gate').rglob('*'))+[root/'packet.tar.gz',root/'README.md']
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
workflow=next(r for r in rows if r['relative_path']=='ci/serotine13-backward-boundary-v1.yml')
workflow_path='.github/workflows/serotine13-backward-boundary-v1.yml'
old_path='.github/workflows/serotine13-sharp-continuation-v2.yml'
retired_path='.github/workflows/serotine13-sharp-continuation-v2.completed51707712817.yml.txt'
payload={'status':'RELEASED_INPUTS_NATIVE_PENDING_NO_REF_MUTATION','repository':'taco-jpg/p196-algorithm',
 'parent_sha':'58dc09eef0881da29d81d0248f91f6e7f6bc77e4','additional_parent_shas':['4251e483207b6e86e6ad2581c58fa0a5c9727c31'],
 'base_tree_sha':'371810b3d6140a0318697bcd060f3f005b177097','prefix':prefix,'new_modules':15,'new_endpoints':35,
 'accepted_dependencies':186,'proof_native_processes':0,'ref_mutations':0,'rows':rows,
 'workflow':dict(workflow,path=workflow_path),
 'retired_workflow':{'old_path':old_path,'new_path':retired_path,'git_blob':'55a41a10de3eb7c0a5b8962bb1e518d7beb5c9ee'}}
out=root/'preparation/publication_input.json';out.write_text(json.dumps(payload,separators=(',',':')))
print(json.dumps({'rows':len(rows),'bytes':out.stat().st_size,'workflow_git_blob':workflow['git_blob'],
 'binary_rows':[{k:r[k] for k in ['relative_path','bytes','sha256','git_blob']} for r in rows if r['encoding']=='base64']}))
