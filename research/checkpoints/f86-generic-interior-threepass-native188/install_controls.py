from pathlib import Path
import ast,hashlib,json,os,time
base=Path('/workspace/scratch/root516-generic-interior-controls188')
spec=json.loads((base/'ACTIVATION_SPEC.json').read_text());root=Path(spec['target'])
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert not (root/'objects/EightSeventeenFourteenInterior.olean').exists()
for name,b in spec['before'].items():
 if b is None:assert not (root/name).exists(),name
 else:assert pin(root/name)==b,name
tree=ast.parse(spec['files']['verify_three_stages.py'])
loops=[x for x in tree.body if isinstance(x,ast.For) and isinstance(x.target,ast.Tuple) and all(isinstance(v,ast.Name) for v in x.target.elts) and [v.id for v in x.target.elts]==['field','name']]
loops=[x for x in loops if isinstance(x.iter,ast.List) and x.iter.elts and tuple(ast.literal_eval(x.iter.elts[0]))==('runner','verify_three_stages.py')]
assert len(loops)==1
pairs=ast.literal_eval(loops[0].iter)
publication={'schema':188,'status':'PASS_COMPLETE_PRELAUNCH_READBACK','approved_preparation_commit':spec['approved_preparation_commit'],'approved_preparation_readback':spec['approved_preparation_readback'],'commit':spec['grant'],'readback':spec['readback']}
for field,name in pairs:
 if name in spec['after']:publication[field]=spec['after'][name]
 else:
  got=pin(root/name);prior=spec['parent_files'][name]
  assert got['bytes']==prior['bytes'] and got['git_blob_sha1']==prior['git_blob_sha1'] and got['mode']==prior['mode'],name
  publication[field]=got
authority=json.loads(spec['files']['PRELAUNCH_AUTHORITY.json'])
assert authority['native_enabled'] and authority['task']['expiresAt']>time.time_ns()//1000000+400000
backup=base/'PREVIOUS_CONTROLS';backup.mkdir(exist_ok=False)
for name,b in spec['before'].items():
 if b is not None:
  q=backup/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes((root/name).read_bytes())
for name,body in spec['files'].items():
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);q=p.with_name(p.name+'.installing188');q.write_text(body);os.chmod(q,0o644);q.replace(p)
(root/'PRELAUNCH_PUBLICATION.json').write_text(json.dumps(publication,indent=2)+'\n')
for name,b in spec['after'].items():assert pin(root/name)==b,name
for field,name in pairs:assert pin(root/name)==publication[field],name
record={'schema':188,'status':'PASS_CURRENT_CONTROL_INSTALL','files':spec['after'],'publication_bindings':len(pairs),'native_runs':0,'source_changes':0,'accepted_parent_repeats':0,'grant':spec['grant'],'readback':spec['readback']}
(base/'ACTIVATION_INSTALL_REVIEW.json').write_text(json.dumps(record,indent=2)+'\n')
(base/'PRELAUNCH_PUBLICATION.json').write_bytes((root/'PRELAUNCH_PUBLICATION.json').read_bytes())
print(json.dumps({'status':record['status'],'files':len(spec['after'])+1,'bindings':len(pairs),'native_runs':0}))
