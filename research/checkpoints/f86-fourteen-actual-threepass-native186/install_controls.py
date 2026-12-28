from pathlib import Path
import ast,hashlib,json,os
base=Path('/workspace/scratch/root516-actual-ram-controls186')
spec=json.loads((base/'ACTIVATION_SPEC.json').read_text());root=Path(spec['target'])
def pin(p):
 b=Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert not (root/'objects/SeventeenOneU26OneFourteenMatchedReturn.olean').exists()
assert not (root/'NATIVE_STDOUT_186.txt').exists() and not (root/'NATIVE_STDERR_186.txt').exists()
for name,b in spec['before'].items():assert pin(root/name)==b,name
tree=ast.parse(spec['files']['verify_three_stages.py'])
loops=[x for x in tree.body if isinstance(x,ast.For) and isinstance(x.target,ast.Tuple) and all(isinstance(v,ast.Name) for v in x.target.elts) and [v.id for v in x.target.elts]==['field','name']]
assert len(loops)==1
pairs=ast.literal_eval(loops[0].iter)
unchanged=[(k,n) for k,n in pairs if n not in spec['files']]
for field,name in unchanged:assert pin(root/name)==spec['publication'][field],name
assert pin(root/'RUNTIME_HOSTING.json')==spec['publication']['runtime_hosting']
backup=base/'PREVIOUS_CONTROLS';backup.mkdir(exist_ok=False)
for name in spec['files']:(backup/name).write_bytes((root/name).read_bytes())
for name,body in spec['files'].items():
 p=root/name;q=root/(name+'.installing186');q.write_text(body);os.chmod(q,0o644);q.replace(p)
for name,b in spec['after'].items():assert pin(root/name)==b,name
for field,name in pairs:assert pin(root/name)==spec['publication'][field],name
report={'schema':186,'status':'PASS_EXACT_CONTROL_INSTALL','grant':spec['grant'],'readback':spec['readback'],'changed_files':spec['after'],'frozen_publication_bindings':len(pairs)+1,'native_runs':0,'previous_failure_outputs_preserved':True,'runtime_cache_changes':0,'source_or_project_object_changes':0,'P196':'UNDECIDED'}
(base/'ACTIVATION_INSTALL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'changed_files':len(spec['after']),'frozen_bindings':len(pairs)+1,'native_runs':0}))
