import ast,hashlib,json,os,pathlib,stat
root=pathlib.Path(__file__).resolve().parent
cfg=json.loads((root/'MATERIALIZATION_CONFIG.json').read_text())
assert str(root)==cfg['local'] and cfg['no_native_execution'] is True
def fp(path):
 p=pathlib.Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def fresh(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==b,str(path)
 else:
  with path.open('xb') as f:f.write(b)
assert fp(cfg['baseline_input_path'])==cfg['baseline_input_binding']
old=pathlib.Path(cfg['baseline_input_path']).read_text()
current=old
for op in cfg['input_operations']:
 assert current.count(op['before'])==op['count'],op['name']
 current=current.replace(op['before'],op['after'])
fresh(root/'INPUT_BINDINGS.json',current.encode())
assert fp(root/'INPUT_BINDINGS.json')==cfg['current_input_binding']
inputs=json.loads(current)
old_inputs=json.loads(old)
assert len(inputs['objects'])==68 and inputs['runtime_and_standard']==old_inputs['runtime_and_standard']
assert len(inputs['runtime_and_standard'])==1476
objects=[]
for x,y in zip(inputs['objects'],old_inputs['objects']):
 source=pathlib.Path(y['path']);target=pathlib.Path(x['path'])
 assert fp(source)==x['binding']==y['binding']
 assert stat.S_IMODE(source.stat().st_mode)==x['permissions']==y['permissions']
 target.parent.mkdir(parents=True,exist_ok=True)
 if not target.exists():os.link(source,target)
 ss=source.stat();ts=target.stat()
 assert (ss.st_dev,ss.st_ino)==(ts.st_dev,ts.st_ino)
 assert stat.S_IMODE(ts.st_mode)==x['permissions']
 objects.append({'module':x['module'],'source':str(source),'path':str(target),'binding':x['binding'],'permissions':x['permissions'],'same_device_and_inode':True})
for x in cfg['source_copies']:
 assert fp(x['from'])==x['binding']
 path=root/x['to'];fresh(path,pathlib.Path(x['from']).read_bytes());os.chmod(path,0o444)
 assert fp(path)==x['binding'] and stat.S_IMODE(path.stat().st_mode)==0o444
assert fp(root/'verify_three_stages.py')==cfg['runner_binding']
ast.parse((root/'verify_three_stages.py').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
assert authority['native_enabled'] is False and authority['new_processes_allowed']==0
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert not (root/'objects'/('NormalSixteenMatchedReturnPositiveNext.olean')).exists()
report={'schema':1,'status':'PASS_DISABLED_RETRY_MATERIALIZATION','input_objects':68,'objects':objects,'same68_hardlinked_bytes_and_modes':True,'whole1476_runtime_map_unchanged':True,'runtime_files_rehashed_during_this_materialization':False,'runtime_last_exact_postcheck':'ec721764deef450e1aee87df173b047be797e510','source_files':2,'source_bindings':inputs['sources'],'runner_ast_parse_only':True,'runner':fp(root/'verify_three_stages.py'),'input_bindings':fp(root/'INPUT_BINDINGS.json'),'authority_disabled':True,'new_native_processes':0,'new_object':None,'prior_component_charge_seconds':'24.043558645','separate_parent_total_seconds':'101.344612126'}
fresh(root/'PHYSICAL_INPUT_READBACK.json',(json.dumps(report,indent=2)+'\n').encode())
print(json.dumps({'status':report['status'],'input_objects':68,'source_files':2,'new_native_processes':0,'report':fp(root/'PHYSICAL_INPUT_READBACK.json')}))
