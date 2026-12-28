from pathlib import Path
import ast, hashlib, json, os, stat
root=Path(__file__).resolve().parent
cfg=json.loads((root/'MATERIALIZATION_CONFIG.json').read_text())
assert str(root)==cfg['local']
assert cfg['new_native_processes']==0
assert not (root/'ACTIVATION_CONSUMED.json').exists()
assert not (root/'LEAN_VERIFICATION.json').exists()
def pin_bytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put(p,b):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_bytes()==b,str(p)
    else:
        with p.open('xb') as f:f.write(b)
def serial(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
for x in cfg['expected_copy_rows']:
    p=Path(x['path']);b=p.read_bytes()
    assert pin_bytes(b)=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['file']
    put(root/x['file'],b)
delta=json.loads((root/cfg['input_delta_file']).read_text())
baseline=Path(cfg['baseline_input_path']).read_bytes()
assert pin_bytes(baseline)==delta['baseline']
inputs=json.loads(baseline)
for op in delta['operations']:
    o=inputs
    for k in op['path'][:-1]:o=o[k]
    k=op['path'][-1]
    if op['op']=='append':
        assert isinstance(o,list) and k==len(o)
        o.append(op['after'])
    else:
        assert o[k]==op['before']
        o[k]=op['after']
input_bytes=serial(inputs)
assert pin_bytes(input_bytes)==cfg['expected_input']==delta['current']
put(root/'INPUT_BINDINGS.json',input_bytes)
assert len(inputs['objects'])==68 and len(inputs['runtime_and_standard'])==1476
assert len(inputs['sources'])==2 and len(cfg['original_object_paths'])==68
rows=[]
for x,old in zip(inputs['objects'],cfg['original_object_paths']):
    src=Path(old);dst=Path(x['path']);dst.parent.mkdir(parents=True,exist_ok=True)
    assert pin(src)==x['binding'],old
    assert stat.S_IMODE(src.stat().st_mode)==x['permissions'],old
    if dst.exists():
        assert pin(dst)==x['binding'] and os.path.samefile(src,dst),str(dst)
    else:os.link(src,dst)
    assert pin(dst)==x['binding']
    assert stat.S_IMODE(dst.stat().st_mode)==x['permissions']
    rows.append({'module':x['module'],'original_path':str(src),'path':str(dst),'binding':x['binding'],'permissions':x['permissions'],'same_inode':os.path.samefile(src,dst),'device':dst.stat().st_dev,'inode':dst.stat().st_ino})
for x in inputs['sources'].values():
    p=Path(x['path']);assert pin(p)==x['binding'],str(p)
    os.chmod(p,x['permissions'])
    assert stat.S_IMODE(p.stat().st_mode)==x['permissions']
runtime_bytes=0
for x in inputs['runtime_and_standard']:
    p=Path(x['path'])
    assert pin(p)=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},str(p)
    assert stat.S_IMODE(p.stat().st_mode)==x['permissions'],str(p)
    runtime_bytes+=x['bytes']
runner=(root/'verify_three_stages.py').read_bytes();ast.parse(runner)
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
assert authority['native_enabled'] is False and authority['new_processes_allowed']==0
assert authority['root_review_complete'] is False
assert not (root/'objects'/(cfg['module']+'.olean')).exists()
assert len(list((root/'objects').rglob('*.olean')))==68
report={'schema':1,'status':'PASS_DISABLED_PHYSICAL_MATERIALIZATION','objects':rows,'input_objects':68,'source_files':2,'standard_objects':1471,'runtime_components':5,'runtime_and_standard_count':1476,'runtime_total_bytes':runtime_bytes,'runtime_map_binding':pin_bytes(serial(inputs['runtime_and_standard'])),'all68_same_inode':all(x['same_inode'] for x in rows),'all68_object_hashes_and_modes_exact':True,'runtime1476_hashes_and_modes_exact':True,'source_bindings':inputs['sources'],'input_bindings':pin(root/'INPUT_BINDINGS.json'),'runner':pin_bytes(runner),'python_ast_passed':True,'authority_disabled':True,'new_native_processes':0,'new_object':None,'canonical_pool_admission':False}
put(root/'PHYSICAL_INPUT_READBACK.json',serial(report))
print(json.dumps({'status':report['status'],'objects':68,'runtime':1476,'sources':2,'all_hardlinks':True,'new_native_processes':0,'report':pin(root/'PHYSICAL_INPUT_READBACK.json')}),flush=True)
