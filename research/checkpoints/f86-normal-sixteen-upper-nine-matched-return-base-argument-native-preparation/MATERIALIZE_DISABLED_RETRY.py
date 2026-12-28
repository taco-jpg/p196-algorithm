from pathlib import Path
import ast, hashlib, json, os, stat, time
root=Path(__file__).resolve().parent
config=json.loads((root/'PREPARATION_CONFIG.json').read_text())
delta=json.loads((root/'EXACT_INPUT_DELTA.json').read_text())
baseline=Path(config['baseline'])
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():assert path.read_bytes()==data,str(path)
    else:
        with path.open('xb') as f:f.write(data)
old=(baseline/'INPUT_BINDINGS.json').read_bytes()
assert pin(baseline/'INPUT_BINDINGS.json')==delta['baseline']
data=json.loads(old)
for op in delta['operations']:
    target=data
    for key in op['path'][:-1]:target=target[key]
    key=op['path'][-1];assert target[key]==op['before'],op['path'];target[key]=op['after']
body=(json.dumps(data,indent=2,ensure_ascii=False)+'\n').encode()
put(root/'INPUT_BINDINGS.json',body)
assert pin(root/'INPUT_BINDINGS.json')==delta['current']
put(root/'reference/BASELINE_INPUT_BINDINGS.json',old)
assert len(data['objects'])==67 and len(data['runtime_and_standard'])==1476
assert json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())['native_enabled'] is False
assert not (root/'ACTIVATION_CONSUMED.json').exists()
assert not (root/'LEAN_VERIFICATION.json').exists()
assert not (root/'objects'/('NormalSixteenUpperNineMatchedReturn.olean')).exists()
links=[]
old_data=json.loads(old)
for before,after in zip(old_data['objects'],data['objects']):
    src=Path(before['path']);dst=Path(after['path'])
    assert stat.S_ISREG(src.lstat().st_mode) and pin(src)==before['binding']
    assert before['binding']==after['binding'] and before['permissions']==after['permissions']
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists():os.link(src,dst,follow_symlinks=False)
    assert stat.S_ISREG(dst.lstat().st_mode)
    assert (src.stat().st_dev,src.stat().st_ino)==(dst.stat().st_dev,dst.stat().st_ino)
    assert pin(dst)==after['binding'] and stat.S_IMODE(dst.stat().st_mode)==after['permissions']
    links.append({'module':after['module'],'source':str(src),'path':str(dst),'binding':after['binding'],'permissions':after['permissions'],'same_inode':True})
sources=[]
source_packet=Path(config['source_packet'])
for role,name in [('source','source/NormalSixteenUpperNineMatchedReturn.lean'),('audit','audit/NormalSixteenUpperNineMatchedReturnAudit.lean')]:
    src=source_packet/name;row=data['sources'][role];dst=Path(row['path'])
    assert pin(src)==row['binding']
    put(dst,src.read_bytes())
    os.chmod(dst,0o444)
    assert pin(dst)==row['binding'] and stat.S_IMODE(dst.stat().st_mode)==row['permissions']
    sources.append({'role':role,**row,'exact':True})
runtime_counts={'standard':0,'runtime':0}
for row in data['runtime_and_standard']:
    p=Path(row['path'])
    assert stat.S_ISREG(p.lstat().st_mode) and pin(p)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert stat.S_IMODE(p.stat().st_mode)==row['permissions']
    runtime_counts['standard' if row['kind']=='standard' else 'runtime']+=1
assert runtime_counts=={'standard':1471,'runtime':5}
ast.parse((root/'verify_three_stages.py').read_text(),filename='verify_three_stages.py')
record={'schema':1,'status':'PASS_DISABLED_PHYSICAL_MATERIALIZATION','input_bindings':pin(root/'INPUT_BINDINGS.json'),
 'runner':pin(root/'verify_three_stages.py'),'objects':links,'source_files':sources,'runtime_counts':runtime_counts,
 'all1476_current_runtime_pins_checked':True,'runtime_rows_unchanged':data['runtime_and_standard']==old_data['runtime_and_standard'],
 'stage_engine_executed':False,'python_ast_pass':True,'native_processes_started':0,'new_object':None,
 'current_retry_seconds':'0','retained_previous_compile_seconds':'16.867842739','parent_seconds_separate':'46.888642463',
 'whole5145_runtime_equivalence_claimed':False,'authority_disabled':True,'checked_unix_ns':time.time_ns()}
put(root/'PHYSICAL_INPUT_READBACK.json',(json.dumps(record,indent=2,ensure_ascii=False)+'\n').encode())
print(json.dumps({'status':record['status'],'objects':len(links),'runtime':runtime_counts,'native_processes_started':0}))
