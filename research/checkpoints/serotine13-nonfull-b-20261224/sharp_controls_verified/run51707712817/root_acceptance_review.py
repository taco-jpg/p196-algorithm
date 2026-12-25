from pathlib import Path
import ast,hashlib,json,re,zipfile
p=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
norm=lambda t:re.sub(r'\s+','',t)
prior=ast.parse((p.parent/'p196_original_membership_repairs_review_v1/root_review.py').read_text())
conv=next(n for n in prior.body if isinstance(n,ast.FunctionDef) and n.name=='universal_type')
exec(compile(ast.Module(body=[conv],type_ignores=[]),'<reviewed-type-normalization>','exec'))
def clean(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s[i:i+2]=='/-':depth+=1;i+=2;continue
        if depth and s[i:i+2]=='-/':depth-=1;i+=2;continue
        if depth:i+=1;continue
        if s[i:i+2]=='--':
            end=s.find('\n',i);i=len(s) if end<0 else end;continue
        out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)
a=p/'artifact17818100721.zip'
assert a.stat().st_size==10345167
assert sha(a.read_bytes())=='614641354e77ff0db202984a6ba78fc2ac95c4e2f58bba3a875b6745c8beb1ac'
ex=json.loads((p/'extraction_receipt.json').read_text());count=0;accepted=[]
z=zipfile.ZipFile(a)
assert len(z.namelist())==len(set(z.namelist()))==len(ex['members'])==702
for item in ex['members']:
    b=z.read(item['path']);assert len(b)==item['bytes'] and sha(b)==item['sha256']
    if item['extracted']:
        assert b==(p/'evidence'/item['path']).read_bytes();count+=1
raw=z.read('receipt.json');r=json.loads(raw);pins=json.loads(z.read('pins.json'))
assert sha(raw)=='656b668d51b3d89d96ed2057cd24b66829bd7f3281a73c9c9de55a52d963a0c5'
assert r['workflow_commit']=='566eb2ce67ea13abf7ea44ae3e85b4ab123c75ad'
assert str(r['workflow_run'])=='51707712817' and str(r['workflow_attempt'])=='1'
assert r['all_requested_module_gates_passed'] is True
assert r['status']=='SHARP_REMAINING_WIDTH_CONTROL_GATES_PASSED'
assert sha(z.read('pins.json'))==r['pins_sha256']=='4e79b100b4b809bed4a65899e4446b53fb18422202bcbd89c84da4e49fa385ad'
assert r['runner_sha256']=='15e31a272b91867be3cab838e41dd32145d4ef05cb99e035784da98f03fcaf63'
assert r['exact_transitive_dependency_count']==184
assert len(pins['modules'])==len(r['modules'])==11
assert sum(len(x['audited_endpoints']) for x in pins['modules'])==48
assert r['native_processes_started']==len(r['steps'])==33
assert [s['exit'] for s in r['steps']]==[0]*33
assert r['runtime_reuse']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert r['runtime_reuse']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
for key in ['dependency_proof_compilations','dependency_replays','accepted_research_native_stages_repeated','accepted_phase_native_stages_repeated','accepted_sharp_guard_native_stages_repeated','accepted_fourteenth_prefix_native_stages_repeated','accepted_from100_native_stages_repeated']:
    assert r[key]==0
for i,st in enumerate(r['steps']):
    phase=['compile','replay','imported_audit'][i%3];module=pins['modules'][i//3]['module']
    assert st['label']==f'{i//3:02d}_{module}_{phase}' and not st['wall_timeout']
    assert st['status']=='PASSED' and st['pid']>0
    assert st['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
    assert all(st['environment'][k]=='1' for k in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE'])
    assert sha(z.read('logs/'+st['label']+'.log'))==st['log_sha256']
    if phase=='replay':
        assert len(st['command'])==2 and Path(st['command'][0]).name=='lean4checker' and st['command'][1]==module
        assert st['cwd']==st['environment']['LEAN_PATH']
    else:
        assert '-j1' in st['command'] and '-DwarningAsError=true' in st['command']
        assert ('-o' in st['command'])==(phase=='compile')
for i,state in enumerate(r['modules']):
    pin=pins['modules'][i]
    sb=z.read('frozen_packet/'+pin['source_file']);ab=z.read('frozen_packet/'+pin['audit_file'])
    ob=z.read('candidate_objects/'+pin['module'].replace('.','/')+'.olean')
    assert state['module']==pin['module'] and state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    assert state['same_object']
    assert sha(ob)==state['object_sha256_before_replay']==state['object_sha256_after_replay']==state['object_sha256_after_audit']
    assert sha(sb)==state['source_sha256']==pin['source_sha256'] and sha(ab)==pin['audit_sha256']
    assert len(sb)==pin['source_bytes'] and len(ab)==pin['audit_bytes']
    src,aud=clean(sb.decode()),clean(ab.decode())
    th=re.findall(r'^theorem\s+(\w+)\s*([\s\S]*?)\s*:=',src,re.M)
    examples=re.findall(r'^example\b\s*([\s\S]*?)\s*:=',aud,re.M)
    assert len(th)==len(examples)==len(pin['audited_endpoints']),pin['module']
    for (name,t),u in zip(th,examples):
        if norm(t)!=norm(u):
            assert i in {0,1,2} and norm(universal_type(t))==norm(u),(pin['module'],name)
    names=[pin['namespace']+'.'+n for n,_ in th]
    assert names==pin['audited_endpoints']
    assert re.findall(r'^#print axioms (\S+)\s*$',aud,re.M)==names
    log=z.read('logs/'+r['steps'][3*i+2]['label']+'.log').decode()
    pat=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not pat.sub('',log).strip()
    ax={m[1]:[q.strip() for q in (m[2] or '').split(',') if q.strip()] for m in pat.finditer(log)}
    assert ax==state['axioms'] and set(ax)==set(names)
    assert all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in ax.values())
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',src)
    accepted.append({'module':pin['module'],'source_sha256':sha(sb),'object_sha256':sha(ob),'object_bytes':len(ob),'audit_sha256':sha(ab),'full_endpoints':len(names),'axioms':ax,'original_stages':r['steps'][3*i:3*i+3]})
assert sum(x['full_endpoints'] for x in accepted)==48
prior=r['prior_sharp_failure']
assert prior['original_accepted_modules']==1 and prior['original_accepted_endpoints']==2
assert prior['original_native_processes']==4 and prior['accepted_native_stages_repeated']==0
old=z.read('frozen_packet/prior_sharp_failure/logs/01_P196Research13.BOriginalTime113_compile.log')
assert sha(old)=='627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120'
assert old.decode().count('error:')==3
assert count==312
z.close()
out={'status':'ELEVEN_MODULE_FORTYEIGHT_ENDPOINT_ACCEPTANCE_CONFIRMED','run':51707712817,'source_commit':r['workflow_commit'],'original_artifact':17818100721,'zip_sha256':sha(a.read_bytes()),'receipt_sha256':sha(raw),'members_rehashed':702,'extracted_compared':count,'accepted_modules':accepted,'accepted_endpoints':48,'passed_native_stages':33,'new_native_processes':0,'prior_accepted_From100_stages_repeated':0,'original_Time113_failure_retained':True,'P196_verdict':'UNRESOLVED'}
f=p/'root_acceptance_review.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'native':0}))
