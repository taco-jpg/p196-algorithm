from pathlib import Path
import json, hashlib, re
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'publication'
OUT.mkdir(exist_ok=True)
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
files={}
def add(path,b):
    if isinstance(b,str): b=b.encode()
    files[path]={**pin(b),'text':b.decode()}
for p in sorted((ROOT/'source').rglob('*.lean')):
    add('root/source/'+p.relative_to(ROOT/'source').as_posix(),p.read_bytes())
dirs=[]
dirs.extend(d for d in sorted((ROOT/'native').iterdir()) if d.is_dir())
attempts=[];accepted=[]
for d in dirs:
    q=d/'RECEIPT.json'
    if not q.exists(): continue
    r=json.loads(q.read_text())
    src=(d/'SOURCE.lean.txt').read_bytes()
    assert pin(src)['git_blob']==r['source_git_blob']
    records={}
    for name in ('SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt'):
        p=d/name
        if p.exists():
            add('root/native/'+d.name+'/'+name,p.read_bytes())
            records[name]=pin(p.read_bytes())
    stdout=(d/'STDOUT.txt').read_text() if (d/'STDOUT.txt').exists() else ''
    audits=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",stdout,re.M))
    e={'module':r['module'],'source':pin(src),'native':r,'records':records,'clean_audits':0}
    if r['status']=='PASS':
        assert r['exit_code']==0
        assert all(s not in stdout for s in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','Lean.trustEval'])
        obj=Path(r['object']).read_bytes()
        assert len(obj)==r['object_bytes'] and hashlib.sha256(obj).hexdigest()==r['object_sha256']
        e.update(status='LEAN_VERIFIED',clean_audits=audits,object_verified_locally=True)
        accepted.append(e)
        add('root/source/'+r['module'].replace('.','/')+'.lean',src)
    else:
        e['status']='INVOKED_OUTCOME_PENDING' if r['status']=='RUNNING' else 'REJECTED_ORIGINAL_RETAINED'
    attempts.append(e)
for name in ['make_zero_five_actual.py','make_phase25_actual.py','INTERIM_ACCEPTANCE.json','prepare_checkpoint.py']:
    p=ROOT/name
    if p.exists(): add('research/'+name,p.read_bytes())
for p in sorted((ROOT/'research').rglob('*')):
    if p.is_file(): add('research/'+p.relative_to(ROOT/'research').as_posix(),p.read_bytes())
state={'checkpoint':267,'parent_commit':'993db0e736abca4ff548398e0cbdc90679d543b5','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'workspace':'ONLINE_RECOVERED','root_native_active':False,'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 Construction/cap contradiction','Early source-base to SAME-baseQ76 bridge']}
add('STATE.json',json.dumps(state,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'modules':len(accepted),'audits':state['clean_root_audits'],'attempts':len(attempts)}))

