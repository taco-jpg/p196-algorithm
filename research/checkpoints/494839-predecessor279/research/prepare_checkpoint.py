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
    if d.name=='low_two_six_projection_first': continue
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
for name in ['make_five_row_controls.py','prepare_checkpoint.py','RESEARCH.md']:
    p=ROOT/name
    if p.exists(): add(name if name=='RESEARCH.md' else 'research/'+name,p.read_bytes())
prior=json.loads((ROOT.parent/'checkpoint278/publication/ARTIFACTS.json').read_text())
prior_by_sha={v['git_blob']:(k,v) for k,v in prior['files'].items()}
reused=[]
for p in sorted((ROOT/'research').rglob('*')):
    if not p.is_file(): continue
    if p.name=='phase17_high_sixth_result.json': continue
    key='research/'+p.relative_to(ROOT/'research').as_posix();b=p.read_bytes();v=pin(b)
    if v['git_blob'] in prior_by_sha:
        oldpath,oldpin=prior_by_sha[v['git_blob']];assert oldpin==v
        reused.append({'requested_path':key,'checkpoint':278,'path':oldpath,'pin':v})
    else: add(key,b)
add('REUSED_RESEARCH.json',json.dumps(reused,indent=2)+'\n')
state={'checkpoint':279,'parent_commit':'597e50a5c731659ca5fc86ec7659e4a4619409a8','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'workspace':'ONLINE_RECOVERED','root_native_active':False,'reused_research':reused,'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 Construction/cap contradiction','Early source-base to SAME-baseQ76 bridge']}
accepted_sources={x['source']['git_blob'] for x in accepted}
state['pending_sources']=[{'path':k,'source':{x:v[x] for x in ('git_blob','bytes','sha256')},'status':'SOURCE_ONLY_NOT_ACCEPTED'} for k,v in files.items() if k.startswith('root/source/') and v['git_blob'] not in accepted_sources]
add('STATE.json',json.dumps(state,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'modules':len(accepted),'audits':state['clean_root_audits'],'attempts':len(attempts)}))
