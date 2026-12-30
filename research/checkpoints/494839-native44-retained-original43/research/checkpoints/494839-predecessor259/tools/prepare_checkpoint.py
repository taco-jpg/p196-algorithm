from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'publication'
OUT.mkdir(exist_ok=True)

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes':len(b), 'sha256':hashlib.sha256(b).hexdigest()}

files = {}
def add(path, data):
    if isinstance(data, str): data=data.encode()
    files[path] = dict(pin(data), text=data.decode())

for p in sorted((ROOT/'source').rglob('*.lean')):
    add('root/source/'+p.relative_to(ROOT/'source').as_posix(), p.read_bytes())

modules=[]
attempts=[]
native_dirs=sorted((ROOT/'native').iterdir())+[ROOT.parent/'checkpoint258/native/nine_thirteen_actual_first']
for d in native_dirs:
    if not d.is_dir(): continue
    r=json.loads((d/'RECEIPT.json').read_text())
    assert r['status'] in ('PASS','FAIL','FAIL_OR_TIMEOUT','RUNNING'), (d,r['status'])
    src=(d/'SOURCE.lean.txt').read_bytes()
    source_path='root/source/'+r['module'].replace('.','/')+'.lean'
    if r['status'] in ('PASS','RUNNING') or source_path not in files: add(source_path,src)
    assert pin(src)['git_blob']==r['source_git_blob']
    records={}
    for name in ('RECEIPT.json','STDOUT.txt','STDERR.txt','SOURCE.lean.txt'):
        q=d/name
        if not q.exists(): continue
        add('root/native/'+d.name+'/'+name,q.read_bytes())
        records[name]=pin(q.read_bytes())
    stdout=(d/'STDOUT.txt').read_text() if (d/'STDOUT.txt').exists() else ''
    audits=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",stdout,re.M))
    entry={'module':r['module'],'source':pin(src),'native':r,'records':records,'clean_audits':audits}
    if r['status']=='PASS':
        assert 'sorryAx' not in stdout
        assert r['exit_code']==0
        obj=Path(r['object']).read_bytes()
        assert hashlib.sha256(obj).hexdigest()==r['object_sha256']
        entry['status']='LEAN_VERIFIED'
        modules.append(entry)
    elif r['status']=='RUNNING':
        entry['status']='INVOKED_OUTCOME_PENDING'
    else:
        add('history/'+d.name+'/SOURCE.lean.txt',src)
        entry['status']='REJECTED_ORIGINAL_RETAINED'
    attempts.append(entry)

accepted_names={x['module'].split('.')[-1] for x in modules}
pending=[]
for name in list(files):
    if name.startswith('root/source/') and name.endswith('.lean') and Path(name).stem not in accepted_names:
        new='research/pending/'+name[len('root/source/'):]
        pending.append({'module':Path(name).stem,'path':new,'source':{k:files[name][k] for k in ('git_blob','bytes','sha256')},'status':next((a['status'] for a in attempts if a['module'].split('.')[-1]==Path(name).stem and a['source']['git_blob']==files[name]['git_blob']),'NOT_INVOKED')})
        files[new]=files.pop(name)
state={'checkpoint':259,'parent_commit':'101b1e2c394079671e94d61adb5c21a4ca95ccba','status':'P196_UNRESOLVED','root_modules':modules,'pending_modules':pending,'native_attempts':attempts,'clean_root_audits':sum(x['clean_audits'] for x in modules),'pending_object_custody':'Runtime copy-only seals; accepted sources are not recompiled.','unresolved':['Ordinary196 entry','OriginalN12','Complete W20 Construction/cap contradiction'],'runtime_recovery':'CP259 continues CP258, including the once-invoked final phase9 ThirteenActual receipt from CP258. Exact native receipts and source revisions are retained; no accepted native original was repeated.'}
add('STATE.json',json.dumps(state,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files,indent=2)+'\n')
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'modules':len(modules),'clean_audits':state['clean_root_audits'],'attempts':len(attempts)}))
