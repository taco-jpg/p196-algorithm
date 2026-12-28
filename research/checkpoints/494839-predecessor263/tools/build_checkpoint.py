from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'publication'
def js(v): return json.dumps(v,indent=2)+'\n'
def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
files=json.loads((OUT/'FILES.json').read_text())
ctx=json.loads((OUT/'REFERENCES14.json').read_text())
priorfiles=json.loads((ROOT.parent/'checkpoint262/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (261,260,259,258,257,256,255,254,253,252,251,250,249,248):
    ff=json.loads((ROOT.parent/f'checkpoint{old}/publication/FINAL_FILES.json').read_text())
    ctx['prior_artifacts'].append(json.loads(ff['ARTIFACTS.json']['text']))
known={}
for prior in ctx['prior_artifacts']:
    for n,p in prior['files'].items(): known.setdefault(p['git_blob'],{'checkpoint':prior['checkpoint'],'path':n,'pin':p})
    for a in prior['aliases']: known.setdefault(a['pin']['git_blob'],{'checkpoint':a['checkpoint'],'path':a['path'],'pin':a['pin']})
aliases=[];packages=[]
def add(path,text): files[path]=dict(pin(text),text=text)
def attach(path,p):
    p={k:p[k] for k in ('git_blob','bytes','sha256')}
    if p['git_blob'] in known:
        old=known[p['git_blob']];assert all(old['pin'][k]==p[k] for k in p)
        aliases.append({'requested_path':path,**old})
    else:
        files[path]=p;known[p['git_blob']]={'checkpoint':263,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':263,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else ('UNINVOKED_HELD_CONTRACT_COUNTEREXAMPLE; see CURRENT_RESEARCH.json' if name=='phase17_triple_held_source' else 'SOURCE_ONLY; Runtime owns changed-source first invocation')})
add('history/CP262_PUBLICATION.json',(ROOT.parent/'checkpoint262/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for name,r in ctx.get('native_refs',{}).items():
    assert pin(r['text'])['git_blob']==r['sha']
    add('runtime_evidence/'+name+'.json',r['text'])
for p in sorted((ROOT/'research').iterdir()):
    if p.is_file() and p.name not in ('phase9_fourth10_moving_result.json',): add('research/'+p.name,p.read_text())
for name in ['make_fourth10_sources.py','split_fourth10_cases.py','make_thirteen_nine_actual.py','run_split_fourth10_once.py','FOURTH10_SPLIT_PINS.json','FOURTH10_JOBS.json']:
    add('research/'+name,(ROOT/name).read_text())
add('root/native/FOURTH10_CONTROLLER.json',(ROOT/'native/FOURTH10_CONTROLLER.json').read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals held; Productg115:370 INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness credit.'
state.update(json.loads((ROOT/'CURRENT_RESEARCH.json').read_text()))
add('CURRENT_RESEARCH.json',(ROOT/'CURRENT_RESEARCH.json').read_text())
state['cross_base_missing']='Early source-base class to SAME-base Q76 class remains missing; late-to-nextBase alone does not yield a cycle.'
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']:add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':263,'directory':'research/checkpoints/494839-predecessor263','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']:add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':263,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
