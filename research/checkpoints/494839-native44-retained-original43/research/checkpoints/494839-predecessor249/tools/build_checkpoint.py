from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'publication'
def js(v): return json.dumps(v,indent=2)+'\n'
def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
files=json.loads((OUT/'FILES.json').read_text())
ctx=json.loads((OUT/'REFERENCES.json').read_text())
extra=json.loads((OUT/'SEVEN_RESTRICTED.json').read_text())
ctx['refs'][extra['name']]=extra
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
        files[path]=p;known[p['git_blob']]={'checkpoint':249,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':249,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP248_PUBLICATION.json',ctx['publication248']['text'])
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for name in ['phase5_three_scalar_diagnostic.py','PHASE5_THREE_SCALAR_DIAGNOSTIC.json','phase11_tail_diagnostic.py','PHASE11_TAIL_DIAGNOSTIC.json','make_eight_actual.py']:
    add('research/'+name,(ROOT/name).read_text())
add('research/reference/Spec.lean.txt',(ROOT.parent.parent/'semantic_pending/six_eleven_fifth/packet/reference/Spec.lean.txt').read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain on hold. Productg115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness claim.'
state['ownership']={'Root':'Phase5 d>=2 and phase11-to19 consequences; next generic phase10[11,9,u] exclusion.','Frontier':'d1 and actual x3/y13 attachment, retaining Strong repair76aa.','Semantic':'x7 fourth2/4 composition and deeper next-sixth16 obstruction.','Runtime':'First native runs and copy-only custody.'}
state['other_native_status']={'phase11':'173c290/55b4f6 accepted seven audits, restored; author index preserves earlier source-only status.','strong_x3':'Original458d failed five redundant-tactic diagnostics; Actuale6f uninvoked. Current76aa preserves all13 public types; native pending.','return_seven':'Currentc4e0 accepted three audits; earlyf1eb accepted eleven. Actual leaves are Runtime-owned.','phase5_d1':'Source8264 native pending at this freeze.','root248_custody':'92b11 locally sealed; remote publication pending at freeze.'}
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('research/ResearchObligations.lean.txt',(ROOT/'ResearchObligations.lean.txt').read_text())
add('POINTER.json',js({'checkpoint':249,'directory':'research/checkpoints/494839-predecessor249','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':249,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
