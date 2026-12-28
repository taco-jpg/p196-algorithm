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
priorfiles=json.loads((ROOT.parent/'checkpoint253/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (252,251,250,249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':254,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':254,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP253_PUBLICATION.json',(ROOT.parent/'checkpoint253/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for generator in ['make_middle_actual.py','make_nine_tail_actual.py']: add('research/'+generator,(ROOT/generator).read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain on hold. Productg115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness claim.'
state['ownership']={'Root':'Shared phase5 fourth9 tail and composition with eventual accepted phase11 future profile.','Frontier':'Early actual return0/1/2, middle composition, and phase11 third alternatives through17.','Semantic':'Actual return5/6 upstream profiles; reuse Root shared generic providers.','Runtime':'First native agent proofs and copy-only custody.'}
state['other_native_status']={'x3_complete':'251c accepted; AUTH7dd2295ae4e74090a8c994af0fc3893261418440 closes116/0; Root restore7c748b4209c8f089b4403e8928475e0c213a9806.','low_nine_trap':'9b84 firstPASS1.121908s/1; AUTHb6b7f9b3d95ec97f1c9ea99a6624a0d4dc943c0d.','zero_nine_trap':'65c814 firstPASS3.727403s/1; AUTHbaefc630ef19d564a08a9667f316fcdb94ecf9ad62/0; Root restorec20995bce46296d1308f21e896056ba073649032.','six_fourteen':'Algebra1a4 firstPASS3.953145s/1; Actualff46 firstFAIL4.452006s at42:4 and45:4 no goals to be solved. No actual object accepted; Semantic owns narrow repair.','small_early_and_middle':'af164/23dd upstream and a8e373 thin composition source packets attached, Runtime originals pending at freeze.','phase11_future':'Preliminary four-way0/1/5/6 alternative, not yet an accepted theorem. Universaln6 lacks lower6 premise.','root251_root252':'Complete remote raw custody included.','root253_root254':'Runtime copy-only custody in progress.'}
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':254,'directory':'research/checkpoints/494839-predecessor254','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':254,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
