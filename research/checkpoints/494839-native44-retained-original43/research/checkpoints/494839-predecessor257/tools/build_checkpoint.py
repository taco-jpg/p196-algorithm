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
priorfiles=json.loads((ROOT.parent/'checkpoint256/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (255,254,253,252,251,250,249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':257,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':257,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP256_PUBLICATION.json',(ROOT.parent/'checkpoint256/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for name,r in ctx.get('native_refs',{}).items():
    assert pin(r['text'])['git_blob']==r['sha']
    add('runtime_evidence/'+name+'.json',r['text'])
for name in ['make_small_actual.py','make_thirteen_actual.py','make_twelve_actual.py','make_eleven_actual.py']:
    add('research/'+name,(ROOT/name).read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain held; Productg115:370 INVOKED_OUTCOME_UNAVAILABLE, without replay or emptiness credit.'
state['ownership']={'Root':'Actual phase5 fourth9 and deeper phase9 restrictions; saved return-five seventh consumers.','Frontier':'Generic phase5 third6/8 and shifted-dual/carry obstructions.','Semantic':'Return-six restrictions and FiveTail actual repair.','Runtime':'First agent-source native originals and copy-only custody.'}
state['other_native_status']={'seven_row_projection':'aa81 accepted6.321136s/11 audits; AUTH353b4e64d55e1f0ea386554893a677ffb234671c; projection only.','five_tail_algebra':'77917 accepted3.900499s/9 audits; AUTH67e0392e72b12e43a36a45267028fa0e48afd01d accepts Algebra only.','five_tail_actual':'ae799 first original exited-9 after523.755434s, zero output/audits, no object; RESULTd64bf7a08667fd0514a3138b195f4e7a62bb52b8. Cause unconfirmed; Semantic repairs.','generic_six_eight':'22bb/9d2f source-only pending.','shifted_dual':'8cd1/d44d source-only pending.','complementary_six':'a778500/724cfee source-only pending.'}
state['inherited_pending']=[{'module':n,'source_git_blob':sha,'checkpoint':256,'status':status} for n,sha,status in [('Terminal0FiveSeventhAlgebra','696747d0715a3685885ee4ba2d8f54f1723a22ef','NOT_INVOKED; current Algebra provider accepted'),('Terminal0FiveSeventhActual','a1e3b77cedcdcbd0febe6d6c7bcf086fd577d5b8','NOT_INVOKED_BLOCKED_ON_FIVETAIL_ACTUAL_REPAIR'),('Terminal0FiveSeventhReturn','8370dccc079c161279e67fbed011fac7ab26fdfc','NOT_INVOKED_BLOCKED_ON_FIVETAIL_ACTUAL_REPAIR')]]
state['no_new_numerical_query']=True
state['cross_base_missing']='No source-base early-class to SAME-base Q76 class supplier. Late-to-nextBase alone is insufficient.'
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':257,'directory':'research/checkpoints/494839-predecessor257','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':257,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
