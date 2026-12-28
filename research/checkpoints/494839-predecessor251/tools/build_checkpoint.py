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
priorfiles=json.loads((ROOT.parent/'checkpoint250/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':251,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':251,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP250_PUBLICATION.json',(ROOT.parent/'checkpoint250/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for name in ['make_four_six_actual.py','fourth_four_six_fifth_diagnostic.py','FOUR_SIX_FIFTH_DIAGNOSTIC.json','four_six_survivor_extension.py','FOUR_SIX_SURVIVOR_EXTENSION.json','two_remaining_fifth_diagnostic.py','TWO_REMAINING_FIFTH_DIAGNOSTIC.json']:
    add('research/'+name,(ROOT/name).read_text())
for f in sorted((ROOT/'research').rglob('*')):
    if f.is_file():add('research/'+f.relative_to(ROOT/'research').as_posix(),f.read_text())
add('research/reference/Spec.lean.txt',(ROOT.parent.parent/'semantic_pending/six_eleven_fifth/packet/reference/Spec.lean.txt').read_text())
runtime=ROOT.parent.parent/'runtime_pending/actual_continuation/return_seven_tail_trap'
for name in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json','CONFIG.json','IMPORTS.json','PROJECTION.json']:
    add('seven_tail_native/'+name,(runtime/name).read_text())
for i in range(2):
    for name in ['RESULT.json','STDOUT.txt','STDERR.txt','CONSUMED.json']:
        f=runtime/f'local_return_seven_tail_trap_attempt01/source_{i}'/name
        add(f'seven_tail_native/source_{i}/'+name,f.read_text())

state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain on hold. Productg115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness claim.'
state['ownership']={'Root':'Actual generic early-prefix constraints; new first-coordinate obstructions only.','Frontier':'Actual x3 return15 contradiction and return14 seventh/carry refinement.','Semantic':'Actual x5/x6 whole-tail trap applications; x7 branch closed.','Runtime':'First native proofs and copy-only custody.'}
state['other_native_status']={'seven_tail_trap':{'status':'LEAN_VERIFIED','generic':'082efd58680a06e5cf43e670dde75d8b01879c20','actual':'459febbbd6920a4e6377defc17e617edced7def4','audits':4,'authentication':'6b6237e3ba629ff85ec99b8f5ec2e76b20fb6e59','accepted_rows':'7e2728579b9749ff4ac5ac46a08a10435eff553d','root_copy':'f8c221ca4c475122b3ef6d99a25b1a54afb77f16'},'x7_fourth_trio':'LEAN_VERIFIED 7 clean audits; now superseded by whole x7 closure.','x7_restriction_four':'LEAN_VERIFIED 8 clean audits; now superseded by whole x7 closure.','frontier_fifth_and_reduced':'SOURCE_ONLY; native pending at freeze.','frontier_return15':'New actual argument in progress, not yet accepted.'}
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':251,'directory':'research/checkpoints/494839-predecessor251','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':251,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
