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
priorfiles=json.loads((ROOT.parent/'checkpoint259/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (258,257,256,255,254,253,252,251,250,249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':260,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':260,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP259_PUBLICATION.json',(ROOT.parent/'checkpoint259/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for name,r in ctx.get('native_refs',{}).items():
    assert pin(r['text'])['git_blob']==r['sha']
    add('runtime_evidence/'+name+'.json',r['text'])
for name in ['make_eighth_algebra.py','split_eighth_certificate.py','make_eighth_return.py','run_eighth_cases_once.py']:
    add('research/'+name,(ROOT/name).read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals held; Productg115:370 INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness credit.'
state['ownership']={'Root':'Completed phase9/fifth12 chains, genuine return-five seventh, eighth finite certificates and return wrapper.','Frontier':'Generic phase5 third6/8 fifth profiles and accepted p13 consumer.','Semantic':'Return-six compositions; completed generic phase17 and peer; delegated actual eighth bridge.','Runtime':'First agent originals and copy-only custody.'}
state['other_native_status']={'phase17_pair':'0ddc6f3a/e3fe44 accepted2.747822s/2 and1.071469s/2; AUTH24501b48bd8035a0204bb5bab47daf6ae3bbe01e68/0; Root28restore99916540a689a156febec4d779a60e6d35adce01.','generic_six_eight':'Original2fbc failed at free-variable closed decide; current successorc976981 remains Runtime-owned. Actual9d2 remains uninvoked at snapshot.','return_six_six_five':'4e2/e264 accepted6+1audits, AUTHbe14536f324d7a4374328344f0baa8b15a75059f121/0.','return_six_six_eight':'9c33/e817 accepted7+1audits, AUTHd54620365e7b993fb5f5336694c90e3152bf920a121/0.','peer':'Semantic review1da8eedecb4edeef588cd872400e76def09639c2 closed609/0 on eight Root subjects, source/math/API, no repeated native.'}
state['inherited_pending']=[]
state['mathematical_correction']='No new mathematical target correction in CP260. SeventhActual0f4868 fixes only base+0 normalization. Eighth finite first1f2 failed missing namespace; cd905 exited-9 with empty output/noobject/cause unconfirmed. Split definitions/case modules preserve the exact gate, choices and public certificate type; allowed membership branches avoid unnecessary row computations.'
state['new_numerical_query']={'name':'return_five_eighth','new_cases':7296,'old_query_replays':0,'raw_bytes':4777972,'raw_sha256':'7f25e0944eb6ee9e819c024d45caf6b59491cb23af3d152f3131261494b6594f','transport_manifest':'5196716019d803a57d08f95580c55d8cfe8a1e5e','transport_text':'1a6cb94e9336b624ab5f57f338c6937352c09609','status':'COMPUTATIONAL_EVIDENCE_ONLY; finite and actual theorem status is separately recorded.'}
for name in ['return_five_eighth_query.py','return_five_eighth_TRANSPORT.json','return_five_eighth_result.json.zlib.b64']:
    add('research/'+name,(ROOT/'research'/name).read_text())
for name in ['EIGHTH_SPLIT_PINS.json']:
    add('research/'+name,(ROOT/name).read_text())
for name in ['make_five_eighth_actual.py','FIVE_EIGHTH_ACTUAL_CONTRACT.json']:
    if (ROOT/name).exists(): add('research/'+name,(ROOT/name).read_text())
if (ROOT/'native/EIGHTH_CASE_CONTROLLER.json').exists(): add('root/native/EIGHTH_CASE_CONTROLLER.json',(ROOT/'native/EIGHTH_CASE_CONTROLLER.json').read_text())
state['cross_base_missing']='Early source-base class to SAME-base Q76 class remains missing; late-to-nextBase alone does not yield a cycle.'
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']:add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':260,'directory':'research/checkpoints/494839-predecessor260','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']:add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':260,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
