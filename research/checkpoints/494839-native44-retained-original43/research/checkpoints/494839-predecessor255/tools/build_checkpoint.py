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
priorfiles=json.loads((ROOT.parent/'checkpoint254/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (253,252,251,250,249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':255,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':255,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP254_PUBLICATION.json',(ROOT.parent/'checkpoint254/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for q in sorted((ROOT/'research').rglob('*')):
    if not q.is_file() or q.name=='saved_arc_seven_row_result.json' or q.parent.name=='pending': continue
    add('research/'+q.relative_to(ROOT/'research').as_posix(),q.read_text())
transport=json.loads((OUT/'seven_row_partial_transport/MANIFEST.json').read_text())
add('research/partial_seven_row_transport/MANIFEST.json',(OUT/'seven_row_partial_transport/MANIFEST.json').read_text())
for part in transport['parts']:
    attach('research/partial_seven_row_transport/'+Path(part['path']).name,part)
add('research/reused_catalogue/TRANSPORT.json',(ROOT/'reused_incoming_catalogue/TRANSPORT.json').read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain on hold. Productg115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness claim.'
state['ownership']={'Root':'Actual phase5 fourth9 forced profile and fifth coefficient; saved-arc projections.','Frontier':'Generic phase5 third6/8 and Q9 triple bridge.','Semantic':'Actual x5/x6 branches and finite saved seven-row projection certificates.','Runtime':'First native agent invocations and copy-only custody.'}
state['other_native_status']={'phase11_future':'eae329 and5d4ef6 accepted;117/0 AUTH92342c0b53b491e74e026a7cf5135cb735f44a09.','small_and_reduced':'af164/23dd and a8e373 accepted; AUTH1a3c2fa03c0bf421a5c0377a95986d635d170a06 and5f5c0c7f.','six14_repair':'8712 accepted10.016730s/3; AUTH325d81767a007b2e9f2ab151bc91ddc8ae0ba342.','low_nine_repair':'828f accepted67.925223s/3; AUTHe9c1fba3d3958da0d35bdde4349cbbefe5b1a662.','five_tail_current':'ae799 source-only pending native at freeze.','six_early_current':'bbc12f/f284589 source-only pending native at freeze.','nine_triple_bridge':'519625 source-only pending native at freeze.'}
state['diagnostics']={'three_row':'COMPLETE; Lean-certified projection paths for all lengths>=3.','seven_row':'BOUNDED_PARTIAL;500012 discovered,28329 processed. Saved frontier contains terminal paths for all3 bases. No closure/emptiness claim.','seven_row_transport':'0c10504b661e36437ddee864e710fdc82c6e38fb;23 parts remote/full-readback.','fifth_head_query':'COMPLETE diagnostic only;9,11,12,13,14 survive. Lean gate/actual consumer are the active obligation.'}
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':255,'directory':'research/checkpoints/494839-predecessor255','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':255,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
