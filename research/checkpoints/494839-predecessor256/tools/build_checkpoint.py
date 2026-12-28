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
priorfiles=json.loads((ROOT.parent/'checkpoint255/publication/FINAL_FILES.json').read_text())
prior=json.loads(priorfiles['ARTIFACTS.json']['text'])
ctx['prior_artifacts']=[prior]
for old in (254,253,252,251,250,249,248):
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
        files[path]=p;known[p['git_blob']]={'checkpoint':256,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':256,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name,r in ctx['refs'].items():
    p=pin(r['text']);assert p['git_blob']==r['sha'];idx=json.loads(r['text'])
    add(name+'/INDEX.json',r['text'])
    entries=idx.get('files',idx.get('entries',idx.get('paths',[])))
    if isinstance(entries,dict): entries=[dict(v,path=k) for k,v in entries.items()]
    for f in entries: attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx.get('status'),'files':len(entries),'remote_index_verified':True,'completion':'REMOTE_FULL_READBACK' if name.endswith('_custody') else 'SOURCE_PACKET; see current status in STATE.json'})
add('history/CP255_PUBLICATION.json',(ROOT.parent/'checkpoint255/publication/PUBLISHED.json').read_text())
add('coordination/ISSUE505_ROOT_SNAPSHOT.md',ctx['issue_body'])
for q in sorted((ROOT/'research').rglob('*')):
    if not q.is_file() or q.name=='saved_arc_seven_row_result.json' or q.parent.name=='pending': continue
    add('research/'+q.relative_to(ROOT/'research').as_posix(),q.read_text())
add('research/CP255_GRAPH_TRANSPORT_REFERENCE.json',js({'checkpoint':255,'commit':'65c2d3952be8d0c0b9ae5c439570d2966757adc5','transport':'0c10504b661e36437ddee864e710fdc82c6e38fb','raw_bytes':24680761,'parts':23,'status':'BOUNDED_PARTIAL; positive witnesses found later; no completeness claim.'}))
for name in ['make_fifth_actual.py','make_sixth_actual.py','make_five_seventh_actual.py']:add('research/'+name,(ROOT/name).read_text())
state=json.loads(files['STATE.json']['text'])
state['packages']=packages
state['held']='Manager420 originals remain on hold. Productg115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no replay or emptiness claim.'
state['ownership']={'Root':'Verified phase5 fifth/sixth restrictions and pending return-five seventh chain.','Frontier':'Generic phase5 third6/8 and actual shifted dual-trap attachment.','Semantic':'Actual x6; current FiveTail proof repair; saved seven-row certificates.','Runtime':'First native agent invocations and copy-only custody.'}
state['other_native_status']={'phase9_repair':'8e27 accepted8.837003s/6; AUTH748cf7a21a4047d85f5721be6d61d9ffc5893a36 closes106/0.','five_tail_original':'6bd failed650.275760s on deterministic8000000 heartbeats; RESULT2091d0131a79987eb34fa8929739540c09104f09, stdout e2703e4cf4bf49265a4a6239e0f162086ff273f6. Actualae799 BLOCKED_NOT_INVOKED.','five_tail_repair':'Semantic factoring named quotient chains and fixed-j cases, same public types and limits; not yet accepted at freeze.','phase5_six_eight':'22bb/9d2f source-only pending.','seven_row_projection':'aa81 source-only pending, complete remote packet8a0449.','six_deeper':'20e260/930cd9/f660f2 source-only pending.','six_phase5':'Runtime reports bbc12/f284 firstPASS6+2 audits; authentication/restore is sealing.'}
state['diagnostics']={'sixth_full_future':'Saved new diagnostic is stronger than accepted SixthResult for some cases; those extra exclusions remain unverified.','return_five_seventh':'New saved diagnostic leaves y9:z5/6; y16:z0/1/2/9/10/11; y18:z5/6/14/15. Three actual Lean sources are saved uninvoked under research/pending.','base160_reverse_join':'1424 new reverse joins over saved arcs; selected suffix length5 to base160. Positive projection witness candidate only.','cross_base_missing':'No early-class to SAME-base Q76 supplier is established; late-to-nextBase results alone do not yield a class-cycle relation.'}
add('STATE.json',js(state))
for name in ['MATHEMATICS.md','CONTINUATION.md']: add(name,(ROOT/name).read_text())
add('POINTER.json',js({'checkpoint':256,'directory':'research/checkpoints/494839-predecessor256','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}))
for name in ['prepare_checkpoint.py','build_checkpoint.py']: add('tools/'+name,(ROOT/name).read_text())
manifest={'checkpoint':256,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_META.json').write_text(js({n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()}))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'modules':len(state['root_modules']),'audits':state['clean_root_audits']}))
