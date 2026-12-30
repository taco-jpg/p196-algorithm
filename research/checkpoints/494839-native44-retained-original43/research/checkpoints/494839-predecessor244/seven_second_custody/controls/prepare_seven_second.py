from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/seven_second'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(name,b):
    p=BASE/name
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
def dump(n,x):return write(n,(json.dumps(x,indent=2)+'\n').encode())
assert not (BASE/'CONFIG.json').exists()
hb=(BASE/'SOURCE_HANDOFF.json').read_bytes();h=json.loads(hb)
pb=(BASE/'SOURCE_PROJECTION.json').read_bytes();p=json.loads(pb)
ab=(BASE/'SOURCE_API.json').read_bytes();a=json.loads(ab)
assert pin(hb)['git_blob']=='f27053f3dea49bbad8f8bf08de53182686d36244'
assert all(pin(pb)[k]==h['minimal_projection'][k] for k in ['git_blob','bytes','sha256'])
assert all(pin(ab)[k]==h['api'][k] for k in ['git_blob','bytes','sha256'])
source=Path(h['local_source']).read_bytes();sp=pin(source)
assert sp==h['source']==p['subject']['source'] and sp['git_blob']=='86372d5518f6126f7f7a5fa5acadd89f2122f5c3'
for w in a['whole_sources']:assert pin(w['source_text'].encode())==w['pin']
for r in a['own']:
    assert r['source']==sp and pin(r['full'].encode())==r['full_pin'] and r['full'] in source.decode()
assert len(a['own'])==11 and len(a['called'])==17 and len(a['whole_sources'])==8 and len(a['prints'])==6
ns=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1);prints=[ns+'.'+s for s in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==[x['name'] for x in p['subject']['prints']]
order=p['dependency_order'];seen={'Std'}
for m in order:
    assert set(p['complete_import_map'][m])<=seen,m
    seen.add(m)
assert len(order)==29 and order[-1]==h['module'] and len(set(order))==29
prior_path=ROOT/'runtime_pending/actual_continuation/third_cover/IMPORTS.json'
prior=json.loads(prior_path.read_bytes());assert len(prior['installed'])==28
expected_prior=p['existing_originals']['old26_rows']+p['existing_originals']['current2_original_rows']
assert {r['module']:r for r in prior['installed']}=={r['module']:r for r in expected_prior}
by={r['module']:r for r in expected_prior};installed=[by[m] for m in order[:-1]]
assert len(installed)==len(by)==28
for r in installed:
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
assert all(next(r for r in installed if r['module']==old['module'])==old for old in prior['installed'])
imports={'schema':'p196-local-seven-second-originals-v1','status':'EXACT_28_ORIGINALS_INSTALLED_READ_ONLY','installed':installed,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'prior28':pin(prior_path.read_bytes())}}
projection={'schema':'p196-local-seven-second-projection-v1','status':'READY_FOR_EXACT_FIRST_SOURCE_INVOCATION','author_projection':pin(pb),'dependency_order':order,'complete_import_map':p['complete_import_map'],'accepted_rows':installed,'scope':{'subjects':1,'original_imports':28,'total_modules':29,'prints':6},'held_subjects':[],'accepted_source_compiles':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
config={'schema':'p196-local-seven-second-v1','owner':'runtime_setup','authorization':{'text':'Root assigned continued first invocations of the smallest unreserved actual cone after complete author source/interface checks; Semantic current source/API196 is closed.','source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'scope':'1 new / 28 accepted / 29 total / 6 prints'},'policy':pin(policy),'scope':{'subjects':1,'original_imports':28,'total_modules':29,'prints':6,'old_source_compiles':0,'original_endpoint_requests':0},'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':h['module'],'source_file':h['local_source'],'pin':sp,'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['manager420 cf44/1265/792bd sources','all Root-reserved sources','all accepted sources from compilation','ColumnNormalization and ThirdCover are not required'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
baseline=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';old=baseline.read_text();current=old;ops=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/seven_second'),('local_721303_attempt01','local_86372d_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_28_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==28'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==6'),('p196-local-triple-pullback-','p196-local-seven-second-')]:
    n=current.count(before);assert n>0;ops.append({'before':before,'after':after,'occurrences':n});current=current.replace(before,after)
rev=current
for op in reversed(ops):assert rev.count(op['after'])==op['occurrences'];rev=rev.replace(op['after'],op['before'])
assert rev==old
pins={}
for name,value in [('CONFIG.json',config),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline_path':str(baseline),'baseline':pin(old.encode()),'current':pin(current.encode()),'operations':ops,'forward_and_reverse_exact':True,'function_bodies_unchanged':True})]:pins[name]=dump(name,value)
pins['AGENTS_CURRENT.md']=write('AGENTS_CURRENT.md',policy)
pins['run_local_86372d_once.py']=write('run_local_86372d_once.py',current.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':config['scope'],'pins':pins}))
