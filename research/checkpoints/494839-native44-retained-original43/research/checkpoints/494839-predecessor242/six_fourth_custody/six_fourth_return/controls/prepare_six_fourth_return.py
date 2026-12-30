from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/six_fourth_return'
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
assert pin(hb)['git_blob']=='c32fbc1f5aa8e48fe2cee998268f2835bc9ebaf1'
assert all(pin(pb)[k]==h['projection'][k] for k in ['git_blob','bytes','sha256'])
assert all(pin(ab)[k]==h['api'][k] for k in ['git_blob','bytes','sha256'])
source=Path(h['subject']['path']).read_bytes();sp=pin(source)
assert sp==h['subject']['source']==p['subject']['source'] and sp['git_blob']=='868a2c70b5055f36372f1c00dc51ffc1fea19e29'
for w in a['whole_sources']:assert pin(w['source_text'].encode())==w['pin']
for r in a['own']:
    assert r['source']==sp and pin(r['full'].encode())==r['full_pin'] and r['full'] in source.decode()
assert len(a['own'])==17 and len(a['prints'])==5
ns=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1);prints=[ns+'.'+s for s in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==[x['name'] for x in p['subject']['prints']]
order=p['dependency_order'];seen={'Std'}
for m in order:
    assert set(p['complete_import_map'][m])<=seen,m
    seen.add(m)
assert len(order)==33 and order[-1]==h['subject']['module'] and not p['held_subjects'] and not p['accepted_sources_to_compile']
prior_path=ROOT/'runtime_pending/actual_continuation/fourth_return/IMPORTS.json'
prior=json.loads(prior_path.read_bytes());assert len(prior['installed'])==30
expected_prior=p['old26_rows']+p['current2_original_rows']+[p['column_original_hydration'],p['third_cover_original']]
assert {r['module']:r for r in prior['installed']}=={r['module']:r for r in expected_prior}
cp=ROOT/'runtime_pending/actual_continuation/column/HYDRATION.json';cb=cp.read_bytes();column=json.loads(cb)
assert pin(cb)==p['column_original_hydration_pin'] and column==p['column_original_hydration']
tp=ROOT/'runtime_pending/actual_continuation/fourth_return/ACCEPTED_ORIGINAL.json';tb=tp.read_bytes();third=json.loads(tb)
assert pin(tb)==p['fourth_return_original_pin'] and third==p['fourth_return_original']
by={r['module']:r for r in prior['installed']};assert third['module'] not in by;by[third['module']]=third
zero_path=ROOT/'runtime_pending/actual_continuation/ten_zero_return/ACCEPTED_ORIGINAL.json';zero_bytes=zero_path.read_bytes();zero=json.loads(zero_bytes)
assert pin(zero_bytes)==p['ten_zero_original_pin'] and zero==p['ten_zero_original'] and zero['module'] not in by
by[zero['module']]=zero
installed=[by[m] for m in order[:-1]];assert len(installed)==len(by)==32
for r in installed:
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
assert all(next(r for r in installed if r['module']==old['module'])==old for old in prior['installed'])
imports={'schema':'p196-local-six-fourth-return-originals-v1','status':'EXACT_32_ORIGINALS_INSTALLED_READ_ONLY','installed':installed,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'prior30':pin(prior_path.read_bytes()),'column_hydration':pin(cb),'fourth_return_original':pin(tb)}}
projection={'schema':'p196-local-six-fourth-return-projection-v1','status':'READY_FOR_EXACT_FIRST_SOURCE_INVOCATION','author_projection':pin(pb),'dependency_order':order,'complete_import_map':p['complete_import_map'],'accepted_rows':installed,'scope':{'subjects':1,'original_imports':32,'total_modules':33,'prints':5},'held_subjects':[],'accepted_source_compiles':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
config={'schema':'p196-local-six-fourth-return-v1','owner':'runtime_setup','authorization':{'text':'Root assigned continued first invocations of the smallest unreserved actual cone after complete author source/interface checks; Semantic current source/API/import348 is closed.','source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'scope':'1 new / 32 accepted / 33 total / 5 prints'},'policy':pin(policy),'scope':{'subjects':1,'original_imports':32,'total_modules':33,'prints':5,'old_source_compiles':0,'original_endpoint_requests':0},'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':h['subject']['module'],'source_file':h['subject']['path'],'pin':sp,'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['manager420 cf44/1265/792bd sources','all Root-reserved sources','all accepted sources from compilation','OneFourth is not required'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
baseline=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';old=baseline.read_text();current=old;ops=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/six_fourth_return'),('local_721303_attempt01','local_868a2c_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_32_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==32'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==5'),('p196-local-triple-pullback-','p196-local-six-fourth-return-')]:
    n=current.count(before);assert n>0;ops.append({'before':before,'after':after,'occurrences':n});current=current.replace(before,after)
rev=current
for op in reversed(ops):assert rev.count(op['after'])==op['occurrences'];rev=rev.replace(op['after'],op['before'])
assert rev==old
pins={}
for name,value in [('CONFIG.json',config),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline_path':str(baseline),'baseline':pin(old.encode()),'current':pin(current.encode()),'operations':ops,'forward_and_reverse_exact':True,'function_bodies_unchanged':True})]:pins[name]=dump(name,value)
pins['AGENTS_CURRENT.md']=write('AGENTS_CURRENT.md',policy)
pins['run_local_868a2c_once.py']=write('run_local_868a2c_once.py',current.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':config['scope'],'pins':pins}))
