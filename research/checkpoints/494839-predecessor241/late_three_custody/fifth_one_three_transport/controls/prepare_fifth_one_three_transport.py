from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
PACK=ROOT/'semantic_pending/fifth_one_three'
BASE=ROOT/'runtime_pending/actual_continuation/fifth_one_three_transport'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def dump(n,v):return write(n,(json.dumps(v,indent=2)+'\n').encode())
def write(n,b):
    p=BASE/n
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
BASE.mkdir(parents=True,exist_ok=True)
assert not (BASE/'CONFIG.json').exists()
hb=(PACK/'HANDOFF.json').read_bytes();h=json.loads(hb)
pb=(PACK/'NATIVE_PROJECTION.json').read_bytes();p=json.loads(pb)
ab=(PACK/'COMPLETE_API.json').read_bytes();api=json.loads(ab)
assert pin(hb)['git_blob']=='c42b9851d5a71c43278ddb148914e42a02385dd5'
assert all(pin(pb)[k]==h['native_projection'][k] for k in pin(pb))
assert all(pin(ab)[k]==h['api'][k] for k in pin(ab))
sub=p['subjects'][1];source=Path(sub['path']).read_bytes();sp=pin(source)
assert sp==sub['source'] and sp['git_blob']=='39fd0201c42164bf58e05eacffbc6f7c2c7efc53'
own=[r for r in api['own'] if r['module']==sub['module']]
assert len(own)==2
for r in own:assert r['source']==sp and pin(r['full'].encode())==r['full_pin'] and r['full'] in source.decode()
for w in api['whole_sources']:assert pin(w['source_text'].encode())==w['pin']
namespace=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1)
prints=[namespace+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==[x['name'] for x in sub['prints']] and len(prints)==1
order=p['dependency_order'];seen={'Std'}
for m in order:assert set(p['complete_import_map'][m])<=seen;seen.add(m)
assert len(order)==30 and order[-1]==sub['module'] and not p['first_leaf']['missing']
by={r['module']:r for r in p['selected_old_rows']}
boundary=dict(p['current_boundary_original']);boundary['path']=boundary['object_path'];boundary['read_only']=True
column_path=ROOT/'runtime_pending/actual_continuation/column/HYDRATION.json';column=json.loads(column_path.read_bytes());assert pin(column_path.read_bytes())==p['column_hydration_pin'] and column==p['column_hydration']
late_path=ROOT/'runtime_pending/actual_continuation/late_hydration/HYDRATION.json';late=json.loads(late_path.read_bytes());assert late['source']==p['late_original']['subject']['source'] and late['object']==p['late_original']['subject']['raw_object'] and late['raw_decodes']==1
algebra_path=ROOT/'runtime_pending/actual_continuation/fifth_one_three_algebra/ACCEPTED_ORIGINAL.json';algebra=json.loads(algebra_path.read_bytes());assert algebra['source']==p['subjects'][0]['source']
for added in [boundary,column,late,algebra]:assert added['module'] not in by;by[added['module']]=added
rows=[by[m] for m in order[:-1]]
assert len(rows)==29 and len({r['module'] for r in rows})==29
for r in rows:
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
imports={'schema':'p196-local-fifth-one-three-transport-originals-v1','status':'EXACT_29_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'author_projection':pin(pb)}
scope={'subjects':1,'original_imports':29,'total_modules':30,'prints':1,'old_source_compiles':0,'original_endpoint_requests':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
cfg={'schema':'p196-local-fifth-one-three-transport-v1','owner':'runtime_setup','authorization':{'text':'Root prioritized exact fcf0 Algebra and39fd Transport sole first invocations. This is the second source after Algebra PASS, with exact29 accepted imports including the newly hydrated Late object.','source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'scope':'1 new /29 accepted /30 total /1 print'},'policy':pin(policy),'scope':scope,'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':sub['module'],'source_file':sub['path'],'pin':sp,'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['all held manager420 sources','all Root-reserved sources','Actual34a348 and historical403f','Algebrafcf0 is accepted restore-only','all accepted-source compilation'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
cfg['root_combined_scope']={'new_sources':2,'original_imports_before_first_subject':28,'combined_modules':30,'audits':6,'first_source_status':'ACCEPTED_RESTORE_ONLY'}
projection={'schema':'p196-local-fifth-one-three-first-leaf-v1','status':'READY_FOR_FIRST_SOURCE_INVOCATION','source_projection':pin(pb),'dependency_order':order,'complete_import_map':{m:p['complete_import_map'][m] for m in order},'accepted_rows':rows,'scope':scope}
base=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';old=base.read_text();current=old;ops=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/fifth_one_three_transport'),('local_721303_attempt01','local_39fd02_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_29_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==29'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==1'),('p196-local-triple-pullback-','p196-local-fifth-one-three-transport-')]:
    n=current.count(before);assert n>0;ops.append({'before':before,'after':after,'occurrences':n});current=current.replace(before,after)
rev=current
for op in reversed(ops):assert rev.count(op['after'])==op['occurrences'];rev=rev.replace(op['after'],op['before'])
assert rev==old
pins={}
for name,value in [('CONFIG.json',cfg),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline':pin(old.encode()),'current':pin(current.encode()),'operations':ops,'forward_and_reverse_exact':True})]:pins[name]=dump(name,value)
for name,b in [('AGENTS_CURRENT.md',policy),('SOURCE_HANDOFF.json',hb),('SOURCE_PROJECTION.json',pb),('SOURCE_API.json',ab),('run_local_39fd02_once.py',current.encode())]:pins[name]=write(name,b)
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'pins':pins}))
