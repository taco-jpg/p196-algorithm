from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
PACK=ROOT/'semantic_pending/fifth_thirteen_nine/packet'
BASE=ROOT/'runtime_pending/actual_continuation/fifth_thirteen_nine_algebra'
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
ab=(PACK/'API.json').read_bytes();api=json.loads(ab)
assert pin(hb)['git_blob']=='e681bc49c53e1e5b93f2d24046fda67bbc682f36'
assert all(pin(pb)[k]==h['native_projection'][k] for k in pin(pb))
assert all(pin(ab)[k]==h['api'][k] for k in pin(ab))
sub=p['subjects'][0];source=Path(sub['path']).read_bytes();sp=pin(source)
assert sp==sub['source'] and sp['git_blob']=='f3794406278de2ba9dffd7755c07390241d8e842'
own=[r for r in api['own'] if r['module']==sub['module']]
assert len(own)==6
for r in own:assert r['source']==sp and pin(r['full'].encode())==r['full_pin'] and r['full'] in source.decode()
for w in api['whole_sources']:assert pin(w['source_text'].encode())==w['pin']
namespace=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1)
prints=[namespace+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==[x['name'] for x in sub['prints']] and len(prints)==6
order=p['first_leaf']['order'];seen={'Std'}
for m in order:assert set(p['complete_import_map'][m])<=seen;seen.add(m)
assert len(order)==7 and order[-1]==sub['module'] and not p['first_leaf']['missing']
by={r['module']:r for r in p['selected_old_rows']};rows=[by[m] for m in order[:-1]]
assert len(rows)==6 and len({r['module'] for r in rows})==6
for r in rows:
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
imports={'schema':'p196-local-fifth-thirteen-nine-algebra-originals-v1','status':'EXACT_6_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'author_projection':pin(pb)}
scope={'subjects':1,'original_imports':6,'total_modules':7,'prints':6,'old_source_compiles':0,'original_endpoint_requests':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
cfg={'schema':'p196-local-fifth-thirteen-nine-algebra-v1','owner':'runtime_setup','authorization':{'text':'Root assigned continuation of the smallest unheld source cone after complete author source/interface checks. The closed291-check D1204139 packet supplies this unchanged first algebra leaf with six accepted imports.','source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'scope':'1 new /6 accepted /7 total /6 prints'},'policy':pin(policy),'scope':scope,'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':sub['module'],'source_file':sub['path'],'pin':sp,'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['all held manager420 sources','all Root-reserved sources','Actualed316 is outside this native scope','Transportee041 is a distinct subsequent subject','all accepted-source compilation'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
projection={'schema':'p196-local-fifth-thirteen-first-leaf-v1','status':'READY_FOR_FIRST_SOURCE_INVOCATION','source_projection':pin(pb),'dependency_order':order,'complete_import_map':{m:p['complete_import_map'][m] for m in order},'accepted_rows':rows,'scope':scope}
base=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';old=base.read_text();current=old;ops=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/fifth_thirteen_nine_algebra'),('local_721303_attempt01','local_f37944_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_6_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==6'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==6'),('p196-local-triple-pullback-','p196-local-fifth-thirteen-nine-algebra-')]:
    n=current.count(before);assert n>0;ops.append({'before':before,'after':after,'occurrences':n});current=current.replace(before,after)
rev=current
for op in reversed(ops):assert rev.count(op['after'])==op['occurrences'];rev=rev.replace(op['after'],op['before'])
assert rev==old
pins={}
for name,value in [('CONFIG.json',cfg),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline':pin(old.encode()),'current':pin(current.encode()),'operations':ops,'forward_and_reverse_exact':True})]:pins[name]=dump(name,value)
for name,b in [('AGENTS_CURRENT.md',policy),('SOURCE_HANDOFF.json',hb),('SOURCE_PROJECTION.json',pb),('SOURCE_API.json',ab),('run_local_f37944_once.py',current.encode())]:pins[name]=write(name,b)
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'pins':pins}))
