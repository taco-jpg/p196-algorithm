from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
PACK=ROOT/'frontier_pending/fifteen_thirteen_seventh/packet'
BASE=ROOT/'runtime_pending/actual_continuation/fifteen_thirteen_seventh_core'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(n,b):
    p=BASE/n
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
def dump(n,v):return write(n,(json.dumps(v,indent=2)+'\n').encode())
BASE.mkdir(parents=True,exist_ok=True)
assert not (BASE/'CONFIG.json').exists()
hb=(PACK/'HANDOFF.json').read_bytes();h=json.loads(hb)
pb=(PACK/'CORE_NATIVE_CONE.json').read_bytes();p=json.loads(pb)
ab=(PACK/'CORE_COMPLETE_API.json').read_bytes();api=json.loads(ab)
assert pin(hb)['git_blob']=='3347808c25019a61a0c9bdf4b2db974269e25eed'
assert pin(pb)==h['core_cone'] and pin(ab)==h['core_api']==p['complete_api']
sub=h['sources'][0];source=Path(sub['local_source']).read_bytes();sp=pin(source)
assert sp==sub['pin']==p['subject'] and sp['git_blob']=='5c282cbcbf778a565218e27d10c03e0fff5aff07'
assert len(api['own'])==8 and len(api['called'])==39 and len(api['whole_sources'])==4
whole={w['module']:w for w in api['whole_sources']}
for w in whole.values():assert pin(w['source_text'].encode())==w['pin']
for r in api['own']+api['called']:
    assert r['source']==whole[r['module']]['pin'] and r['full'] in whole[r['module']]['source_text']
    for key in ['full','type','body']:assert pin(r[key].encode())==r[key+'_pin']
ns=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1)
prints=[ns+'.'+n for n in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==p['selectors']==[r['qualified_name'] for r in api['prints']] and len(prints)==4
order=p['dependency_order'];seen={'Std'}
for r in order:
    assert set(r['imports'])<=seen and r['pin']==whole[r['module']]['pin'];seen.add(r['module'])
assert len(order)==4 and order[-1]['module']==sub['module'] and sum(r['subject'] for r in order)==1
assert re.findall(r'^import (\S+)',source.decode(),re.M)==order[-1]['imports']
original_path=ROOT/'runtime_pending/outgoing_dual_bridge/IMPORTS.json';original_raw=original_path.read_bytes();original=json.loads(original_raw)
assert pin(original_raw)==p['retained_original_metadata']['pin'] and original==p['retained_original_metadata']['full']
rows=p['retained_original_metadata']['selected'];assert len(rows)==3
by={r['module']:r for r in original['installed']}
assert [r['module'] for r in rows]==[r['module'] for r in order[:-1]]
for r,dep in zip(rows,order[:-1]):
    assert r==by[r['module']]
    assert (r.get('source')==dep['pin']) if 'source' in r else (r['source_sha256']==dep['pin']['sha256'])
    q=Path(r['path']);assert pin(q.read_bytes())==r['object'] and q.stat().st_mode&0o222==0
scope={'subjects':1,'original_imports':3,'total_modules':4,'prints':4,'old_source_compiles':0,'original_endpoint_requests':0}
imports={'schema':'p196-local-fifteen-thirteen-seventh-core-originals-v1','status':'EXACT_3_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'historical_complete_originals':pin(original_raw),'author_cone':pin(pb)}
projection={'schema':'p196-local-fifteen-thirteen-seventh-core-projection-v1','status':'READY_FOR_EXACT_FIRST_SOURCE_INVOCATION','dependency_order':[r['module'] for r in order],'dependency_records':order,'accepted_rows':rows,'scope':scope,'source_api':pin(ab),'source_cone':pin(pb)}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
cfg={'schema':'p196-local-fifteen-thirteen-seventh-core-v1','owner':'runtime_setup','authorization':{'text':'Root assigned the exact uninvoked Core5c282 after the D1204139 pair. Complete author source/interface checks are closed. Only the three accepted original suppliers are restored.','source_handoff':pin(hb),'source_api':pin(ab),'source_projection':pin(pb),'scope':'1 new /3 accepted /4 total /4 prints'},'policy':pin(policy),'scope':scope,'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':sub['module'],'source_file':sub['local_source'],'pin':sp,'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED','depends_on_subjects':[]}],'excluded':['all manager420 held sources','all Root-reserved sources','all accepted-source compilation','actual wrapper252913d7eaf6f6a5e94b30a3a496a8e014dee360'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
bp=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py';old=bp.read_text();current=old;ops=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/fifteen_thirteen_seventh_core'),('local_721303_attempt01','local_5c282c_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_3_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==3'),('sum(len(s["prints"]) for s in config["sources"])==14','sum(len(s["prints"]) for s in config["sources"])==4'),('p196-local-triple-pullback-','p196-local-fifteen-thirteen-seventh-core-')]:
    n=current.count(before);assert n>0;ops.append({'before':before,'after':after,'occurrences':n});current=current.replace(before,after)
reverse=current
for op in reversed(ops):assert reverse.count(op['after'])==op['occurrences'];reverse=reverse.replace(op['after'],op['before'])
assert reverse==old
pins={}
for n,v in [('CONFIG.json',cfg),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline':pin(old.encode()),'current':pin(current.encode()),'operations':ops,'forward_and_reverse_exact':True})]:pins[n]=dump(n,v)
for n,b in [('AGENTS_CURRENT.md',policy),('SOURCE_HANDOFF.json',hb),('SOURCE_API.json',ab),('SOURCE_CONE.json',pb),('run_local_5c282c_once.py',current.encode())]:pins[n]=write(n,b)
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'pins':pins}))
