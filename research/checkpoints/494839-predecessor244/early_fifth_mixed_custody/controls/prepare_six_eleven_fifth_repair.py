from pathlib import Path
import copy, hashlib, json, os, re, shutil
ROOT=Path('/workspace/scratch/494839441414')
OLD=ROOT/'runtime_pending/actual_continuation/six_eleven_fifth_pair'
BASE=ROOT/'runtime_pending/actual_continuation/six_eleven_fifth_pair_repair'
AUTHOR=ROOT/'semantic_pending/six_eleven_fifth_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(n,b):
 p=BASE/n
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(n,v):return write(n,(json.dumps(v,indent=2)+'\n').encode())
assert not BASE.exists(),'successor preparation already exists; reconcile instead of recreating'
h=read(AUTHOR/'HANDOFF.json');a=read(AUTHOR/'COMPLETE_API.json');c=read(AUTHOR/'COMPARISON.json');p=read(AUTHOR/'NATIVE_PROJECTION.json');inv=read(AUTHOR/'WHOLE_INVERSE.json')
assert pin((AUTHOR/'HANDOFF.json').read_bytes())['git_blob']=='63fa47dbef91adaf833ce36c6df1a79a54531bd2'
for filename,key in [('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','projection'),('WHOLE_INVERSE.json','inverse')]:assert pin((AUTHOR/filename).read_bytes())==h[key]
assert c['count']==c['passed']==591 and c['failed']==[]
assert h['scope']=={'new':2,'accepted':30,'total':32,'prints':16}
original=read(OLD/'local_ba9ecf_af503_attempt01/RESULT.json')
auth=read(OLD/'INITIAL_FAILURE_AUTHENTICATION.json')
assert original['pass_count']==0 and original['failure_count']==original['blocked_count']==1
assert original['compiler_invocations']==1 and original['results'][1]['compiler_invocations']==0
assert h['original_batch']==pin((OLD/'local_ba9ecf_af503_attempt01/RESULT.json').read_bytes())
assert h['original_failure']==pin((OLD/'local_ba9ecf_af503_attempt01/source_0/RESULT.json').read_bytes())
assert auth['pass_checks']==53 and auth['fail_checks']==0
oldtext=(OLD/'local_ba9ecf_af503_attempt01/source_0/SOURCE.lean.txt').read_text()
newtext=Path(h['source_path']).read_text()
assert oldtext==inv['before_full'] and newtext==inv['after_full']
assert pin(oldtext.encode())==inv['before'] and pin(newtext.encode())==inv['after']==h['source']
assert h['source']['git_blob']=='59bf5f2e007ea3785021365aca98f9ef288e16c7'
reconstructed=oldtext
for e in inv['edits']:assert reconstructed.count(e['before'])==1;reconstructed=reconstructed.replace(e['before'],e['after'])
assert reconstructed==newtext
for e in reversed(inv['edits']):assert reconstructed.count(e['after'])==1;reconstructed=reconstructed.replace(e['after'],e['before'])
assert reconstructed==oldtext and len(inv['edits'])==2
oldapi=read(OLD/'SOURCE_API.json');oldown={(x['module'],x['name']):x for x in oldapi['own']}
source_text={s['module']:Path(s['local_source']).read_text() for s in p['subjects']}
for row in a['own']:
 assert row['type']==oldown[(row['module'],row['name'])]['type']
 assert row['type']+row['separator']+row['body']==row['full'] and pin(row['full'].encode())==row['full_pin']
 assert row['full'] in source_text[row['module']]
for row in a['whole_sources']:assert pin(row['source_text'].encode())==row['pin']
cfg0=read(OLD/'CONFIG.json');cfg=copy.deepcopy(cfg0)
assert pin(Path(h['actual_path']).read_bytes())==h['actual_unchanged']==cfg0['sources'][1]['pin']
assert p['counts']=={'new':2,'accepted_imports':30,'total':32,'prints':16}
impb=(OLD/'IMPORTS.json').read_bytes();imp=json.loads(impb)
assert {r['module']:r for r in p['accepted_rows']}=={r['module']:r for r in imp['installed']}
projection0=read(OLD/'PROJECTION.json');projection=copy.deepcopy(projection0)
assert p['complete_import_map']==projection0['complete_import_map']
seen={'Std'}
for m in projection['dependency_order']:assert set(projection['complete_import_map'][m])<=seen;seen.add(m)
for i,s in enumerate(cfg['sources']):
 subject=p['subjects'][i]
 assert s['module']==subject['module'] and s['prints']==[x['name'] for x in subject['prints']]
 assert re.findall(r'^import (\S+)',source_text[s['module']],re.M)==p['complete_import_map'][s['module']]
 assert not (ROOT/'runtime_cache/accepted_imports'/Path(*s['module'].split('.')).with_suffix('.olean')).exists()
 s['pin']=subject['source'];s['source_file']=subject['local_source']
 s['prior_status']='CHANGED_PROOF_SOURCE_AFTER_RETAINED_FAILURE' if i==0 else 'UNCHANGED_SOURCE_PREVIOUSLY_BLOCKED_NOT_INVOKED'
history={'original_batch':h['original_batch'],'original_failure':h['original_failure'],'authentication':pin((OLD/'INITIAL_FAILURE_AUTHENTICATION.json').read_bytes()),'old_algebra_invocations':1,'old_actual_invocations':0,'accepted_source_replays':0}
cfg['authorization']={'text':'Existing Root authorization permits the exact statement-preserving repair after complete author source/interface checks; original failure is retained. No further permission gate.', 'source_handoff':pin((AUTHOR/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_projection':h['projection'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'prior_authorization':cfg0['authorization'],'original_history':history,'scope':cfg['scope']}
projection['status']='READY_FOR_CHANGED_ALGEBRA_AND_FIRST_ACTUAL_INVOCATION';projection['author_projection']=h['projection'];projection['original_history']=history
for row in imp['installed']:
 q=Path(row['path']);assert pin(q.read_bytes())==row['object'] and q.stat().st_mode&0o222==0
free=shutil.disk_usage(ROOT).free;assert free>=268435456+sum(x['object']['bytes'] for x in imp['installed'])
runner0=(OLD/'run_local_ba9ecf_af503_once.py').read_text();runner=runner0
changes=[('runtime_pending/actual_continuation/six_eleven_fifth_pair','runtime_pending/actual_continuation/six_eleven_fifth_pair_repair'),('local_ba9ecf_af503_attempt01','local_59bf5f_af503_attempt01'),('UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING','CHANGED_ALGEBRA_FIRST_INVOCATION_UNCHANGED_ACTUAL_FIRST_INVOCATION_PENDING')]
for before,after in changes:assert runner.count(before)==1;runner=runner.replace(before,after)
back=runner
for before,after in reversed(changes):assert back.count(after)==1;back=back.replace(after,before)
assert back==runner0
BASE.mkdir()
pins={}
for name,value in [('CONFIG.json',cfg),('PROJECTION.json',projection),('ORIGINAL_HISTORY.json',history),('CAPACITY_GUARD.json',{'free_bytes':free,'import_bytes':sum(x['object']['bytes'] for x in imp['installed']),'minimum_reserve_bytes':268435456,'compiler_invocations':0})]:pins[name]=dump(name,value)
for name,b in [('IMPORTS.json',impb),('AGENTS_CURRENT.md',(OLD/'AGENTS_CURRENT.md').read_bytes()),('SOURCE_HANDOFF.json',(AUTHOR/'HANDOFF.json').read_bytes()),('SOURCE_API.json',(AUTHOR/'COMPLETE_API.json').read_bytes()),('SOURCE_PROJECTION.json',(AUTHOR/'NATIVE_PROJECTION.json').read_bytes()),('SOURCE_COMPARISON.json',(AUTHOR/'COMPARISON.json').read_bytes()),('SOURCE_INVERSE.json',(AUTHOR/'WHOLE_INVERSE.json').read_bytes()),('INITIAL_FAILURE_AUTHENTICATION.json',(OLD/'INITIAL_FAILURE_AUTHENTICATION.json').read_bytes())]:pins[name]=write(name,b)
pins['runner']=write('run_local_59bf5f_af503_once.py',runner.encode())
pins['RUNNER_INVERSE.json']=dump('RUNNER_INVERSE.json',{'baseline':pin(runner0.encode()),'baseline_path':str(OLD/'run_local_ba9ecf_af503_once.py'),'current':pins['runner'],'operations':[{'before':before,'after':after,'occurrences':1} for before,after in changes],'whole_reverse_exact':True})
ops=[{'field':k,'before':cfg0.get(k),'after':v} for k,v in cfg.items() if cfg0.get(k)!=v]
restored=copy.deepcopy(cfg)
for op in ops:restored[op['field']]=op['before']
assert restored==cfg0
pins['CONFIG_INVERSE.json']=dump('CONFIG_INVERSE.json',{'baseline':pin((OLD/'CONFIG.json').read_bytes()),'current':pins['CONFIG.json'],'operations':ops,'whole_reverse_exact':True})
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':cfg['scope'],'pins':pins,'free_bytes':free}))
