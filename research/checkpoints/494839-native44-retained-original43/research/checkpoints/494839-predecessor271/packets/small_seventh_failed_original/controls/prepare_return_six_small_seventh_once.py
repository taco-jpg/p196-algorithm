from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth'
B=R/'runtime_pending/actual_continuation/return_six_small_seventh'
A=R/'semantic_pending/return_six_small_seventh/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation already exists; reconcile'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='5b2a71b7684f041849bdf44019a13d1d0b13420d'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection')]:assert pin((A/f).read_bytes())==h[k]
for name,x in read(A/'INDEX.json')['files'].items():assert pin((A/name).read_bytes())==x
cmp=read(A/'COMPARISON.json');assert cmp['passed']==1062 and cmp['failed']==0 and cmp['status']=='PASS'
api=read(A/'COMPLETE_API.json');assert api['counts']==h['counts']=={'own':20,'called':147,'whole_sources':14,'prints':11}
texts={x['module']:x for x in api['whole_sources']};assert len(texts)==14
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];t=texts[x['module']]['source_text'];raw=t.encode()
 assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert raw[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json');assert pr0['scope']==h['scope']=={'subjects':2,'pending_imports':2,'accepted_originals':26,'modules':30,'audits':10}
assert len(pr0['pending_dependencies'])==2 and pr0['author_native_calls']==pr0['accepted_source_replays']==0
assert pr0['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
prior=R/'runtime_pending/actual_continuation/return_six_small_tail'
prior_rows=read(prior/'ACCEPTED_ORIGINALS.json');prior_auth=read(prior/'AUTHENTICATION.json')
assert pin((prior/'ACCEPTED_ORIGINALS.json').read_bytes())['git_blob']=='5eae33f606251144e30d1582d259f843e5463fa3'
assert pin((prior/'AUTHENTICATION.json').read_bytes())['git_blob']=='a5ab90cfea1e1b5887b5b217e991a628b1da0bbc'
assert prior_auth['fail_checks']==0 and prior_auth['accepted_count']==len(prior_rows)==2
for dependency,row in zip(pr0['pending_dependencies'],prior_rows):
 assert dependency['module']==row['module'] and dependency['source']==row['source']
 assert row['authentication']==pin((prior/'AUTHENTICATION.json').read_bytes())
 outcome=next(x for x in prior_auth['source_outcomes'] if x['module']==row['module'])
 assert outcome['status']=='PASS' and outcome['adoptable_object'] and outcome['result']==row['process'] and outcome['object']==row['object']
 assert all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in outcome['printed_axioms'])
rows=copy.deepcopy(pr0['accepted_rows'])+copy.deepcopy(prior_rows);subjects=pr0['subjects'];assert len(rows)==len({x['module'] for x in rows})==28
assert [x['source']['git_blob'] for x in subjects]==['6d8da7e2c6cc366cfe1d6330c8fe073fb577c930','53434ddcaba491ce411ee916a64e944503829c8b']
subject_names=[x['module'] for x in subjects];original_names=[x['module'] for x in rows]
assert len(set(original_names+subject_names))==30
graph=pr0['complete_import_map'];assert set(graph)==set(original_names+subject_names)
for x in rows:
 p=Path(x['path']);assert pin(p.read_bytes())==x['object'] and p.stat().st_mode&0o777==0o444
 assert x['read_only'] is True
 if x['module'] in texts:
  s=texts[x['module']]['pin'];assert x.get('source',{}).get('sha256',x.get('source_sha256'))==s['sha256']
  assert graph[x['module']]==re.findall(r'^import (\S+)',texts[x['module']]['source_text'],re.M)
for order in [pr0['dependency_order'],original_names+subject_names]:
 assert len(order)==len(set(order))==30 and set(order)==set(graph)
 seen=set()
 for name in order:
  assert all(d=='Std' or d in seen for d in graph[name]),('order',name)
  seen.add(name)
assert not any(n.endswith(('.Terminal73TwoCell','.Terminal73TripleMinimalFinite','.Terminal73TripleMinimalActual')) for n in graph)
for x in subjects:
 b=Path(x['path']).read_bytes();assert pin(b)==x['source']==texts[x['module']]['pin']
 assert re.findall(r'^import (\S+)',b.decode(),re.M)==graph[x['module']]
 assert 'set_option maxHeartbeats 8000000' in b.decode() and 'set_option maxRecDepth 10000' in b.decode()
 assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',b.decode())
 ps=[v for v in pr0['prints'] if v['module']==x['module']]
 assert [v['command'] for v in ps]==re.findall(r'^#print axioms .+$',b.decode(),re.M)
 assert len(ps)==(9 if x['module'].endswith('Algebra') else 1)
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
  assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert [x for x in api['prints'] if x['module'] in subject_names]==pr0['prints'] and sum(len([v for v in pr0['prints'] if v['module']==x['module']]) for x in subjects)==10
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-return-six-small-seventh-v1'
scope={'subjects':2,'original_imports':28,'total_modules':30,'prints':10,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['scope']=scope
cfg['authorization']={'text':'Standing authorization for the new unheld SmallSeventh pair after complete1062-check author source/interface closure and genuine SmallTail original acceptance. Only these two subjects compile; all28 accepted originals are restored through exact read-only links under unchanged1200s/6GiB/one-thread limits. Closed6481 remains outside this batch.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':[v['name'] for v in pr0['prints'] if v['module']==x['module']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in graph[x['module']] if d in subject_names]} for x in subjects]
cfg['excluded']=['interrupted1f12 and blocked761c','held manager420 sources','Root-reserved source invocations','accepted recompilation']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
assert pin((P/'AGENTS_CURRENT.md').read_bytes())==cfg['policy']
imp={'schema':'p196-return-six-small-seventh-originals-v1','status':'EXACT_28_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'complete_original_rows_preserved':True}}
pr=copy.deepcopy(pr0);pr.update(schema='p196-return-six-small-seventh-current-projection-v1',status='EXACT_28_ACCEPTED_ORIGINALS_READY',scope={'subjects':2,'pending_imports':0,'accepted_originals':28,'modules':30,'audits':10},accepted_rows=rows,pending_dependencies=[],dependency_order=original_names+subject_names)
old=(P/'run_local_phase5_six_eight_fourth_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth"','actual_continuation/return_six_small_seventh"'),('local_phase5_six_eight_fourth_attempt01','local_return_six_small_seventh_attempt01'),('p196-local-phase5-six-eight-fourth-','p196-local-return-six-small-seventh-'),('EXACT_80_ORIGINALS_INSTALLED_READ_ONLY','EXACT_28_ORIGINALS_INSTALLED_READ_ONLY'),('==80','==28'),('==12','==10')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
assert 'len(passed)==2' in new and 'len(config["sources"])==2' in new
assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp)
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:
 write(B/('SMALL_TAIL_'+f),(prior/f).read_bytes())
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:
 write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_ORDER_INVERSE.json',{'before':h['native_projection'],'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]],'all_prior26_original_rows_exact':rows[:26]==pr0['accepted_rows'],'newly_accepted_small_tail_rows_exact':rows[26:]==prior_rows})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_six_small_seventh_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes()),'scope':scope}))
