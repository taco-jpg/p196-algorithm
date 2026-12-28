from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_context_successor'
B=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_actual_repair'
A=R/'frontier_pending/phase5_six_one_six_fifth_actual_repair/packet'
T=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_actual_repair'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Inspect existing preparation instead of repeating.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='babf3126037bfa24cdf8fffef21d5a3e8d51adb4'
for f,k in [('INDEX.json','complete_index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse'),('SOURCE_INDEX.json','source_index')]:assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json');assert len(idx['files'])==30
for row in idx['files']:assert pin((A/row['path']).read_bytes())=={k:row[k] for k in ['git_blob','bytes','sha256']}
cmp=read(A/'COMPARISON.json');assert cmp['pass']==517 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':22,'called':27,'whole_sources':12,'prints':3}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
oldown={(x['module'],x['name']):x for x in read(P/'AUTHOR_API.json')['own']}
for x in api['own']:
 y=oldown[x['module'],x['name']];assert x['type']==y['type']
 if x['name']!='six_last_data':assert x['full']==y['full']
ns=read(A/'NATIVE_SCOPE.json');cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json')
auth=read(P/'AUTHENTICATION.json');accepted=read(P/'ACCEPTED_ORIGINALS.json')
attempt=P/'local_phase5_six_one_six_fifth_context_successor_attempt01';prior=read(attempt/'RESULT.json')
assert ns['scope']=={'new_sources':1,'retained_originals':83,'total_modules':84,'prints':3,'accepted_source_compiles':0,'original_endpoint_requests':0}
assert auth['fail_checks']==0 and auth['accepted_count']==1 and [x['status'] for x in prior['results']]==['PASS','FAILURE']
assert prior['results'][1]['object'] is None and prior['results'][1]['result_pin']==ns['prior_failure']==h['observed_result']
assert prior['results'][1]['stdout']==h['observed_stdout']
assert len(accepted)==1 and accepted[0]['source']==cfg0['sources'][0]['pin']==h['accepted_algebra']
assert accepted[0]['source']['git_blob']=='55b45ac00c5e6e39e1d5cd4da8c77f29dbaeab8b'
assert accepted[0]['process']==prior['results'][0]['result_pin'] and accepted[0]['object']==prior['results'][0]['object']
assert accepted[0]['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
assert pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())==h['accepted_algebra_rows']
rows=copy.deepcopy(imp0['installed'])+copy.deepcopy(accepted)
author_imports=read(A/'IMPORTS.json');assert pin((A/'IMPORTS.json').read_bytes())==h['retained_originals']==ns['retained_imports']
assert author_imports['installed']==rows and len(rows)==len({x['module'] for x in rows})==83
for row in rows:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
assert len(ns['subjects'])==1;x=ns['subjects'][0]
assert x['pin']['git_blob']=='0e5e1199be6fa6ccb880185f4f44d017bf249f2f'
order=pr0['dependency_order'];g=pr0['complete_import_map']
assert len(order)==len(set(order))==84 and order[-1]==x['module'] and ns['order']==[x['module']]
assert set(order[:-1])=={r['module'] for r in rows}
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
raw=Path(x['source_path']).read_bytes();assert pin(raw)==x['pin']==texts[x['module']]['pin']
assert re.findall(r'^import (\S+)',raw.decode(),re.M)==g[x['module']]==[z['module'] for z in x['imports']]
for z in x['imports']:assert {r['module']:r for r in rows}[z['module']]['source']==z['pin']
assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
assert [p['selector'] for p in x['prints']]==cfg0['sources'][1]['prints']
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
inv=read(A/'INVERSE.json');before=inv['before_source'];after=inv['after_source']
assert pin(before.encode())==inv['before']==cfg0['sources'][1]['pin'] and pin(after.encode())==inv['after']==x['pin']
assert before.encode()==(attempt/'source_1/SOURCE.lean.txt').read_bytes()
fwd=before
for e in inv['operations']:
 assert fwd.count(e['before'])==1;fwd=fwd.replace(e['before'],e['after'])
back=after
for e in reversed(inv['operations']):
 assert back.count(e['after'])==1;back=back.replace(e['after'],e['before'])
assert fwd==after and back==before
assert shutil.disk_usage(R).free>=120*1024*1024
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-one-six-fifth-actual-repair-v1'
cfg['scope']={'subjects':1,'original_imports':83,'total_modules':84,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['authorization']={'text':'Standing authorization for this exact Actual proof repair after complete author source/interface closure. Only private six_last_data changes. Accepted 55b45 Algebra and all 82 earlier originals remain restore-only; failed e8f and its three rejected sorryAx audits are retained.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'source_inverse':h['whole_inverse'],'scope':cfg['scope'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((attempt/'RESULT.json').read_bytes())}
cfg['sources']=[copy.deepcopy(cfg0['sources'][1])];cfg['sources'][0].update(source_file=x['source_path'],pin=x['pin'],prior_status=x['status'],depends_on_subjects=[])
assert cfg['limits']==cfg0['limits']==ns['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr=copy.deepcopy(pr0);pr.update(schema='p196-phase5-six-one-six-fifth-actual-repair-current-projection-v1',scope=cfg['scope'],accepted_rows=rows,source_scope=h['native_scope'],prior_original_source=cfg['authorization']['prior_original_global_result'])
imp=copy.deepcopy(author_imports);imp.update(schema='p196-phase5-six-one-six-fifth-actual-repair-originals-v1',status='EXACT_83_ORIGINALS_INSTALLED_READ_ONLY')
old=(T/'run_local_phase5_six_eight_fourth_actual_repair_once.py').read_text();new=old
ed=[('phase5_six_eight_fourth_actual_repair','phase5_six_one_six_fifth_actual_repair'),('p196-local-phase5-six-eight-fourth-actual-repair-','p196-local-phase5-six-one-six-fifth-actual-repair-'),('EXACT_81_ORIGINALS_INSTALLED_READ_ONLY','EXACT_83_ORIGINALS_INSTALLED_READ_ONLY'),('len(hydration["installed"])==81','len(hydration["installed"])==83'),('len({r["module"] for r in hydration["installed"]})==81','len({r["module"] for r in hydration["installed"]})==83'),('len(list(objects.rglob("*.olean")))==81','len(list(objects.rglob("*.olean")))==83')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json','IMPORTS.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'IMPORTS_INVERSE.json',{'before':pin((P/'IMPORTS.json').read_bytes()),'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':imp0,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'template_path':str(T/'run_local_phase5_six_eight_fourth_actual_repair_once.py'),'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_one_six_fifth_actual_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
