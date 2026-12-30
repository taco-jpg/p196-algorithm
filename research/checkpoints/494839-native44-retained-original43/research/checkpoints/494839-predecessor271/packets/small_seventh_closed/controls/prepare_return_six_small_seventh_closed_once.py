from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
A=R/'semantic_pending/return_six_small_seventh/closed_accepted'
P=D/'return_six_small_seventh_actual';B=D/'return_six_small_seventh_closed'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='69fa18d0ca167c0c454d1dacfac7aa81effe67f3'
idx=read(A/'INDEX.json')['files']
for f,v in idx.items():assert pin((A/f).read_bytes())==v
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection')]:assert pin((A/f).read_bytes())==h[k]
cmp=read(A/'COMPARISON.json');assert (cmp['passed'],cmp['failed'])==(347,0)
api=read(A/'COMPLETE_API.json');assert api['counts']==h['counts']=={'own':3,'called':6,'whole_sources':6,'prints':1}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own_declarations']+api['called_declarations']:
 t=texts[x['module']]['source_text'];s=x['span']
 assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json');assert pr0['scope']==h['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':95,'modules':96,'audits':1}
assert pr0['pending_dependencies']==[] and len(pr0['subjects'])==1
subject=pr0['subjects'][0];assert subject==h['subject'] and subject['source']['git_blob']=='6481c187f715d049c979cabf74b81e04ee3b6391'
raw=Path(subject['path']).read_bytes();assert pin(raw)==subject['source']==texts[subject['module']]['pin']
old_api=read(D/'return_six_small_seventh/AUTHOR_COMPLETE_API.json')
old_own={x['name']:x for x in old_api['own'] if x['module']==subject['module']};assert len(old_own)==3
for x in api['own_declarations']:assert x['full']==old_own[x['name']]['full']
F=D/'phase5_six_one_six_closed_current'
rows=copy.deepcopy(read(F/'IMPORTS.json')['installed']);assert len(rows)==90
suppliers=[]
for name in ['phase5_six_one_six_closed_current','return_six_small_tail','return_six_small_seventh_algebra_repair','return_six_small_seventh_actual']:
 q=D/name;ab=(q/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab);rr=read(q/'ACCEPTED_ORIGINALS.json')
 assert auth['fail_checks']==0 and auth['accepted_count']==len(rr) and rr
 for x in rr:
  z=next(v for v in auth['source_outcomes'] if v['module']==x['module'])
  assert z['status']=='PASS' and z['adoptable_object'] and z['result']==x['process'] and z['object']==x['object']
  assert x['authentication']==pin(ab) and all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in z['printed_axioms'])
 rows+=copy.deepcopy(rr);suppliers.append({'name':name,'authentication':pin(ab),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes())})
assert len(rows)==len({x['module'] for x in rows})==95
by_module={x['module']:x for x in rows};bindings=[]
assert len(pr0['accepted_rows'])==95
for x in pr0['accepted_rows']:
 y=by_module[x['module']]
 assert {k for k in set(x)|set(y) if x.get(k)!=y.get(k)}<={'path','restoration_only'}
 assert {k:v for k,v in x.items() if k not in {'path','restoration_only'}}=={k:v for k,v in y.items() if k not in {'path','restoration_only'}}
 a=Path(x['path']);b=Path(y['path'])
 assert pin(a.read_bytes())==pin(b.read_bytes())==x['object'] and b.stat().st_mode&0o777==0o444 and y['read_only']
 bindings.append({'module':x['module'],'author_path':str(a),'runtime_path':str(b),'author_mode':a.stat().st_mode&0o777,'runtime_mode':b.stat().st_mode&0o777,'object':x['object'],'both_complete_bytes_verified':True,'runtime_original_row_preserved':True})
graph=copy.deepcopy(read(F/'PROJECTION.json')['complete_import_map'])
for m,ds in read(P/'PROJECTION.json')['complete_import_map'].items():
 if m in graph:assert graph[m]==ds
 graph[m]=ds
graph[subject['module']]=re.findall(r'^import (\S+)',raw.decode(),re.M)
assert graph==pr0['complete_import_map'] and len(graph)==96
order=pr0['dependency_order'];assert len(order)==len(set(order))==96 and order[-1]==subject['module'] and set(order)==set(graph)
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
rows=[by_module[m] for m in order[:-1]]
for x in rows:
 if x['module'] in texts:
  assert x.get('source',{}).get('sha256',x.get('source_sha256'))==texts[x['module']]['pin']['sha256']
  assert graph[x['module']]==re.findall(r'^import (\S+)',texts[x['module']]['source_text'],re.M)
assert api['prints']==pr0['prints'] and [x['command'] for x in pr0['prints']]==re.findall(r'^#print axioms .+$',raw.decode(),re.M)
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',raw.decode())
assert 'set_option maxHeartbeats 8000000' in raw.decode() and 'set_option maxRecDepth 10000' in raw.decode()
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
 assert not (R/folder/Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0)
scope={'subjects':1,'original_imports':95,'total_modules':96,'prints':1,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-return-six-small-seventh-closed-v1',scope=scope)
cfg['authorization']={'text':'Standing first-native authorization after complete347-check unchanged Closed interface closure and genuine supplier acceptance. Only Closed6481 compiles; all95 accepted imports remain restore-only.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'accepted_suppliers':suppliers}
cfg['sources']=[{'module':subject['module'],'source_file':subject['path'],'pin':subject['source'],'prints':[x['qualified_name'] for x in pr0['prints']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
cfg['excluded']=['interrupted1f12 and blocked761c','held manager420 subjects','Root-reserved native subjects','accepted source recompilation']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
imp={'schema':'p196-return-six-small-seventh-closed-originals-v1','status':'EXACT_95_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'all_runtime_original_rows_preserved':True,'author_path_alias_bindings':bindings,'accepted_suppliers':suppliers}}
pr=copy.deepcopy(pr0);pr.update(status='EXACT_95_ACCEPTED_ORIGINALS_READY',accepted_rows=rows)
old=(P/'run_local_return_six_small_seventh_actual_once.py').read_text();new=old
ed=[('return_six_small_seventh_actual','return_six_small_seventh_closed'),('return-six-small-seventh-actual','return-six-small-seventh-closed'),('EXACT_29_ORIGINALS_INSTALLED_READ_ONLY','EXACT_95_ORIGINALS_INSTALLED_READ_ONLY'),('==29','==95')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
inverse_paths=[f for f,p in idx.items() if p==h['inverse']];assert inverse_paths
write(B/'AUTHOR_UNCHANGED_SOURCE_INVERSE.json',(A/inverse_paths[0]).read_bytes())
for item in suppliers:
 for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('SUPPLIER_'+item['name']+'_'+f),(D/item['name']/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':h['native_projection'],'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_six_small_seventh_closed_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes()),'scope':scope}))
