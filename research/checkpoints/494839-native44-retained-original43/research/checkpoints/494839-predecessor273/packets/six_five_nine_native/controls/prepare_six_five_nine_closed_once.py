from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
A=R/'semantic_pending/return_five_six_trap/six_five_nine_current/packet'
P=D/'return_six_small_seventh_closed';B=D/'six_five_nine_closed'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
def source_sha(row):return row.get('source',{}).get('sha256',row.get('source_sha256'))
assert not B.exists(),'Reconcile any existing preparation before a new action.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='a1f416f9090e94c5ec66ab4c0fd5103a976e0628'
idx=read(A/'INDEX.json')['files'];assert isinstance(idx,dict) and len(idx)==24
for f,v in idx.items():assert pin((A/f).read_bytes())==v
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('CURRENT_IMPORT_OVERLAY.json','overlay'),('REVIEW.json','review')]:assert pin((A/f).read_bytes())==h[k]
cmp=read(A/'COMPARISON.json');assert (cmp['passed'],cmp['failed'])==(287,0)
api=read(A/'COMPLETE_API.json');assert api['counts']=={k:v for k,v in h['counts'].items() if k!='files'}=={'own':2,'called':7,'whole_sources':9,'prints':2}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 t=texts[x['module']]['source_text'];s=x['span']
 assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json');assert pr0['scope']==h['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':95,'modules':96,'audits':2}
assert pr0['pending_dependencies']==[]
subject=pr0['subject'];assert subject==h['subject'] and subject['source']['git_blob']=='f04679e41eb05c040498318330a3d84206afe9ea'
raw=Path(subject['path']).read_bytes();assert pin(raw)==subject['source']==texts[subject['module']]['pin']
for c in D.glob('*/CONFIG.json'):
 assert all(x['pin']['git_blob']!=subject['source']['git_blob'] for x in read(c)['sources']),('existing source boundary requires reconciliation',str(c))
known={};graph={};suppliers=[]
for name in ['low_nine_profiles_repair','six_five','phase5_eight_low_fourth']:
 q=D/name;ab=(q/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab);rr=read(q/'ACCEPTED_ORIGINALS.json');imp=read(q/'IMPORTS.json')
 assert auth['fail_checks']==0 and auth['accepted_count']==len(rr) and rr
 for x in rr:
  z=next(v for v in auth['source_outcomes'] if v['module']==x['module'])
  assert z['status']=='PASS' and z['adoptable_object'] and z['result']==x['process'] and z['object']==x['object'] and x['authentication']==pin(ab)
  assert all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in z['printed_axioms'])
 for x in imp['installed']+rr:
  if x['module'] in known:
   prior=known[x['module']];assert prior['object']==x['object'] and source_sha(prior)==source_sha(x)
  known[x['module']]=copy.deepcopy(x)
 for m,deps in read(q/'PROJECTION.json')['complete_import_map'].items():
  if m in graph:assert graph[m]==deps
  graph[m]=deps
 suppliers.append({'name':name,'authentication':pin(ab),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'original_imports':pin((q/'IMPORTS.json').read_bytes())})
graph[subject['module']]=re.findall(r'^import (\S+)',raw.decode(),re.M)
order=pr0['dependency_order'];assert len(order)==len(set(order))==96 and order[-1]==subject['module'] and set(order)==set(pr0['complete_import_map'])
assert {m:graph[m] for m in order}==pr0['complete_import_map']
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
author={x['module']:x for x in pr0['accepted_rows']};assert len(author)==95 and set(author)==set(order[:-1])
rows=[];bindings=[]
for m in order[:-1]:
 x=author[m];y=known[m];assert x['object']==y['object'] and source_sha(x)==source_sha(y) and source_sha(y)
 for k in ['process','authentication','stdout','compressed']:
  if k in x and k in y:assert x[k]==y[k]
 if 'retained_original_row' in x and 'retained_original_row' in y:assert x['retained_original_row']==y['retained_original_row']
 a=Path(x['path']);b=Path(y['path']);assert pin(a.read_bytes())==pin(b.read_bytes())==x['object'] and b.stat().st_mode&0o777==0o444 and y['read_only']
 if m in texts:
  assert source_sha(y)==texts[m]['pin']['sha256'] and graph[m]==re.findall(r'^import (\S+)',texts[m]['source_text'],re.M)
 rows.append(copy.deepcopy(y));bindings.append({'module':m,'author_path':str(a),'runtime_path':str(b),'author_mode':a.stat().st_mode&0o777,'runtime_mode':b.stat().st_mode&0o777,'object':x['object'],'complete_bytes_verified':True})
assert api['prints']==pr0['prints'] and [x['command'] for x in pr0['prints']]==re.findall(r'^#print axioms .+$',raw.decode(),re.M)
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',raw.decode())
assert 'set_option maxHeartbeats 8000000' in raw.decode() and 'set_option maxRecDepth 10000' in raw.decode()
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0)
scope={'subjects':1,'original_imports':95,'total_modules':96,'prints':2,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-six-five-nine-closed-v1',scope=scope)
cfg['authorization']={'text':'Standing first-native authorization for unchanged unheld f04679 after complete287-check source/interface and exact accepted-import closure. Only this new module compiles; all95 originals remain restore-only.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'accepted_suppliers':suppliers}
cfg['sources']=[{'module':subject['module'],'source_file':subject['path'],'pin':subject['source'],'prints':[x['name'] for x in pr0['prints']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and pr0['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
imp={'schema':'p196-six-five-nine-closed-originals-v1','status':'EXACT_95_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'author_path_alias_bindings':bindings,'accepted_suppliers':suppliers}}
pr=copy.deepcopy(pr0);pr.update(status='EXACT_95_ACCEPTED_ORIGINALS_READY',accepted_rows=rows)
old=(P/'run_local_return_six_small_seventh_closed_once.py').read_text();new=old
ed=[('return_six_small_seventh_closed','six_five_nine_closed'),('return-six-small-seventh-closed','six-five-nine-closed'),('sum(len(s["prints"]) for s in config["sources"])==1','sum(len(s["prints"]) for s in config["sources"])==2')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new);assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','CURRENT_IMPORT_OVERLAY.json','REVIEW.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for item in suppliers:
 for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('SUPPLIER_'+item['name']+'_'+f),(D/item['name']/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':h['native_projection'],'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_six_five_nine_closed_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes()),'scope':scope}))
