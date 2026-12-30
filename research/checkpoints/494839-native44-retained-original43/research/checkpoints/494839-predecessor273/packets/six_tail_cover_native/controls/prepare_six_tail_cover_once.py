from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
assert Path(__file__).suffix=='.py','Incomplete preparation draft must not execute.'
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
A=R/'semantic_pending/return_five_six_trap/six_tail_cover_current/packet';P=D/'phase11_final_consumers';B=D/'six_tail_cover'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
def source_sha(row):return row.get('source',{}).get('sha256',row.get('source_sha256'))
assert not B.exists(),'Reconcile existing preparation before a new action.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='2f0f7a01771399ef48bfccdb79f20e50ef17ed5e'
author_files={'INDEX.json':'index','COMPLETE_API.json':'api','COMPARISON.json':'comparison','NATIVE_PROJECTION.json':'native_projection','ALGEBRA_NATIVE_PROJECTION.json':'algebra_native_projection','CURRENT_IMPORT_OVERLAY.json':'overlay','REVIEW.json':'review'}
for f,k in author_files.items():assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json')['files'];assert isinstance(idx,dict) and len(idx)==31
for f,v in idx.items():assert pin((A/f).read_bytes())==v
cmp=read(A/'COMPARISON.json');assert (cmp['passed'],cmp['failed'])==(532,0)
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':20,'called':13,'whole_sources':13,'prints':18}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 t=texts[x['module']]['source_text'];s=x['span'];assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json');assert pr0['scope']==h['scope']=={'subjects':2,'pending_imports':0,'accepted_originals':90,'modules':92,'audits':18}
assert pr0['pending_dependencies']==[] and pr0['subjects']==h['subjects'];subjects=pr0['subjects'];mods=[x['module'] for x in subjects]
assert [x['source']['git_blob'] for x in subjects]==['a778500c8af228fd115c9c8af636c11d06b8d8ab','724cfee21aafad54e32cb16fb204c6a04d214bd6']
for c in D.glob('*/CONFIG.json'):assert not ({x['pin']['git_blob'] for x in read(c)['sources']}&{x['source']['git_blob'] for x in subjects}),('existing boundary',str(c))
known={};graph={};suppliers=[]
for name in ['phase11_selected_binder_repair','six_five_nine_closed','return_six_fourteen','return_six_fourteen_repair','six_bad_tail']:
 q=D/name;ab=(q/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab);rr=read(q/'ACCEPTED_ORIGINALS.json');imp=read(q/'IMPORTS.json')
 assert auth['fail_checks']==0 and auth['accepted_count']==len(rr) and rr
 for x in rr:
  z=next(v for v in auth['source_outcomes'] if v['module']==x['module'])
  assert z['status']=='PASS' and z['adoptable_object'] and z['result']==x['process'] and z['object']==x['object'] and x['authentication']==pin(ab)
  assert all(set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} for v in z['printed_axioms'])
 for x in imp['installed']+rr:
  if x['module'] in known:
   oldrow=known[x['module']];assert oldrow['object']==x['object'] and source_sha(oldrow)==source_sha(x)
  known[x['module']]=copy.deepcopy(x)
 for m,deps in read(q/'PROJECTION.json')['complete_import_map'].items():
  if m in graph:assert graph[m]==deps
  graph[m]=deps
 suppliers.append({'name':name,'authentication':pin(ab),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'original_imports':pin((q/'IMPORTS.json').read_bytes())})
for i,s in enumerate(subjects):
 raw=Path(s['path']).read_bytes();assert pin(raw)==s['source']==texts[s['module']]['pin']
 graph[s['module']]=re.findall(r'^import (\S+)',raw.decode(),re.M)
 prints=[x for x in api['prints'] if x['module']==s['module']]
 assert len(prints)==[14,4][i] and [x['command'] for x in prints]==re.findall(r'^#print axioms .+$',raw.decode(),re.M)
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',raw.decode())
 assert 'set_option maxHeartbeats 8000000' in raw.decode() and 'set_option maxRecDepth 10000' in raw.decode()
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*s['module'].split('.')).with_suffix('.olean')).exists()
order=pr0['dependency_order'];assert len(order)==len(set(order))==92 and set(order)==set(pr0['complete_import_map'])
assert {m:graph[m] for m in order}==pr0['complete_import_map']
oldorder=[m for m in order if m not in mods];order=oldorder+mods
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
author={x['module']:x for x in pr0['accepted_rows']};assert len(author)==90 and set(author)==set(oldorder)
rows=[];bindings=[]
for m in oldorder:
 x=author[m];y=known[m];assert x['object']==y['object'] and source_sha(x)==source_sha(y) and source_sha(y)
 for k in ['process','authentication','stdout','compressed']:
  if k in x and k in y:assert x[k]==y[k]
 if 'retained_original_row' in x and 'retained_original_row' in y:assert x['retained_original_row']==y['retained_original_row']
 a=Path(x['path']);b=Path(y['path']);assert pin(a.read_bytes())==pin(b.read_bytes())==y['object'] and b.stat().st_mode&0o777==0o444 and y['read_only']
 if m in texts:assert source_sha(y)==texts[m]['pin']['sha256'] and graph[m]==re.findall(r'^import (\S+)',texts[m]['source_text'],re.M)
 rows.append(copy.deepcopy(y));bindings.append({'module':m,'author_path':str(a),'runtime_path':str(b),'object':x['object'],'full_bytes_verified':True})
assert api['prints']==pr0['prints']
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);scope={'subjects':2,'original_imports':90,'total_modules':92,'prints':18,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-six-tail-cover-v1',scope=scope)
cfg['authorization']={'text':'Standing first-native authorization for unchanged TailCover Algebra and Actual after complete532-check source/interface closure and genuine acceptance of all former pending imports. All90 exact originals are restore-only; limits unchanged.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'accepted_suppliers':suppliers}
cfg['sources']=[{'module':s['module'],'source_file':s['path'],'pin':s['source'],'prints':[x['name'] for x in pr0['prints'] if x['module']==s['module']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[m for m in graph[s['module']] if m in mods]} for s in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and pr0['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
cfg['excluded']=['held manager420 subjects','Root-reserved native subjects','accepted source recompilation','interrupted1f12 and blocked761c','uninvoked downstream ThreeTwelve and Final consumers']
imp={'schema':'p196-six-tail-cover-originals-v1','status':'EXACT_90_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'author_path_alias_bindings':bindings,'accepted_suppliers':suppliers}}
pr=copy.deepcopy(pr0);pr.update(status='EXACT_90_ACCEPTED_ORIGINALS_READY',accepted_rows=rows,dependency_order=order)
old=(P/'run_local_phase11_final_consumers_once.py').read_text();new=old
ed=[('phase11_final_consumers','six_tail_cover'),('phase11-final-consumers','six-tail-cover'),('EXACT_116_ORIGINALS_INSTALLED_READ_ONLY','EXACT_90_ORIGINALS_INSTALLED_READ_ONLY'),('==116','==90'),('sum(len(s["prints"]) for s in config["sources"])==11','sum(len(s["prints"]) for s in config["sources"])==18')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new);assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json']+list(author_files):write(B/('AUTHOR_'+f),(A/f).read_bytes())
for item in suppliers:
 for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('SUPPLIER_'+item['name']+'_'+f),(D/item['name']/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':h['native_projection'],'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_six_tail_cover_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes())}))
