from pathlib import Path
import copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/phase5_three_one';B=R/'runtime_pending/actual_continuation/return_three_reduced';A=R/'frontier_pending/fifth_three_return_three_reduced/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='a841c8b3733792796ec5b8bea123ae71acf5350b'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('COMPARISON.json','comparison')]:assert pin((A/f).read_bytes())==h[k]
index=read(A/'INDEX.json')
for x in index['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==102 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':3,'called':10,'whole':8,'prints':2}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body'];assert pin(x['full'].encode())==x['full_pin']
subjects=[h['source']];mods=[x['module'] for x in subjects];assert [x['pin']['git_blob'] for x in subjects]==['07c7b44776ecddd53ec3a04dd3a2f3ef6434fbd6']
g={};pool={};origin_histories=[]
for name in ['return_three_survivor_fifth_repair']:
 q=R/'runtime_pending/actual_continuation'/name;g.update(read(q/'PROJECTION.json')['complete_import_map'])
 for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
  if row['module'] in pool:assert pool[row['module']]['object']==row['object']
  pool[row['module']]=row
 origin_histories.append({'base':str(q),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((q/'AUTHENTICATION.json').read_bytes())})
for checkpoint in ['CP248','CP249','CP250','CP251']:
 hp=R/('runtime_pending/'+('checkpoint'+checkpoint[2:] if checkpoint in ['CP250','CP251'] else 'checkpoint249')+'/ROOT_'+checkpoint+'_ORIGINAL_HYDRATION.json');hyd=read(hp)
 assert hyd['compiler_invocations']==hyd['accepted_replays']==0
 for row in hyd['installed']:
  if row['module'] in pool:assert pool[row['module']]['object']==row['object']
  pool[row['module']]=row;g[row['module']]=row['imports']
 origin_histories.append({'root_hydration':pin(hp.read_bytes()),'path':str(hp)})
for x in subjects:
 source=(A/x['path']).read_text();assert pin(source.encode())==x['pin']==texts[x['module']]['pin']
 assert re.findall(r'^import (\S+)',source,re.M)==x['imports'];g[x['module']]=x['imports']
 assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==x['prints']
 for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
seen=set();order=[]
def visit(m):
 if m=='Std' or m in seen:return
 assert m in g,m
 seen.add(m)
 for d in g[m]:visit(d)
 order.append(m)
for m in mods:visit(m)
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==69 and len(order)==70
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
provider_bindings=[]
for x in rows:
 p=Path(x['path']);assert pin(p.read_bytes())==x['object'] and p.stat().st_mode&0o222==0
 if x['module'] in texts:
  expected=x.get('source'); historical=texts[x['module']]
  if expected and historical['pin']!=expected:
   assert historical['pin']['git_blob']=='77976856801ec9a50218d7ee1eee838ffbe0f2c2' and expected['git_blob']=='910db9ee41a80b7ff79a3a884f34ab949f37d505'
   Q=R/'frontier_pending/fifth_three_survivor_fifth_repair/packet';iv=read(Q/'INVERSE.json');current_api=read(Q/'API.json');qh=read(Q/'HANDOFF.json')
   assert pin((Q/'API.json').read_bytes())==qh['api'] and pin((Q/'INVERSE.json').read_bytes())==qh['inverse']
   assert historical['source_text']==iv['original_complete_source'] and historical['pin']==iv['original_source'] and expected==iv['current_source']
   assert len(iv['operations'])==1
   op=iv['operations'][0];st=historical['source_text'];assert st[op['old_char_start']:op['old_char_end']]==op['before']
   now=st[:op['old_char_start']]+op['after']+st[op['old_char_end']:]
   assert now==iv['current_complete_source'] and pin(now.encode())==expected
   called=[]
   for rec in api['called']:
    if rec['module']==x['module']:
     cur=next(y for y in current_api['own'] if y['module']==rec['module'] and y['qualified_name']==rec['qualified_name'])
     assert cur['full']==rec['full'] and cur['type']==rec['type']
     called.append({'qualified_name':rec['qualified_name'],'full_pin':rec['full_pin'],'type_pin':rec['type_pin']})
   assert len(called)==1 and called[0]['qualified_name'].endswith('.FifthProfile')
   provider_bindings.append({'module':x['module'],'historical_source':historical['pin'],'current_accepted_source':expected,'current_original':x['process'],'complete_current_api':qh['api'],'whole_inverse':qh['inverse'],'unchanged_called_definitions':called})
  else:assert historical['pin']==expected if expected else historical['pin']['sha256']==x['source_sha256']
assert len(provider_bindings)==1
assert shutil.disk_usage(R).free>=128*1024*1024+sum(x['object']['bytes'] for x in rows)
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);scope={'subjects':1,'original_imports':69,'total_modules':70,'prints':2,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['schema']='p196-local-return-three-reduced-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root selects the current exact thin x3 Reduced consumer for its sole first native invocations. Complete102 current source/API checks bind the accepted Strong76aa and d1 providers. Exactly69 accepted originals are reused without compilation. All held and Root-reserved subjects are excluded.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':pin((A/'NATIVE_SCOPE.json').read_bytes()),'source_comparison':h['comparison'],'selected_original_histories':origin_histories,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':str(A/x['path']),'pin':x['pin'],'prints':x['prints'],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in x['imports'] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-return-three-reduced-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':cfg['authorization']['source_scope']}
imp={'schema':'p196-return-three-reduced-originals-v1','status':'EXACT_69_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':origin_histories,'current_provider':'Strong76aa/e6f and d1 originals accepted and raw verified'}}
old=(P/'run_local_phase5_three_one_once.py').read_text();new=old;ed=[('actual_continuation/phase5_three_one"', 'actual_continuation/return_three_reduced"'), ('local_phase5_three_one_attempt01', 'local_return_three_reduced_attempt01'), ('p196-local-phase5-three-one-', 'p196-local-return-three-reduced-'), ('EXACT_28_ORIGINALS', 'EXACT_69_ORIGINALS'), ('==28', '==69'), ('sum(len(s["prints"]) for s in config["sources"])==13', 'sum(len(s["prints"]) for s in config["sources"])==2'), ('len(config["sources"])==2', 'len(config["sources"])==1'), ('len(passed)==2', 'len(passed)==1'), ('dependency_order"][:-2]', 'dependency_order"][:-1]')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old and 'dependency_order"][:-1]' in new
B.mkdir();dump(B/'CURRENT_PROVIDER_BINDING.json',provider_bindings);dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_return_three_reduced_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
