from pathlib import Path
import copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/phase5_ten_port';B=R/'runtime_pending/actual_continuation/phase11_one_second';A=R/'frontier_pending/phase11_one_second/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='c8723c72fc6c278593d6fb385d0b47d3b2226a07'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('COMPARISON.json','comparison')]:assert pin((A/f).read_bytes())==h[k]
index=read(A/'INDEX.json')
for x in index['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==161 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':11,'called':10,'whole_sources':8,'prints':7}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body'];assert pin(x['full'].encode())==x['full_pin']
subjects=h['sources'];mods=[x['module'] for x in subjects];assert [x['pin']['git_blob'] for x in subjects]==['173c290f76b4f5025a0366b1c841aa2f8ffda03d','55b4f6e870c2764e90cda1315f966363c9ffadd7']
priorpr=read(P/'PROJECTION.json');g=dict(priorpr['complete_import_map']);pool={x['module']:x for x in read(P/'IMPORTS.json')['installed']}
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
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==26 and len(order)==28
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for x in rows:
 p=Path(x['path']);assert pin(p.read_bytes())==x['object'] and p.stat().st_mode&0o222==0
 if x['module'] in texts:
  expected=x.get('source');assert texts[x['module']]['pin']==expected if expected else texts[x['module']]['pin']['sha256']==x['source_sha256']
assert shutil.disk_usage(R).free>=256*1024*1024+sum(x['object']['bytes'] for x in rows)
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);scope={'subjects':2,'original_imports':26,'total_modules':28,'prints':7,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['schema']='p196-local-phase11-one-second-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root selects the complete reviewed phase11 shared pair for its sole first native invocations. Complete161 source/API checks are bound. Exactly26 accepted originals are reused without compilation. All held and Root-reserved subjects are excluded.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':pin((A/'NATIVE_SCOPE.json').read_bytes()),'source_comparison':h['comparison'],'selected_original_predecessor':pin((P/'IMPORTS.json').read_bytes()),'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':str(A/x['path']),'pin':x['pin'],'prints':x['prints'],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in x['imports'] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase11-one-second-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':cfg['authorization']['source_scope']}
imp={'schema':'p196-phase11-one-second-originals-v1','status':'EXACT_26_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'previous_inventory':pin((P/'IMPORTS.json').read_bytes()),'previous_projection':pin((P/'PROJECTION.json').read_bytes())}}
old=(P/'run_local_phase5_ten_port_once.py').read_text();new=old;ed=[('actual_continuation/phase5_ten_port"','actual_continuation/phase11_one_second"'),('local_phase5_ten_port_attempt01','local_phase11_one_second_attempt01'),('p196-local-phase5-ten-port-','p196-local-phase11-one-second-'),('EXACT_31_ORIGINALS','EXACT_26_ORIGINALS'),('==31','==26'),('==10','==7')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old and 'dependency_order"][:-2]' in new
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase11_one_second_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
