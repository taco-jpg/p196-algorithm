from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3'
B=R/'runtime_pending/actual_continuation/phase5_eight_low_fourth'
A=R/'frontier_pending/phase5_eight_low_fourth/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='2e6d0829a80c7ee59a8cc1936d8b503b8e4d27c3'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('NATIVE_SCOPE.json','native_scope')]:assert pin((A/f).read_bytes())==h[k]
assert pin((A/'COMPARISON.json').read_bytes())==h['comparison']
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==355 and cmp['failed']==0
AM=R/'frontier_pending/phase5_six_one_six_fifth/packet/metadata/eight_low_norm'
am=read(AM/'AMENDMENT.json');assert am['old_api']==h['api'] and pin((AM/'API.json').read_bytes())==am['current_api']
assert am['current_api']['git_blob']=='a7a6acecf4139c3d6d83030aaf386bddcfab347c'
assert pin((AM/'SOURCE_INDEX.json').read_bytes())==am['current_source_index'] and am['current_source_index']['git_blob']=='582eb40d73d8444ea9eb1b1fe6f5ad0ad27ff0fa'
api_before=read(A/'API.json');api_expected=copy.deepcopy(api_before);change=am['changes'][0]
assert change['path']=='API.called.norm'
i=next(i for i,x in enumerate(api_expected['called']) if x['name']=='norm' and x['module']=='P196.W20ScalarT240.Spec')
assert api_expected['called'][i]==change['before'];api_expected['called'][i]=change['after'];assert api_expected==read(AM/'API.json')
si=read(A/'SOURCE_INDEX.json');assert si['api']==am['changes'][1]['before'];si['api']=am['changes'][1]['after'];assert si==read(AM/'SOURCE_INDEX.json')
api=read(AM/'API.json');assert api['counts']=={'own':23,'called':23,'whole_sources':10,'prints':7}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['7a3511e8ba4e193ef10f4f468e75c2afcb11dbf0','10fc7cc37932ad432ca1a48624e5d6443f72b760']
assert ns['subject_count']==2 and ns['print_count']==7
assert 'P196.W20ScalarT240.MovingColumnDualTrap' not in mods

g={};pool={};histories=[]
for name in ['phase5_six_eight_fourth_actual_repair']:
    q=R/'runtime_pending/actual_continuation'/name;g.update(read(q/'PROJECTION.json')['complete_import_map'])
    assert read(q/'AUTHENTICATION.json')['fail_checks']==0
    for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row
    histories.append({'base':str(q),'projection':pin((q/'PROJECTION.json').read_bytes()),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((q/'AUTHENTICATION.json').read_bytes())})
for x in texts.values():
    imports=re.findall(r'^import (\S+)',x['source_text'],re.M)
    if x['module'] in g:assert g[x['module']]==imports
    else:g[x['module']]=imports
rebindings=[];current_apis=[]
for module,name,sha in [
    ('P196.W20ScalarT240.Terminal5SixEightFourthAlgebra','phase5_six_eight_fourth_repair3','c9769818816a129f3a4735bcb6a32296b822686d'),
    ('P196.W20ScalarT240.Terminal5SixEightFourthActual','phase5_six_eight_fourth_actual_repair','8eec0fa71c5fd6459853279b8ba18e9cd68490bb')]:
    q=R/'frontier_pending'/name/'packet';ca=read(q/'API.json')
    whole=next(x for x in ca['whole_sources'] if x['module']==module)
    assert pin(whole['source_text'].encode())==whole['pin']==pool[module]['source'] and whole['pin']['git_blob']==sha
    assert re.findall(r'^import (\S+)',whole['source_text'],re.M)==g[module]
    exact=[]
    for call in [x for x in api['called'] if x['module']==module]:
        now=next(x for x in ca['own'] if x['module']==module and x['name']==call['name'])
        s=now['span'];assert whole['source_text'][s['char_start']:s['char_end']]==now['full']
        assert now['type']==call['type'] and pin(now['type'].encode())==now['type_pin']==call['type_pin']
        if call['name']=='EightProfile':assert now['full']==call['full']
        exact.append({'name':call['name'],'type':call['type_pin'],'before_full':call['full_pin'],'current_full':now['full_pin']})
    assert len(exact)==(1 if module.endswith('Algebra') else 2)
    rebindings.append({'module':module,'historical_author_source':texts[module]['pin'],'accepted_current_source':whole['pin'],'current_api':pin((q/'API.json').read_bytes()),'whole_inverse':pin((q/'INVERSE.json').read_bytes()),'exact_called_interfaces':exact,'historical_author_packet_unchanged':True,'accepted_source_replays':0})
    current_apis.append((name,q))

for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==next(z['pin'] for z in h['sources'] if z['module']==x['module'])==texts[x['module']]['pin']
    assert source==(A/texts[x['module']]['path']).read_bytes()
    imports=re.findall(r'^import (\S+)',source.decode(),re.M);assert imports==[d['module'] for d in x['imports']];g[x['module']]=imports
    assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==[p['selector'] for p in x['prints']]
    assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
seen=set();order=[]
def visit(m):
    if m=='Std' or m in seen:return
    assert m in g,m
    seen.add(m)
    for d in g[m]:visit(d)
    order.append(m)
for m in mods:visit(m)
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==82 and len(order)==84
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts and row['module'] not in [x['module'] for x in rebindings]:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':82,'total_modules':84,'prints':7,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-eight-low-fourth-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the exact first EightLow Algebra and Actual originals after355 source/interface checks. The metadata-only norm signature amendment preserves every source. Historical22bb/9d2 references are explicitly rebound to acceptedc976/8eec with exact called types; all82 accepted originals are restore-only. Unchanged1200s/6GiB/one-thread limits.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'selected_original_histories':histories,'provider_rebindings':rebindings,'metadata_amendment':pin((AM/'AMENDMENT.json').read_bytes()),'current_source_api':am['current_api'],'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':'NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase5-eight-low-fourth-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_scope'],'provider_rebindings':rebindings}
imp={'schema':'p196-phase5-eight-low-fourth-originals-v1','status':'EXACT_82_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':histories}}
old=(P/'run_local_phase5_six_eight_fourth_repair3_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair3"','actual_continuation/phase5_eight_low_fourth"'),('local_phase5_six_eight_fourth_repair3_attempt01','local_phase5_eight_low_fourth_attempt01'),('p196-local-phase5-six-eight-fourth-repair3-','p196-local-phase5-eight-low-fourth-'),('EXACT_80_ORIGINALS','EXACT_82_ORIGINALS'),('==80','==82'),('sum(len(s["prints"]) for s in config["sources"])==12','sum(len(s["prints"]) for s in config["sources"])==7'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for name,q in current_apis:
    for f in ['API.json','INVERSE.json']:write(B/(name+'_'+f),(q/f).read_bytes())
for f in ['AMENDMENT.json','API.json','SOURCE_INDEX.json']:write(B/('AUTHOR_CURRENT_'+f),(AM/f).read_bytes())
dump(B/'CURRENT_PROVIDER_BINDINGS.json',rebindings)
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase5_eight_low_fourth_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
