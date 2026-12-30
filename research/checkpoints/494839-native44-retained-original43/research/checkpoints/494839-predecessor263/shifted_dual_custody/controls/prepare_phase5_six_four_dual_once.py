from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3'
B=R/'runtime_pending/actual_continuation/phase5_six_four_dual'
A=R/'frontier_pending/phase5_six_four_dual/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='7ad57310aeab99e2b2cf3bf7c693acb8a5cb484a'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('NATIVE_SCOPE.json','native_scope')]:assert pin((A/f).read_bytes())==h[k]
assert pin((A/'COMPARISON.json').read_bytes())==h['static']['comparison']
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==353 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':16,'called':30,'whole_sources':11,'prints':5}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['8cd1f60955da861be20a684a6ba09e900ad109be','d44d1a56d66e24f4ab0379e57d0a8e612d61eaf7']
assert ns['subject_count']==2 and ns['print_count']==5
assert 'P196.W20ScalarT240.MovingColumnDualTrap' not in mods

g={};pool={};histories=[]
for name in ['phase5_six_eight_fourth_actual_repair','return_six_fourteen_repair','six_bad_tail']:
    q=R/'runtime_pending/actual_continuation'/name;g.update(read(q/'PROJECTION.json')['complete_import_map'])
    assert read(q/'AUTHENTICATION.json')['fail_checks']==0
    for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row
    histories.append({'base':str(q),'projection':pin((q/'PROJECTION.json').read_bytes()),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((q/'AUTHENTICATION.json').read_bytes())})
old_imports=R/'runtime_pending/outgoing_dual_bridge/IMPORTS.json'
assert pin(old_imports.read_bytes())['git_blob']=='5bc7deeb1b5b309076f2f0198aaa4db35002f651'
for row in read(old_imports)['installed']:
    if row['module'] in pool:assert pool[row['module']]['object']==row['object']
    pool[row['module']]=row
histories.append({'accepted_six_originals':pin(old_imports.read_bytes()),'path':str(old_imports)})
for x in texts.values():
    imports=re.findall(r'^import (\S+)',x['source_text'],re.M)
    if x['module'] in g:assert g[x['module']]==imports
    else:g[x['module']]=imports
entry=R/'frontier_pending/trap_entry_repair/Terminal73IncomingTrapEntry.lean'
assert pin(entry.read_bytes())['git_blob']=='c192952d18504d5f0b67d57a79d69facdb373434'
g['P196.W20ScalarT240.Terminal73IncomingTrapEntry']=re.findall(r'^import (\S+)',entry.read_text(),re.M)
histories.append({'entry_source':pin(entry.read_bytes()),'path':str(entry)})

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
        if call['name']=='SixProfile':assert now['full']==call['full']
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
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==84 and len(order)==86
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts and row['module'] not in [x['module'] for x in rebindings]:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':84,'total_modules':86,'prints':5,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-four-dual-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the exact first ShiftedColumnDualTrap and Terminal5SixFourDualExcluded originals after353 source/interface checks. The historical 22bb/9d2 author references are explicitly rebound to accepted c976/8eec with exact called types; all84 accepted originals are restore-only. Root-owned MovingColumnDualTrap is excluded. Unchanged1200s/6GiB/one-thread limits.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['static']['comparison'],'selected_original_histories':histories,'provider_rebindings':rebindings,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':'NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase5-six-four-dual-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_scope'],'provider_rebindings':rebindings}
imp={'schema':'p196-phase5-six-four-dual-originals-v1','status':'EXACT_84_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':histories}}
old=(P/'run_local_phase5_six_eight_fourth_repair3_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair3"','actual_continuation/phase5_six_four_dual"'),('local_phase5_six_eight_fourth_repair3_attempt01','local_phase5_six_four_dual_attempt01'),('p196-local-phase5-six-eight-fourth-repair3-','p196-local-phase5-six-four-dual-'),('EXACT_80_ORIGINALS','EXACT_84_ORIGINALS'),('==80','==84'),('sum(len(s["prints"]) for s in config["sources"])==12','sum(len(s["prints"]) for s in config["sources"])==5'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for name,q in current_apis:
    for f in ['API.json','INVERSE.json']:write(B/(name+'_'+f),(q/f).read_bytes())
dump(B/'CURRENT_PROVIDER_BINDINGS.json',rebindings)
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase5_six_four_dual_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
