from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/six_phase5'
B=R/'runtime_pending/actual_continuation/six_bad_tail'
A=R/'semantic_pending/return_five_six_trap/bad_tail_phase_bound/packet'
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())

assert not B.exists(),'preparation exists; reconcile'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='3c05e9cc38f4e1e3006eb0ced42a0794c514ce43'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('WHOLE_INVERSE.json','inverse')]:
    assert pin((A/f).read_bytes())==h[k]
for f,expected in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==expected
comparison=read(A/'COMPARISON.json');assert comparison['passed']==1200 and comparison['failed']==0
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':21,'called':165,'whole_sources':18,'prints':17}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
projection=read(A/'NATIVE_PROJECTION.json')
assert projection['scope']=={'subjects':3,'pending_imports':0,'accepted_originals':88,'modules':91,'audits':17}
assert projection['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
subjects=projection['subjects'];assert subjects==h['sources'] and len(subjects)==3
assert [x['source']['git_blob'] for x in subjects]==['20e260462819017cf4877ebe63d1ad0a06711399','5968a9f3369b7d1e8c37761b237701556f68a562','f660f2a22be6364bbdb703a37da334d691de1402']
mods=[x['module'] for x in subjects];g=projection['complete_import_map']
for x in subjects:
    source=Path(x['path']).read_bytes();assert pin(source)==x['source']==texts[x['module']]['pin']
    assert re.findall(r'^import (\S+)',source.decode(),re.M)==g[x['module']]
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
order=[m for m in projection['dependency_order'] if m not in mods]+mods
assert len(order)==len(set(order))==91 and set(order)==set(g)
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
originals={x['module']:copy.deepcopy(x) for x in projection['accepted_rows']};assert len(originals)==88
rows=[originals[m] for m in order[:-3]]
pool={};histories=[]
for name in ['six_phase5','low_nine_profiles_repair','return_six_fourteen_repair']:
    q=R/'runtime_pending/actual_continuation'/name
    assert read(q/'AUTHENTICATION.json')['fail_checks']==0
    for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row
    histories.append({'base':str(q),'authentication':pin((q/'AUTHENTICATION.json').read_bytes()),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes())})
bindings=[]
for i,row in enumerate(rows):
    p=Path(row['path']);assert pin(p.read_bytes())==row['object']
    if p.stat().st_mode&0o222:
        current=pool[row['module']];cp=Path(current['path'])
        assert current['object']==row['object'] and current['source']==row['source']
        assert pin(cp.read_bytes())==row['object'] and cp.stat().st_mode&0o777==0o444
        binding={'module':row['module'],'author_original_row':copy.deepcopy(row),'accepted_read_only_row':current,'original_mode_preserved':p.stat().st_mode&0o777}
        bindings.append(binding);rows[i]['path']=str(cp);rows[i]['runtime_path_binding']=binding
    p=Path(rows[i]['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts:
        expected=row.get('source')
        assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert len(bindings)==0
assert api['prints']==projection['prints']
assert [len([p for p in api['prints'] if p['module']==x['module']]) for x in subjects]==[10,4,3]
inv=read(A/'WHOLE_INVERSE.json');before=inv['before_text'];after=inv['after_text']
assert pin(before.encode())==inv['before'] and pin(after.encode())==inv['after']==subjects[1]['source']
fwd=before
for e in reversed(inv['regions']):
    assert before[e['before_start']:e['before_end']]==e['before'];fwd=fwd[:e['before_start']]+e['after']+fwd[e['before_end']:]
back=after
for e in reversed(inv['regions']):
    assert after[e['after_start']:e['after_end']]==e['after'];back=back[:e['after_start']]+e['before']+back[e['after_end']:]
assert fwd==after and back==before
for row in rows:
    assert row['module'] in pool and row['object']==pool[row['module']]['object']
    expected=row.get('source',{}).get('sha256',row.get('source_sha256'))
    actual=pool[row['module']].get('source',{}).get('sha256',pool[row['module']].get('source_sha256'))
    assert expected==actual
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':3,'original_imports':88,'total_modules':91,'prints':17,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-six-bad-tail-v1';cfg['scope']=scope
cfg['authorization']={'text':'Standing Root authorization selects the source/interface-closed BadTail and NineSelected chain, including the author-reviewed preventive phase-bound helper. All88 accepted imports retain their full original qualifications and remain restore-only. Only the three new subjects compile at unchanged1200s/6GiB/one-thread limits.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'selected_original_histories':histories}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':[p['name'] for p in api['prints'] if p['module']==x['module']],'prior_status':'CURRENT_REVIEWED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for i,x in enumerate(subjects)]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-six-bad-tail-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection']}
imp={'schema':'p196-six-bad-tail-originals-v1','status':'EXACT_88_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True,'selected_histories':histories}}
old=(P/'run_local_six_phase5_once.py').read_text();new=old
ed=[('actual_continuation/six_phase5"','actual_continuation/six_bad_tail"'),('local_six_phase5_attempt01','local_six_bad_tail_attempt01'),('p196-local-six-phase5-','p196-local-six-bad-tail-'),('EXACT_77_ORIGINALS','EXACT_88_ORIGINALS'),('==77','==88'),('["dependency_order"][:-2]','["dependency_order"][:-3]'),('len(config["sources"])==2 and sum(len(s["prints"]) for s in config["sources"])==8','len(config["sources"])==3 and sum(len(s["prints"]) for s in config["sources"])==17'),('"PASS" if len(passed)==2 else "MIXED_OR_FAILURE"','"PASS" if len(passed)==3 else "MIXED_OR_FAILURE"'),('UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING','REVIEWED_CURRENT_SOURCES_FIRST_INVOCATION_PENDING')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);dump(B/'CURRENT_PATH_BINDINGS.json',bindings)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','WHOLE_INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_six_bad_tail_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
