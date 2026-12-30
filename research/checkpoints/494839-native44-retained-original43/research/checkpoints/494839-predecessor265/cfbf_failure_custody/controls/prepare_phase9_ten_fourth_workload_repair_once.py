from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase9_ten_fourth'
B=R/'runtime_pending/actual_continuation/phase9_ten_fourth_workload_repair'
A=R/'frontier_pending/phase9_ten_fourth_workload_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='2e1480e830892557e4c523e71459b29068a89e3a'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse')]:assert pin((A/f).read_bytes())==h[k],f
idx=read(A/'INDEX.json');assert len(idx['files'])==37 and h['all37_files_remote_full_readback']
for x in idx['files']:assert pin((A/x['path']).read_bytes())==x['pin'],x['path']
cmp=read(A/'COMPARISON.json');assert cmp['pass']==799 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':52,'called':29,'whole_sources':17,'prints':12}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
oldapi=read(P/'AUTHOR_API.json');oldown={(x['module'],x['name']):x for x in oldapi['own']};newown={(x['module'],x['name']):x for x in api['own']}
for key,x in oldown.items():
    y=newown[key];assert x['type']==y['type']
    if x['name']!='zero_future_upper':assert x['full']==y['full']
added=[x for key,x in newown.items() if key not in oldown]
assert len(added)==2 and all(x['visibility']=='private' for x in added)
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert subjects==h['current_subjects']
assert [x['pin']['git_blob'] for x in subjects]==['cfbf51939ff14b3d0ef07db6d89e00a111af0252','bea720216fc119a44fc2f6f8da9a9aced587910e']
assert ns['scope']=={'subjects':2,'retained_originals':80,'total_modules':82,'prints':9,'old_source_compiles':0,'original_endpoint_requests':0}
inv=read(A/'INVERSE.json');before=inv['whole_before_text'];after=inv['whole_after_text']
assert pin(before.encode())==inv['before'] and pin(after.encode())==inv['after']==subjects[0]['pin']
assert inv['before']['git_blob']=='af94cc885b963d7f65b1d84bb9a144087ae626e2'
fwd=before
for e in inv['operations']:
    if e['kind']=='insert_before':
        assert fwd.count(e['marker'])==1;fwd=fwd.replace(e['marker'],e['text']+e['marker'])
    else:
        assert fwd.count(e['before'])==1;fwd=fwd.replace(e['before'],e['after'])
back=after
for e in reversed(inv['operations']):
    if e['kind']=='insert_before':
        assert back.count(e['text']+e['marker'])==1;back=back.replace(e['text']+e['marker'],e['marker'])
    else:
        assert back.count(e['after'])==1;back=back.replace(e['after'],e['before'])
assert fwd==after and back==before
original=P/'local_phase9_ten_fourth_attempt01';oldauth=read(P/'AUTHENTICATION.json');oldresult=read(original/'RESULT.json')
assert oldauth['fail_checks']==0 and oldauth['accepted_count']==0 and oldresult['failure_count']==1 and oldresult['blocked_count']==1
assert pin((original/'source_0/SOURCE.lean.txt').read_bytes())==inv['before']
assert pin((original/'source_0/RESULT.json').read_bytes())==ns['original_result']
assert oldresult['results'][0]['returncode']==-9 and oldresult['results'][0]['object'] is None and oldresult['results'][1]['compiler_invocations']==0
assert (A/'IMPORTS.json').read_bytes()==(P/'AUTHOR_PHASE9_IMPORTS.json').read_bytes()
assert pin((A/'IMPORTS.json').read_bytes())==ns['retained_imports']
imp_raw=(P/'IMPORTS.json').read_bytes();imp=json.loads(imp_raw);pr0=read(P/'PROJECTION.json');g=pr0['complete_import_map'];order=pr0['dependency_order']
assert len(imp['installed'])==80 and len(order)==82 and order[-2:]==mods and pr0['accepted_rows']==imp['installed']
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in imp['installed']:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o222==0
for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==texts[x['module']]['pin']
    assert source==(A/texts[x['module']]['path']).read_bytes()
    assert re.findall(r'^import (\S+)',source.decode(),re.M)==g[x['module']]==[d['module'] for d in x['imports']]
    assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==[p['selector'] for p in x['prints']]
    assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free>=120*1024*1024
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase9-ten-fourth-workload-repair-v1'
cfg['authorization']={'text':'Standing authorization for the exact statement-preserving cfbf successor and unchanged blocked bea first invocation after799 complete source/interface checks. Prior af94 exit-minus9 original remains consumed, with no cause or declaration attribution. All80 accepted originals and1200s/6GiB/one-thread limits remain exact. The separate ca335 refinement is not selected.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'whole_inverse':h['whole_inverse'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_global_result':pin((original/'RESULT.json').read_bytes()),'prior_failed_result':ns['original_result'],'selected_original_histories':cfg0['authorization'].get('selected_original_histories',[]),'scope':cfg0['scope']}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':x['status'],'depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['scope']==cfg0['scope'] and cfg['limits']==h['limits']==cfg0['limits']
pr=copy.deepcopy(pr0);pr['schema']='p196-phase9-ten-fourth-workload-repair-projection-v1';pr['source_scope']=h['native_scope']
old=(P/'run_local_phase9_ten_fourth_once.py').read_text();new=old
ed=[('phase9_ten_fourth','phase9_ten_fourth_workload_repair'),('p196-local-phase9-ten-fourth-','p196-local-phase9-ten-fourth-workload-repair-')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);write(B/'IMPORTS.json',imp_raw);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json','IMPORTS.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'ORIGINAL_HISTORY.json',{'source':inv['before'],'result':ns['original_result'],'global_result':pin((original/'RESULT.json').read_bytes()),'authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_status':'EXIT_MINUS9_EMPTY_LOGS_NO_OBJECT_CAUSE_UNCONFIRMED','unchanged_actual_status':'BLOCKED_NOT_INVOKED','accepted_replays':0})
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase9_ten_fourth_workload_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope'],'retained_imports_exact':pin(imp_raw)}))

