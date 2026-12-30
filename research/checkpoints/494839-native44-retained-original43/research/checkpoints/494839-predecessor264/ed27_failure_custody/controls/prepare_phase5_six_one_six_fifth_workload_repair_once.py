from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth'
B=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_workload_repair'
A=R/'frontier_pending/phase5_six_one_six_fifth_workload_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='e7dab54d4ce753527a02372f55ed9cc075ad9f2e'
for f,k in [('INDEX.json','index'),('API.json','complete_api'),('COMPARISON.json','source_comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse'),('IMPORTS.json','exact_prior82_imports'),('PUBLICATION_HISTORY.json','publication_history')]:
    assert pin((A/f).read_bytes())==h[k],f
idx=read(A/'INDEX.json')
assert len(idx['files'])==33 and idx['remote_full_readback_count']==32
for x in idx['files']:assert pin((A/x['path']).read_bytes())==x['pin'],x['path']
assert h['complete_api_remote_status']=='CREATE_UNKNOWN_ONE_EXACT_READ_404_NO_RETRY'
cmp=read(A/'COMPARISON.json');assert cmp['pass']==515 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':34,'called':21,'whole_sources':12,'prints':9}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
oldapi=read(P/'AUTHOR_API.json');oldown={(x['module'],x['name']):x for x in oldapi['own']}
newown={(x['module'],x['name']):x for x in api['own']}
changed={'chain_gate','one_input_gate','six_input_gate'}
for key,x in oldown.items():
    y=newown[key];assert x['type']==y['type']
    if x['name'] not in changed:assert x['full']==y['full']
added=[x for key,x in newown.items() if key not in oldown]
assert len(added)==3 and all(x['visibility']=='private' for x in added)
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['ed27dd2ba57ab04a548ad3aa1862d6aa608cfcff','e8f458176192b4fbb0de80141509a9277bbecd77']
assert (ns['subject_count'],ns['retained_originals'],ns['total_modules'],ns['print_count'])==(2,82,84,9)
inv=read(A/'INVERSE.json');before=inv['whole_before_text'];after=inv['whole_after_text']
assert pin(before.encode())==inv['before'] and pin(after.encode())==inv['after']==subjects[0]['pin']
assert inv['before']['git_blob']=='b58b15bcd4f4b466cd57415590afce1be98b4d38'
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
original=P/'local_phase5_six_one_six_fifth_attempt01'
oldauth=read(P/'AUTHENTICATION.json');oldresult=read(original/'RESULT.json')
assert oldauth['fail_checks']==0 and oldauth['accepted_count']==0 and oldresult['failure_count']==1 and oldresult['blocked_count']==1
assert pin((original/'source_0/SOURCE.lean.txt').read_bytes())==inv['before']
assert pin((original/'source_0/RESULT.json').read_bytes())==h['original']['result']
assert oldresult['results'][0]['termination']=='WALL_LIMIT' and oldresult['results'][1]['compiler_invocations']==0
imp_raw=(P/'IMPORTS.json').read_bytes()
assert imp_raw==(A/'IMPORTS.json').read_bytes()
imp=json.loads(imp_raw);pr0=read(P/'PROJECTION.json');g=pr0['complete_import_map'];order=pr0['dependency_order']
assert len(imp['installed'])==82 and len(order)==84 and order[-2:]==mods and pr0['accepted_rows']==imp['installed']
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
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0)
cfg['schema']='p196-local-phase5-six-one-six-fifth-workload-repair-v1'
cfg['authorization']={'text':'Standing authorization for the exact statement-preserving ed27 proof-workload successor and the unchanged blocked e8f first invocation. Complete local author source/interface closure515; prior b58 wall-limit remains consumed. All82 accepted originals and1200s/6GiB/one-thread limits are unchanged. No held or Root-reserved subject is selected.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['complete_api'],'source_api_remote_status':h['complete_api_remote_status'],'source_scope':h['native_scope'],'source_comparison':h['source_comparison'],'whole_inverse':h['whole_inverse'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_global_result':pin((original/'RESULT.json').read_bytes()),'prior_failed_result':h['original']['result'],'selected_original_histories':cfg0['authorization']['selected_original_histories'],'scope':cfg0['scope']}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':x['status'],'depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['scope']==cfg0['scope'] and cfg['limits']==ns['limits']==cfg0['limits']
pr=copy.deepcopy(pr0);pr['schema']='p196-phase5-six-one-six-fifth-workload-repair-projection-v1';pr['source_scope']=h['native_scope']
old=(P/'run_local_phase5_six_one_six_fifth_once.py').read_text();new=old
ed=[('phase5_six_one_six_fifth','phase5_six_one_six_fifth_workload_repair'),('p196-local-phase5-six-one-six-fifth-','p196-local-phase5-six-one-six-fifth-workload-repair-'),('TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY','CHANGED_ALGEBRA_AND_BLOCKED_FIRST_ACTUAL_ACCEPTED_PREDECESSORS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir()
dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);write(B/'IMPORTS.json',imp_raw);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json','PUBLICATION_HISTORY.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'ORIGINAL_HISTORY.json',{'source':inv['before'],'result':h['original']['result'],'global_result':pin((original/'RESULT.json').read_bytes()),'authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_status':h['original'],'unchanged_actual_status':'BLOCKED_NOT_INVOKED','accepted_replays':0})
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_one_six_fifth_workload_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope'],'retained_imports_exact':pin(imp_raw),'api_remote_status_preserved':h['complete_api_remote_status']}))

