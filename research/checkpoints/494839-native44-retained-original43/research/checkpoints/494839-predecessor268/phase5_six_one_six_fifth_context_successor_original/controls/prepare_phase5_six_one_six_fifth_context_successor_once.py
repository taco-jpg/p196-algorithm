from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_kernel_successor'
B=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_context_successor'
A=R/'frontier_pending/phase5_six_one_six_fifth_context_successor/packet'
SOURCE=R/'frontier_pending/phase5_six_one_six_fifth_context_successor/source/P196/W20ScalarT240/Terminal5SixOneSixFifthAlgebra.lean'

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v): write(p,(json.dumps(v,indent=2)+'\n').encode())

assert not B.exists(), 'successor already prepared; reconcile instead of repeating'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='1dd2d9675fbf0dc06611c5441350fef369c6e69f'
for f,k in [('INDEX.json','complete_index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse')]:
    assert pin((A/f).read_bytes())==h[k],f
idx=read(A/'INDEX.json')
assert len(idx['files'])==59 and idx['status']=='REMOTE_FULL_READBACK'
for x in idx['files']:
    assert pin((A/x['path']).read_bytes())=={k:x[k] for k in ['git_blob','bytes','sha256']},x['path']
cmp=read(A/'COMPARISON.json'); assert cmp['pass']==700 and cmp['fail']==0
api=read(A/'API.json'); assert api['counts']=={'own':36,'called':21,'whole_sources':12,'prints':9}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values(): assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span']; assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']: assert pin(x[k].encode())==x[k+'_pin']
oldapi=read(P/'AUTHOR_API.json')
oldown={(x['module'],x['name']):x for x in oldapi['own']}
newown={(x['module'],x['name']):x for x in api['own']}
for key,y in oldown.items():
    x=newown[key]; assert x['type']==y['type']
    if x['name']!='columns_to_profile': assert x['full']==y['full']
added=[x for key,x in newown.items() if key not in oldown]
assert len(added)==5 and all(x['visibility']=='private' for x in added)
ns=read(A/'NATIVE_SCOPE.json'); subjects=copy.deepcopy(ns['subjects']); mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['55b45ac00c5e6e39e1d5cd4da8c77f29dbaeab8b','e8f458176192b4fbb0de80141509a9277bbecd77']
assert (ns['subject_count'],ns['retained_originals'],ns['total_modules'],ns['print_count'])==(2,82,84,9)
subjects[0]['source_path']=str(SOURCE)
inv=read(A/'INVERSE.json'); before=inv['before_source']; after=inv['after_source']
assert pin(before.encode())==inv['before'] and pin(after.encode())==inv['after']==subjects[0]['pin']
assert inv['before']['git_blob']=='629ae00ad134c78bfd9ccc40f6b0cac13a7c1b8f'
fwd=before
for e in inv['operations']:
    assert fwd.count(e['before'])==1; fwd=fwd.replace(e['before'],e['after'])
back=after
for e in reversed(inv['operations']):
    assert back.count(e['after'])==1; back=back.replace(e['after'],e['before'])
assert fwd==after and back==before
original=P/'local_phase5_six_one_six_fifth_kernel_successor_attempt01'
oldauth=read(P/'AUTHENTICATION.json'); oldresult=read(original/'RESULT.json')
assert oldauth['fail_checks']==0 and oldauth['accepted_count']==0 and oldresult['failure_count']==1 and oldresult['blocked_count']==1
assert pin((original/'source_0/SOURCE.lean.txt').read_bytes())==inv['before']
assert pin((original/'source_0/RESULT.json').read_bytes())==h['retained_original_result']==ns['original_failed_result']
assert oldresult['results'][0]['returncode']==-9 and oldresult['results'][0]['termination']=='WALL_LIMIT'
assert oldresult['results'][1]['compiler_invocations']==0 and not (original/'source_1').exists()
imp_raw=(P/'IMPORTS.json').read_bytes(); assert pin(imp_raw)==ns['retained_imports']
imp=json.loads(imp_raw); pr0=read(P/'PROJECTION.json'); g=pr0['complete_import_map']; order=pr0['dependency_order']
assert len(imp['installed'])==82 and len(order)==84 and order[-2:]==mods and pr0['accepted_rows']==imp['installed']
for i,m in enumerate(order): assert all(d=='Std' or d in order[:i] for d in g[m])
for row in imp['installed']:
    p=Path(row['path']); assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
for x in subjects:
    source=Path(x['source_path']).read_bytes(); assert pin(source)==x['pin']==texts[x['module']]['pin']
    assert source==(A/texts[x['module']]['path']).read_bytes()
    assert re.findall(r'^import (\S+)',source.decode(),re.M)==g[x['module']]==[d['module'] for d in x['imports']]
    assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==[p['selector'] for p in x['prints']]
    assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free>=120*1024*1024
cfg0=read(P/'CONFIG.json'); cfg=copy.deepcopy(cfg0)
cfg['schema']='p196-local-phase5-six-one-six-fifth-context-successor-v1'
cfg['authorization']={'text':'Standing authorization for the exact changed 55b45 proof-context successor and unchanged blocked e8f first invocation. All 82 accepted originals, public types, and 1200s/6GiB/one-thread limits are unchanged. Prior failed and unavailable sources remain consumed. No held or Root-reserved subject is selected.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'whole_inverse':h['whole_inverse'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_global_result':pin((original/'RESULT.json').read_bytes()),'prior_failed_result':h['retained_original_result'],'selected_original_histories':cfg0['authorization']['selected_original_histories'],'scope':cfg0['scope'],'local_source_resolution':{'frozen_author_source_path':None,'current_source_path':str(SOURCE),'exact_source_pin':pin(SOURCE.read_bytes()),'qualification':'Exact local author successor after completed source/interface checks.'}}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':x['status'],'depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['scope']==cfg0['scope'] and cfg['limits']==ns['limits']==cfg0['limits']
pr=copy.deepcopy(pr0); pr['schema']='p196-phase5-six-one-six-fifth-context-successor-projection-v1'; pr['source_scope']=h['native_scope']
old=(P/'run_local_phase5_six_one_six_fifth_kernel_successor_once.py').read_text()
ed=[('phase5_six_one_six_fifth_kernel_successor','phase5_six_one_six_fifth_context_successor'),('p196-local-phase5-six-one-six-fifth-kernel-successor-','p196-local-phase5-six-one-six-fifth-context-successor-')]
new=old
for a,b in ed: assert a in new; new=new.replace(a,b)
back=new
for a,b in reversed(ed): back=back.replace(b,a)
assert back==old; ast.parse(new)
B.mkdir()
dump(B/'CONFIG.json',cfg); dump(B/'PROJECTION.json',pr); write(B/'IMPORTS.json',imp_raw); write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'ORIGINAL_HISTORY.json',{'source':inv['before'],'result':h['retained_original_result'],'global_result':pin((original/'RESULT.json').read_bytes()),'authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_status':h['observed_failure'],'cause':'UNAVAILABLE','declaration_location':'UNAVAILABLE','unchanged_actual_status':'BLOCKED_NOT_INVOKED','accepted_replays':0})
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_one_six_fifth_context_successor_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope'],'retained_imports_exact':pin(imp_raw),'author_api':h['api'],'author_checks':700}))
