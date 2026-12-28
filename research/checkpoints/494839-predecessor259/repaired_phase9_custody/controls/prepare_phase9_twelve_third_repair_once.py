from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase9_twelve_third'
B=R/'runtime_pending/actual_continuation/phase9_twelve_third_repair'
A=R/'frontier_pending/phase9_twelve_third_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='d3287b2f5aae4c489d65c6586c261739cf84a5b2'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('WHOLE_INVERSE.json','inverse')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==226 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':17,'called':12,'whole_sources':9,'prints':6}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');assert ns['subject_count']==1 and ns['print_count']==6
s=ns['subjects'][0];source=Path(s['source_path']).read_bytes();assert pin(source)==s['pin']==h['source']==texts[s['module']]['pin']
assert s['pin']['git_blob']=='8e27bf2e1536605a8523e38985a15693409368e0'
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);assert cfg0['scope']=={'subjects':1,'original_imports':79,'total_modules':80,'prints':6,'old_source_compiles':0,'original_endpoint_requests':0}
old_attempt=P/'local_phase9_twelve_third_attempt01';old_result=read(old_attempt/'source_0/RESULT.json');auth=read(P/'AUTHENTICATION.json')
assert old_result['status']=='FAILURE' and old_result['returncode']==1 and not old_result['adoptable_object'] and old_result['object'] is None
assert auth['fail_checks']==0 and auth['accepted_count']==0 and read(P/'ACCEPTED_ORIGINALS.json')==[]
assert pin((old_attempt/'source_0/RESULT.json').read_bytes())==h['original']['result']
assert pin((old_attempt/'source_0/STDOUT.txt').read_bytes())==h['original']['stdout']
before=(old_attempt/'source_0/SOURCE.lean.txt').read_text();after=source.decode();inv=read(A/'WHOLE_INVERSE.json');op=inv['operation']
assert pin(before.encode())==inv['before']==h['original']['source'] and pin(source)==inv['after']
assert before.count(op['whole_before'])==after.count(op['whole_after'])==1
assert before.replace(op['whole_before'],op['whole_after'])==after and after.replace(op['whole_after'],op['whole_before'])==before
assert len(before.encode())-len(source)==8
assert [p['selector'] for p in api['prints']]==[p['selector'] for p in s['prints']]==cfg0['sources'][0]['prints']
pr0=read(P/'PROJECTION.json');imp=read(P/'IMPORTS.json')
assert len(imp['installed'])==79 and re.findall(r'^import (\S+)',after,re.M)==pr0['complete_import_map'][s['module']]
for row in imp['installed']:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
    assert not (R/parent/Path(*s['module'].split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free>=120*1024*1024
cfg['schema']='p196-local-phase9-twelve-third-repair-v1'
cfg['authorization']={'text':'Standing Root authorization permits this exact statement-preserving repair after complete author/interface checks. The sole changed source removes the observed redundant rfl; all79 accepted originals and native limits are unchanged. The consumed failed source is retained and never retried unchanged.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'whole_inverse':h['inverse'],'scope':cfg0['scope'],'prior_original':h['original'],'prior_authentication':pin((P/'AUTHENTICATION.json').read_bytes())}
cfg['sources']=[{**cfg0['sources'][0],'source_file':s['source_path'],'pin':s['pin'],'prior_status':'CHANGED_SOURCE_AFTER_RETAINED_FIRST_FAILURE_NOT_INVOKED'}]
assert cfg['limits']==cfg0['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={**pr0,'schema':'p196-phase9-twelve-third-repair-current-projection-v1','source_scope':h['native_scope'],'prior_original_source':h['original']}
old=(P/'run_local_phase9_twelve_third_once.py').read_text();new=old
ed=[('actual_continuation/phase9_twelve_third"','actual_continuation/phase9_twelve_third_repair"'),('local_phase9_twelve_third_attempt01','local_phase9_twelve_third_repair_attempt01'),('p196-local-phase9-twelve-third-','p196-local-phase9-twelve-third-repair-')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);write(B/'IMPORTS.json',(P/'IMPORTS.json').read_bytes());write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','WHOLE_INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'ORIGINAL_HISTORY.json',{'old_base':str(P),'source':h['original']['source'],'source_result':h['original']['result'],'stdout':h['original']['stdout'],'authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'global_result':pin((old_attempt/'RESULT.json').read_bytes()),'accepted_count':0,'unchanged_retries':0})
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase9_twelve_third_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
