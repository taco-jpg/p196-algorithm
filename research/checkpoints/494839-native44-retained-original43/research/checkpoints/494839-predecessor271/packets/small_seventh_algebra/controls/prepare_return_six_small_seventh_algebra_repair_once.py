from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/return_six_small_tail'
OLD=R/'runtime_pending/actual_continuation/return_six_small_seventh'
A=R/'semantic_pending/return_six_small_seventh/algebra_repair'
B=R/'runtime_pending/actual_continuation/return_six_small_seventh_algebra_repair'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Existing preparation must be reconciled.'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='70863e3a3a9263894473ac8e839639b42b2e2d8c'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('INVERSE.json','inverse'),('SOURCE_INDEX.json','source_index')]:assert pin((A/f).read_bytes())==h[k]
for f,p in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==p
cmp=read(A/'COMPARISON.json');assert (cmp['passed'],cmp['failed'])==(88,0)
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':10,'called':1,'whole_sources':7,'prints':9}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own_declarations']+api['called_declarations']:
 t=texts[x['module']]['source_text'];s=x['span']
 assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json');assert pr0['scope']==h['scope']=={'subjects':1,'accepted_originals':6,'modules':7,'audits':9}
subject=pr0['subject'];assert subject['source']==h['source'] and subject['source']['git_blob']=='4744170ca75faa040bba4a265b0bd47ebbbe5b89'
assert pin(Path(subject['path']).read_bytes())==subject['source']
inv=read(A/'INVERSE.json');prior=OLD/'local_return_six_small_seventh_attempt01'
assert pin(inv['before_text'].encode())==inv['before']==pin((prior/'source_0/SOURCE.lean.txt').read_bytes())
assert pin(inv['after_text'].encode())==inv['after']==subject['source']
assert inv['measured_original']==pin((prior/'source_0/RESULT.json').read_bytes())
prior_auth=read(OLD/'AUTHENTICATION.json');prior_result=read(prior/'RESULT.json')
assert prior_auth['fail_checks']==0 and prior_auth['accepted_count']==0 and prior_result['results'][0]['status']=='FAILURE'
assert prior_result['results'][1]['status']=='BLOCKED_NOT_INVOKED' and not (prior/'source_1').exists()
old_api=read(OLD/'AUTHOR_COMPLETE_API.json')
old_own={x['name']:x for x in old_api['own'] if x['module']==subject['module']}
assert len(old_own)==10 and set(inv['changed_declarations'])=={'first_sixth_bound','first_sixth_ten_selection'}
for x in api['own_declarations']:
 assert x['type']==old_own[x['name']]['type']
 if x['name'] not in inv['changed_declarations']:assert x['full']==old_own[x['name']]['full']
assert re.findall(r'^(?:import |set_option |#print axioms ).*$',inv['before_text'],re.M)==re.findall(r'^(?:import |set_option |#print axioms ).*$',inv['after_text'],re.M)
assert [x['command'] for x in api['prints']]==[x['command'] for x in pr0['prints']]
assert [x['qualified_name'] for x in api['prints']]==[x['name'] for x in pr0['prints']]
author_rows=pr0['accepted_rows'];graph=pr0['complete_import_map'];order=pr0['dependency_order']
assert len(author_rows)==len({x['module'] for x in author_rows})==6 and len(order)==7 and set(order)==set(graph)==set(texts)
prior_rows={x['module']:x for x in read(OLD/'IMPORTS.json')['installed']}
rows=[];row_bindings=[]
for x in author_rows:
 y=prior_rows[x['module']]
 assert {k for k in set(x)|set(y) if x.get(k)!=y.get(k)}=={'path','restoration_only'}
 assert x['restoration_only'] is True and 'restoration_only' not in y
 assert {k:v for k,v in x.items() if k not in {'path','restoration_only'}}=={k:v for k,v in y.items() if k!='path'}
 for z in [x,y]:
  p=Path(z['path']);assert pin(p.read_bytes())==z['object'] and p.stat().st_mode&0o777==0o444 and z['read_only']
 assert x.get('source',{}).get('sha256',x.get('source_sha256'))==texts[x['module']]['pin']['sha256']
 rows.append(copy.deepcopy(y))
 row_bindings.append({'module':x['module'],'author_path':x['path'],'runtime_path':y['path'],'object':x['object'],'both_full_bytes_verified':True,'both_read_only':True,'restoration_only':True,'runtime_original_row_unchanged':True})
for i,m in enumerate(order):
 assert graph[m]==re.findall(r'^import (\S+)',texts[m]['source_text'],re.M)
 assert all(d=='Std' or d in order[:i] for d in graph[m])
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
 assert not (R/folder/Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
raw=Path(subject['path']).read_text()
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',raw)
assert 'set_option maxHeartbeats 8000000' in raw and 'set_option maxRecDepth 10000' in raw
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0)
scope={'subjects':1,'original_imports':6,'total_modules':7,'prints':9,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-return-six-small-seventh-algebra-repair-v1',scope=scope)
cfg['authorization']={'text':'Standing statement-preserving repair authorization after complete88-check author source/interface closure. Only changed Algebra474417 compiles; prior6d8 remains consumed, Actual53434d remains uninvoked, and all6 accepted imports are reused.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'prior_authentication':pin((OLD/'AUTHENTICATION.json').read_bytes())}
cfg['sources']=[{'module':subject['module'],'source_file':subject['path'],'pin':subject['source'],'prints':[x['name'] for x in pr0['prints']],'prior_status':'CHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
cfg['excluded']=['Actual53434d and Closed6481','interrupted1f12 and blocked761c','held manager420 subjects','Root-reserved native subjects','accepted source recompilation']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
imp={'schema':'p196-return-six-small-seventh-algebra-repair-originals-v1','status':'EXACT_6_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'all_original_rows_unchanged':True,'author_path_alias_bindings':row_bindings}}
old=(P/'run_local_return_six_small_tail_once.py').read_text();new=old
ed=[('return_six_small_tail','return_six_small_seventh_algebra_repair'),('return-six-small-tail','return-six-small-seventh-algebra-repair'),('EXACT_26_ORIGINALS_INSTALLED_READ_ONLY','EXACT_6_ORIGINALS_INSTALLED_READ_ONLY'),('==26','==6'),('len(config["sources"])==2','len(config["sources"])==1'),('sum(len(s["prints"]) for s in config["sources"])==7','sum(len(s["prints"]) for s in config["sources"])==9'),('len(passed)==2','len(passed)==1'),('["dependency_order"][:-2]', '["dependency_order"][:-1]'),('"source_history":"UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING"', '"source_history":"CHANGED_SOURCE_FIRST_INVOCATION_PENDING"')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr0);dump(B/'IMPORTS.json',imp)
history=R/'runtime_pending/checkpoint268/small_seventh_preparation_binding'
for f in ['PREVIOUS_PREPARER.py','OBSERVATION.json']:write(B/('PREPARATION_'+f),(history/f).read_bytes())
dump(B/'PREPARATION_METADATA_BINDING.json',{'schema':'p196-accepted-object-alias-binding-v1','subject_source':subject['source'],'observation':pin((history/'OBSERVATION.json').read_bytes()),'six_rows':row_bindings,'accepted_source_compiles':0,'original_endpoint_requests':0,'comparison_preserves_all_non_path_identity_fields':True})
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(OLD/f).read_bytes())
for f in ['RESULT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt','CONSUMED.json']:write(B/('PRIOR_SOURCE0_'+f),(prior/'source_0'/f).read_bytes())
write(B/'PRIOR_GLOBAL_RESULT.json',(prior/'RESULT.json').read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_six_small_seventh_algebra_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
