from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
A=R/'semantic_pending/return_six_small_seventh/actual_current'
OLD=R/'runtime_pending/actual_continuation/return_six_small_seventh'
P=R/'runtime_pending/actual_continuation/return_six_small_seventh_algebra_repair'
B=R/'runtime_pending/actual_continuation/return_six_small_seventh_actual'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='5cd9f8371558527e41570cc7f44e40aaa2064d96'
idx=read(A/'INDEX.json')['files']
for f,v in idx.items():assert pin((A/f).read_bytes())==v
def locate(v):
 names=[f for f,p in idx.items() if p==v];assert names
 return A/names[0]
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection')]:assert pin((A/f).read_bytes())==h[k]
cmp=read(A/'COMPARISON.json');assert (cmp['passed'],cmp['failed'])==(284,0)
api=read(A/'COMPLETE_API.json');assert api['counts']==h['counts']=={'own':7,'called':21,'whole_sources':12,'prints':1}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own_declarations']+api['called_declarations']:
 t=texts[x['module']]['source_text'];s=x['span']
 assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
pr0=read(A/'NATIVE_PROJECTION.json')
assert pr0['scope']==h['scope']=={'subjects':1,'pending_imports':1,'accepted_originals':28,'modules':30,'audits':1}
assert pr0['eligible_scope_after_pending_acceptance']=={'subjects':1,'accepted_originals':29,'modules':30,'audits':1}
subject=pr0['subjects'][0];assert len(pr0['subjects'])==1 and subject==h['subject']
assert subject['source']['git_blob']=='53434ddcaba491ce411ee916a64e944503829c8b'
assert pin(Path(subject['path']).read_bytes())==subject['source']==texts[subject['module']]['pin']
old_cfg=read(OLD/'CONFIG.json');assert old_cfg['sources'][1]['pin']==subject['source']
old_result=read(OLD/'local_return_six_small_seventh_attempt01/RESULT.json')
assert old_result['results'][1]['status']=='BLOCKED_NOT_INVOKED' and old_result['results'][1]['compiler_invocations']==0
assert not (OLD/'local_return_six_small_seventh_attempt01/source_1').exists()
old_api=read(OLD/'AUTHOR_COMPLETE_API.json');old_own={x['name']:x for x in old_api['own'] if x['module']==subject['module']}
assert len(old_own)==7
for x in api['own_declarations']:assert x['full']==old_own[x['name']]['full']
prior_rows=read(OLD/'IMPORTS.json')['installed'];by_module={x['module']:x for x in prior_rows}
bindings=[]
for x in pr0['accepted_rows']:
 y=by_module[x['module']]
 assert {k for k in set(x)|set(y) if x.get(k)!=y.get(k)}=={'path','restoration_only'}
 assert x['restoration_only'] is True and 'restoration_only' not in y
 assert {k:v for k,v in x.items() if k not in {'path','restoration_only'}}=={k:v for k,v in y.items() if k!='path'}
 for z in [x,y]:
  p=Path(z['path']);assert pin(p.read_bytes())==z['object'] and p.stat().st_mode&0o777==0o444 and z['read_only']
 bindings.append({'module':x['module'],'author_path':x['path'],'runtime_path':y['path'],'object':x['object'],'both_complete_bytes_verified':True,'original_row_preserved':True})
assert len(pr0['accepted_rows'])==len(prior_rows)==28
accepted=read(P/'ACCEPTED_ORIGINALS.json');auth=read(P/'AUTHENTICATION.json')
assert pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())['git_blob']=='417e6610e08a1b055e57ebad49c4558b69f76776'
assert auth['fail_checks']==0 and auth['accepted_count']==len(accepted)==1
assert len(pr0['pending_dependencies'])==1
dep=pr0['pending_dependencies'][0];row=accepted[0]
assert dep['module']==row['module'] and dep['source']==row['source'] and row['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
outcome=auth['source_outcomes'][0]
assert outcome['status']=='PASS' and outcome['adoptable_object'] and outcome['result']==row['process'] and outcome['object']==row['object']
assert len(outcome['printed_axioms'])==9 and all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in outcome['printed_axioms'])
rows=copy.deepcopy(prior_rows)+copy.deepcopy(accepted);assert len(rows)==len({x['module'] for x in rows})==29
graph=pr0['complete_import_map'];assert graph==read(OLD/'PROJECTION.json')['complete_import_map']
names=[x['module'] for x in rows];order=names+[subject['module']]
assert len(set(order))==30 and set(order)==set(graph)
for ordering in [pr0['dependency_order'],order]:
 seen=set()
 for m in ordering:
  assert all(d=='Std' or d in seen for d in graph[m]),m
  seen.add(m)
 assert len(seen)==30
for x in rows:
 p=Path(x['path']);assert pin(p.read_bytes())==x['object'] and p.stat().st_mode&0o777==0o444
 if x['module'] in texts:
  assert x.get('source',{}).get('sha256',x.get('source_sha256'))==texts[x['module']]['pin']['sha256']
  assert graph[x['module']]==re.findall(r'^import (\S+)',texts[x['module']]['source_text'],re.M)
raw=Path(subject['path']).read_text()
assert graph[subject['module']]==re.findall(r'^import (\S+)',raw,re.M)
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',raw)
assert 'set_option maxHeartbeats 8000000' in raw and 'set_option maxRecDepth 10000' in raw
assert api['prints']==pr0['prints'] and [x['command'] for x in pr0['prints']]==re.findall(r'^#print axioms .+$',raw,re.M)
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
 assert not (R/folder/Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0)
scope={'subjects':1,'original_imports':29,'total_modules':30,'prints':1,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-return-six-small-seventh-actual-v1',scope=scope)
cfg['authorization']={'text':'Standing first-native authorization after complete284-check unchanged Actual interface closure and authenticated repaired Algebra474417 acceptance. Only Actual53434d compiles; all29 accepted imports remain restore-only.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'algebra_authentication':pin((P/'AUTHENTICATION.json').read_bytes())}
cfg['sources']=[{'module':subject['module'],'source_file':subject['path'],'pin':subject['source'],'prints':[x['qualified_name'] for x in pr0['prints']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
cfg['excluded']=['Closed6481','interrupted1f12 and blocked761c','held manager420 subjects','Root-reserved native subjects','accepted source recompilation']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
imp={'schema':'p196-return-six-small-seventh-actual-originals-v1','status':'EXACT_29_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'prior28_rows_exact':True,'new_algebra_row_exact':True,'author_path_alias_bindings':bindings}}
pr=copy.deepcopy(pr0);pr.update(status='EXACT_29_ACCEPTED_ORIGINALS_READY',scope={'subjects':1,'pending_imports':0,'accepted_originals':29,'modules':30,'audits':1},accepted_rows=rows,pending_dependencies=[],dependency_order=order)
old=(P/'run_local_return_six_small_seventh_algebra_repair_once.py').read_text();new=old
ed=[('return_six_small_seventh_algebra_repair','return_six_small_seventh_actual'),('return-six-small-seventh-algebra-repair','return-six-small-seventh-actual'),('EXACT_6_ORIGINALS_INSTALLED_READ_ONLY','EXACT_29_ORIGINALS_INSTALLED_READ_ONLY'),('==6','==29'),('sum(len(s["prints"]) for s in config["sources"])==9','sum(len(s["prints"]) for s in config["sources"])==1'),('CHANGED_SOURCE_FIRST_INVOCATION_PENDING','UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
assert '["dependency_order"][:-1]' in new and 'len(passed)==1' in new
assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
write(B/'AUTHOR_UNCHANGED_SOURCE_INVERSE.json',locate(h['inverse']).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('ALGEBRA_'+f),(P/f).read_bytes())
write(B/'PRIOR_BLOCKED_GLOBAL_RESULT.json',(OLD/'local_return_six_small_seventh_attempt01/RESULT.json').read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':h['native_projection'],'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_six_small_seventh_actual_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes()),'scope':scope}))
