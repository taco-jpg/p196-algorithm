from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase11_six_four_future'
B=R/'runtime_pending/actual_continuation/phase11_six_four_fifth_cases_repair'
A=R/'frontier_pending/phase11_six_four_fifth_cases_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Inspect existing preparation; do not repeat.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='8c07bbf76add22ba1e4fd3396aa7c6729a63fe62'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('SOURCE_INDEX.json','source_index'),('IMPORTS.json','imports')]:assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json');assert len(idx['files'])==66
for x in idx['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert (cmp['pass'],cmp['fail'])==(591,0)
api=read(A/'API.json');assert api['counts']=={'own':31,'called':16,'whole_sources':24,'prints':10}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');assert (ns['new_subjects'],ns['retained_originals'],ns['total_modules'],ns['prints'])==(2,89,91,10)
subjects=ns['subjects'];mods=[x['module'] for x in subjects]
previous=R/'runtime_pending/actual_continuation/phase11_six_four_fifth_unfold_repair'
prior_cfg=read(previous/'CONFIG.json');prior_auth=read(previous/'AUTHENTICATION.json')
prior_attempt=previous/'local_phase11_six_four_fifth_unfold_repair_attempt01';prior_result=read(prior_attempt/'RESULT.json')
assert prior_auth['fail_checks']==0 and prior_auth['accepted_count']==0 and read(previous/'ACCEPTED_ORIGINALS.json')==[]
assert prior_result['failure_count']==1 and prior_result['blocked_count']==1 and prior_result['compiler_invocations']==1
assert prior_result['results'][0]['status']=='FAILURE' and prior_result['results'][1]['status']=='BLOCKED_NOT_INVOKED'
assert prior_result['results'][0]['returncode']==1 and prior_result['results'][0]['object'] is None
assert pin((prior_attempt/'source_0/RESULT.json').read_bytes())==ns['subjects'][0]['prior_failure']
assert not (prior_attempt/'source_1').exists()
inv=read(A/'PROOF_INVERSE.json');assert pin((A/'PROOF_INVERSE.json').read_bytes())==h['inverse']
assert pin(inv['before_source'].encode())==inv['before']==prior_cfg['sources'][0]['pin']
assert inv['before_source'].encode()==(prior_attempt/'source_0/SOURCE.lean.txt').read_bytes()
assert pin(inv['after_source'].encode())==inv['after']==ns['subjects'][0]['source']
forward=inv['before_source']
for op in inv['operations']:
 assert forward.count(op['before'])==1
 forward=forward.replace(op['before'],op['after'],1)
assert forward==inv['after_source']
back=forward
for op in reversed(inv['operations']):
 assert back.count(op['after'])==1
 back=back.replace(op['after'],op['before'],1)
assert back==inv['before_source'] and ns['subjects'][1]['source']==prior_cfg['sources'][1]['pin']
old_api=read(previous/'AUTHOR_API.json');current_own={(x['module'],x['name']):x for x in api['own']}
for x in old_api['own']:
 assert current_own[(x['module'],x['name'])]['type']==x['type']
 if x['name'].split('.')[-1]!='finish_gate':assert current_own[(x['module'],x['name'])]['full']==x['full']
assert sum(current_own[(x['module'],x['name'])]['full']!=x['full'] for x in old_api['own'])==1
assert old_api['prints']==api['prints'] and inv['all22_existing_types_preserved'] and inv['other21_blocks_preserved'] and inv['all10_selectors_preserved'] and inv['limits_unchanged']

assert ns['owner']=='/root/runtime_setup' and ns['order']==mods
assert [x['source']['git_blob'] for x in subjects]==['3bb1a6f6842c92710862268673e4620367fd2da8','cb420ef310457ba8f3926a39e9622362f439bbc2']
cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json');auth=read(P/'AUTHENTICATION.json');accepted=read(P/'ACCEPTED_ORIGINALS.json')
assert auth['fail_checks']==0 and auth['accepted_count']==len(accepted)==2
assert [r['source']['git_blob'] for r in accepted]==['22da7b9163fb9cec859cd16c0285e98452ea3412','dd02b66c8b8674c57cd7a78fccb1424c0a503d8b']
for r in accepted:
 z=next(o for o in auth['source_outcomes'] if o['module']==r['module']);assert z['status']=='PASS' and z['result']==r['process'] and z['object']==r['object'] and r['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
author_imports=read(A/'IMPORTS.json');rows=copy.deepcopy(author_imports['installed'])
assert rows[:85]==imp0['installed'] and rows[85:87]==accepted and len(rows)==len({r['module'] for r in rows})==89
assert author_imports['history']['base85']==pin((P/'IMPORTS.json').read_bytes()) and author_imports['history']['added_future2']==pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())
graph=copy.deepcopy(pr0['complete_import_map']);root_receipts=[]
receipt_paths=list((R/'root_pending/checkpoint264/native').glob('*/RECEIPT.json'))
for r in rows:
 assert pin(Path(r['path']).read_bytes())==r['object']
 if r['module'] in texts:
  if 'source' in r:assert r['source']==texts[r['module']]['pin']
  else:assert r['source_sha256']==texts[r['module']]['pin']['sha256']
for r in rows[87:]:
 rb=(A/r['original_receipt_file']).read_bytes();rec=json.loads(rb)
 assert pin(rb)==r['original_receipt'] and rec['module']==r['module'] and rec['status']=='PASS' and rec['exit_code']==0
 assert rec['source_git_blob']==r['source']['git_blob'] and rec['source_sha256']==r['source']['sha256'] and rec['source_bytes']==r['source']['bytes']
 assert rec['object_sha256']==r['object']['sha256'] and rec['object_bytes']==r['object']['bytes']
 assert rec['original_invocations']==1 and rec['timeout_seconds']==1200 and rec['address_space_bytes']==6442450944
 assert rec['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert rec['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba'
 assert pin(Path(r['source_path']).read_bytes())==r['source']
 graph[r['module']]=re.findall(r'^import (\S+)',texts[r['module']]['source_text'],re.M);assert graph[r['module']]==r['subject_dependencies']
 matches=[p for p in receipt_paths if pin(p.read_bytes())==pin(rb)];assert len(matches)==1
 original=matches[0].parent;sb=(original/'SOURCE.lean.txt').read_bytes();out=(original/'STDOUT.txt').read_bytes();err=(original/'STDERR.txt').read_bytes()
 assert pin(sb)==r['source'] and pin(out)['sha256']==rec['stdout_sha256'] and pin(err)['sha256']==rec['stderr_sha256']
 audits=[{'declaration':m.group(1),'axioms':[v.strip() for v in (m.group(2) or '').split(',') if v.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
 namespace=re.search(r'^namespace (\S+)',sb.decode(),re.M).group(1);expected=[z if z.startswith('W20ScalarT240.') else namespace+'.'+z for z in re.findall(r'^#print axioms (\S+)',sb.decode(),re.M)]
 assert [q['declaration'] for q in audits]==expected and all(set(q['axioms'])<={'propext','Classical.choice','Quot.sound'} for q in audits)
 assert rec['axiom_prints']==out.decode().count('depends on axioms:')
 root_receipts.append({'module':r['module'],'receipt':pin(rb),'original_directory':str(original),'stdout':pin(out),'stderr':pin(err),'printed_axioms':audits,'original_object':r['object']})
for x in subjects:
 raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
 graph[x['module']]=re.findall(r'^import (\S+)',raw.decode(),re.M)
 assert x['prints']==[p['selector'] for p in api['prints'] if p['module']==x['module']]
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
pool={r['module']:r for r in rows};allmods=set(pool)|set(mods);assert set(graph)==allmods
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 assert m not in active and m in graph,(m,'missing or cyclic dependency')
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);order.append(m)
for m in mods:visit(m)
oldorder=[m for m in order if m not in mods];order=oldorder+mods
assert len(oldorder)==89 and len(order)==91 and set(order)==allmods
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':89,'total_modules':91,'prints':10,'old_source_compiles':0,'original_endpoint_requests':0}
cfg=copy.deepcopy(cfg0);cfg.update(schema='p196-local-phase11-six-four-fifth-cases-repair-v1',scope=scope)
cfg['authorization']={'text':'Standing authorization for a statement-preserving changed-source Algebra and the still-uninvoked Actual after complete591-check author source/interface closure. The prior 3f177549 original remains consumed and rejected. All89 accepted objects are exact originals and restore-only under unchanged limits.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'scope':scope,'accepted_future_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'accepted_future_rows':pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':x['prints'],'prior_status':'CHANGED_SOURCE_NOT_INVOKED' if x['module'].endswith('Algebra') else 'BLOCKED_PREVIOUSLY_NOT_INVOKED','depends_on_subjects':[m for m in graph[x['module']] if m in mods]} for x in subjects]
cfg['excluded']=['manager420-held sources','Root-reserved uninvoked subjects','interrupted1f12 and blocked761c','accepted source recompilation']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and ns['limits']=={'wall_seconds':1200,'rss_bytes':6442450944,'threads':1}
template=P/'run_local_phase11_six_four_future_once.py';old=template.read_text();new=old
ed=[('phase11_six_four_future','phase11_six_four_fifth_cases_repair'),('p196-local-phase11-six-four-future-','p196-local-phase11-six-four-fifth-cases-repair-'),('EXACT_85_ORIGINALS_INSTALLED_READ_ONLY','EXACT_89_ORIGINALS_INSTALLED_READ_ONLY'),('==85','==89'),('sum(len(s["prints"]) for s in config["sources"])==7','sum(len(s["prints"]) for s in config["sources"])==10')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();copies=[]
for r in rows[87:]:
 source=Path(r['path']);target=R/'runtime_cache/accepted_imports'/Path(*r['module'].split('.')).with_suffix('.olean');data=source.read_bytes();assert pin(data)==r['object'];mode=source.stat().st_mode&0o777
 if target.exists():assert pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o777==0o444;action='EXISTING_VERIFIED'
 else:target.parent.mkdir(parents=True,exist_ok=True);write(target,data);target.chmod(0o444);action='EXACT_READ_ONLY_COPY'
 assert pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o777==0o444 and source.stat().st_mode&0o777==mode
 copies.append({'module':r['module'],'object':r['object'],'original_path':str(source),'original_mode':oct(mode),'installed_path':str(target),'action':action})
 r.update(path=str(target),restored_from=str(source),read_only=True,installation_status='EXACT_ORIGINAL_READ_ONLY_COPY_VERIFIED')
pool={r['module']:r for r in rows};rows=[pool[m] for m in oldorder]
for r in rows:assert pin(Path(r['path']).read_bytes())==r['object'] and Path(r['path']).stat().st_mode&0o777==0o444
pr={'schema':'p196-phase11-six-four-fifth-cases-repair-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':graph,'accepted_rows':rows,'source_scope':h['native_scope'],'prior_projection':pin((P/'PROJECTION.json').read_bytes())}
imp=copy.deepcopy(author_imports);imp.update(schema='p196-phase11-six-four-fifth-cases-repair-originals-v1',status='EXACT_89_ORIGINALS_INSTALLED_READ_ONLY',installed=rows)
dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
dump(B/'IMPORT_COPY_RECEIPT.json',{'schema':'exact-root-original-import-copies-v1','author_imports':h['imports'],'root_original_receipts':root_receipts,'copies':copies,'copied':sum(c['action']=='EXACT_READ_ONLY_COPY' for c in copies),'native_invocations':0,'accepted_source_replays':0,'original_endpoint_requests':0})
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','IMPORTS.json','PROOF_INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(previous/f).read_bytes())
for f in ['RESULT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt','CONSUMED.json']:write(B/('PRIOR_SOURCE0_'+f),(prior_attempt/'source_0'/f).read_bytes())
write(B/'PRIOR_GLOBAL_RESULT.json',(prior_attempt/'RESULT.json').read_bytes())

for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('SUPPLIER_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'IMPORTS_INVERSE.json',{'before':h['imports'],'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':author_imports,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'template_path':str(template),'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase11_six_four_fifth_cases_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope,'copies':len(copies)}))
