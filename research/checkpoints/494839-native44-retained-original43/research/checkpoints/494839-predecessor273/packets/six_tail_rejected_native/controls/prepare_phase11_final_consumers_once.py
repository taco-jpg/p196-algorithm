from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
A=R/'frontier_pending/phase11_final_binding/packet';P=D/'phase11_six_four_fifth_cases_repair';B=D/'phase11_final_consumers'
ALLOW={'propext','Classical.choice','Quot.sound'}
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Reconcile existing preparation before another action.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='9fb7e2c706fee06a765a20d29b3fcb8da9b707ad'
fields={'INDEX.json':'index','SELECTED_API.json':'selected_api','CLOSED_API.json':'closed_api','IMPORTS.json':'imports','NATIVE_SCOPE.json':'native_scope','COMPARISON.json':'comparison','AMENDMENT.json':'amendment'}
for f,k in fields.items():assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json')['files'];assert len(idx)==74
for x in idx:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert (cmp['pass'],cmp['fail'])==(573,0)
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert ns['owner']=='/root/runtime_setup' and ns['combined_same_subjects']=={'new':2,'retained':116,'total':118,'prints':11}
assert ns['stages']==[{'new':1,'retained':116,'total':117,'prints':3},{'new':1,'retained':117,'total':118,'prints':8}]
assert [x['source']['git_blob'] for x in subjects]==['727fe8c4308a013c8ef2088d08e2282ffaf890e2','ee76cc4407ef12540fc9463c75f71065285fe564']
texts={};apis=[]
for f,k in [('SELECTED_API.json','selected'),('CLOSED_API.json','closed')]:
 api=read(A/f);apis.append(api);assert api['counts']==h['counts'][k]
 owntexts={x['module']:x for x in api['whole_sources']}
 for m,x in owntexts.items():
  assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
  if m in texts:assert texts[m]['pin']==x['pin']
  texts[m]=x
 for x in api['own']+api['called']:
  t=owntexts[x['module']]['source_text'];s=x['span']
  assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
  for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
for x,api in zip(subjects,apis):
 raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
 assert x['prints']==[p['selector'] for p in api['prints']]
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',raw.decode())
 assert 'set_option maxHeartbeats 8000000' in raw.decode() and 'set_option maxRecDepth 10000' in raw.decode()
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
ab=(P/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab);rb=(P/'ACCEPTED_ORIGINALS.json').read_bytes();accepted=json.loads(rb)
assert pin(ab)==h['current_fifth_authentication'] and pin(rb)==h['current_fifth_accepted_rows']
assert auth['fail_checks']==0 and auth['accepted_count']==len(accepted)==2
for row in accepted:
 z=next(x for x in auth['source_outcomes'] if x['module']==row['module'])
 assert z['status']=='PASS' and z['object']==row['object'] and z['result']==row['process'] and row['authentication']==pin(ab)
known={x['module']:x for x in read(P/'IMPORTS.json')['installed']+accepted};assert len(known)==91
author=read(A/'IMPORTS.json');rows=copy.deepcopy(author['installed']);assert len(rows)==len({x['module'] for x in rows})==116
graph=copy.deepcopy(read(P/'PROJECTION.json')['complete_import_map'])
tp=R/'runtime_pending/checkpoint266/accepted_third_graph/HYDRATION.json';third=read(tp)
assert third['status']=='ALL_15_ORIGINAL_IDENTITIES_VERIFIED_COPY_ONLY' and third['compiler_calls']==third['original_endpoint_requests']==third['subject_source_invocations']==0
thirdrows={x['module']:x for x in third['selected_original_rows']};thirdobjects={x['module']:x for x in third['objects']}
for m,x in thirdrows.items():
 if m in graph:assert graph[m]==x['imports']
 graph[m]=x['imports']
for m,x in texts.items():
 deps=re.findall(r'^import (\S+)',x['source_text'],re.M)
 if m in graph:assert graph[m]==deps
 graph[m]=deps
receipts={}
for cp in [264,265,266,267]:
 for p in (R/('root_pending/checkpoint'+str(cp))/'native').glob('*/RECEIPT.json'):receipts.setdefault(pin(p.read_bytes())['git_blob'],[]).append(p)
root_bindings=[];third_count=0;known_count=0
for row in rows:
 m=row['module'];assert pin(Path(row['path']).read_bytes())==row['object']
 if m in texts:assert row.get('source',{}).get('sha256',row.get('source_sha256'))==texts[m]['pin']['sha256']
 if m in known:
  old=known[m];assert old['object']==row['object'] and old.get('source',{}).get('sha256',old.get('source_sha256'))==row.get('source',{}).get('sha256',row.get('source_sha256'))
  assert pin(Path(old['path']).read_bytes())==row['object'];known_count+=1
 elif m in thirdrows:
  assert row['retained_original_row']==thirdrows[m] and row['hydration']==pin(tp.read_bytes())
  assert row['source']==thirdrows[m]['source'] and row['object']==thirdobjects[m]['object'] and row['subject_dependencies']==graph[m];third_count+=1
 else:
  candidates=[p for p in receipts[row['original_receipt']['git_blob']] if pin(p.read_bytes())==row['original_receipt']];assert len(candidates)==1
  rp=candidates[0];rec=read(rp);original=rp.parent
  source=(original/'SOURCE.lean.txt').read_bytes();out=(original/'STDOUT.txt').read_bytes();err=(original/'STDERR.txt').read_bytes()
  assert rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1 and rec['module']==m
  assert pin(source)==row['source']==texts[m]['pin'] and rec['source_git_blob']==row['source']['git_blob'] and rec['source_sha256']==row['source']['sha256']
  assert rec['object_sha256']==row['object']['sha256'] and rec['object_bytes']==row['object']['bytes']
  assert pin(out)['sha256']==rec['stdout_sha256'] and pin(err)['sha256']==rec['stderr_sha256']
  assert rec['timeout_seconds']==1200 and rec['address_space_bytes']==6442450944
  assert rec['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and rec['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba'
  namespace=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1)
  selectors=[x if x.startswith('W20ScalarT240.') else namespace+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
  audits=[{'declaration':q.group(1),'axioms':[x.strip() for x in (q.group(2) or '').split(',') if x.strip()]} for q in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
  assert [x['declaration'] for x in audits]==selectors and all(set(x['axioms'])<=ALLOW for x in audits)
  assert rec['axiom_prints']==out.decode().count('depends on axioms:') and row['subject_dependencies']==graph[m]
  root_bindings.append({'module':m,'receipt':row['original_receipt'],'original_directory':str(original),'receipt_text':rp.read_text(),'source':pin(source),'stdout':pin(out),'stderr':pin(err),'printed_axioms':audits,'raw_object':row['object'],'historical_relative_receipt_locator':row['original_receipt_file']})
assert known_count==91 and third_count==8 and len(root_bindings)==17
allmods={x['module'] for x in rows}|set(mods);assert set(graph)==allmods
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph and m not in active
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);order.append(m)
for m in mods:visit(m)
oldorder=[m for m in order if m not in mods];order=oldorder+mods
assert len(oldorder)==116 and len(order)==118 and set(order)==allmods
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
for x in subjects:assert [m for m in graph[x['module']] if m in mods]==x['dependencies']
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);scope={'subjects':2,'original_imports':116,'total_modules':118,'prints':11,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-phase11-final-consumers-v1',scope=scope)
cfg['authorization']={'text':'Standing first-native authorization for unchanged727fe then ee76 after complete573-check source/interface/dependency closure. All116 exact originals restore-only; limits unchanged.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':[h['selected_api'],h['closed_api']],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'scope':scope,'accepted_fifth_authentication':pin(ab),'accepted_fifth_rows':pin(rb)}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':x['prints'],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':x['dependencies']} for x in subjects]
cfg['excluded']=['manager420-held sources','Root-reserved uninvoked subjects','interrupted1f12 and blocked761c','accepted source recompilation','all failed Fifth predecessors']
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and ns['limits']=={'wall_seconds':1200,'rss_bytes':6442450944,'threads':1}
template=P/'run_local_phase11_six_four_fifth_cases_repair_once.py';old=template.read_text();new=old
edits=[('phase11_six_four_fifth_cases_repair','phase11_final_consumers'),('phase11-six-four-fifth-cases-repair','phase11-final-consumers'),('EXACT_89_ORIGINALS_INSTALLED_READ_ONLY','EXACT_116_ORIGINALS_INSTALLED_READ_ONLY'),('==89','==116'),('sum(len(s["prints"]) for s in config["sources"])==10','sum(len(s["prints"]) for s in config["sources"])==11')]
for a,b in edits:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(edits):back=back.replace(b,a)
assert back==old;ast.parse(new);assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();copies=[]
for row in rows:
 source=Path(row['path']);data=source.read_bytes();mode=source.stat().st_mode&0o777;assert pin(data)==row['object']
 target=R/'runtime_cache/accepted_imports'/Path(*row['module'].split('.')).with_suffix('.olean')
 if target.exists():assert pin(target.read_bytes())==row['object'] and target.stat().st_mode&0o777==0o444;action='EXISTING_READ_ONLY_ORIGINAL_VERIFIED'
 else:write(target,data);target.chmod(0o444);action='EXACT_ORIGINAL_READ_ONLY_COPY'
 assert source.stat().st_mode&0o777==mode and pin(target.read_bytes())==row['object'] and target.stat().st_mode&0o777==0o444
 copies.append({'module':row['module'],'original_path':str(source),'original_mode':mode,'installed_path':str(target),'object':row['object'],'action':action})
 if target!=source:row.update(path=str(target),restored_from=str(source),read_only=True,installation_status='EXACT_ORIGINAL_READ_ONLY_COPY_VERIFIED')
pool={x['module']:x for x in rows};rows=[pool[m] for m in oldorder]
imp={'schema':'p196-phase11-final-consumers-originals-v1','status':'EXACT_116_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_imports':h['imports'],'fifth_authentication':pin(ab),'fifth_accepted_rows':pin(rb),'prior91_imports':pin((P/'IMPORTS.json').read_bytes()),'third_graph_hydration':pin(tp.read_bytes()),'root_originals':root_bindings}}
pr={'schema':'p196-phase11-final-consumers-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':graph,'accepted_rows':rows,'source_scope':h['native_scope'],'prior_projection':pin((P/'PROJECTION.json').read_bytes())}
dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp)
dump(B/'IMPORT_COPY_RECEIPT.json',{'scope':scope,'copies':copies,'copied':sum(x['action']=='EXACT_ORIGINAL_READ_ONLY_COPY' for x in copies),'root_original_bindings':root_bindings,'original_endpoint_requests':0,'compiler_invocations':0,'accepted_source_replays':0})
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json']+list(fields)+['SELECTED_IMPORT_PLAN.json','CLOSED_IMPORT_PLAN.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
write(B/'SUPPLIER_AUTHENTICATION.json',ab);write(B/'SUPPLIER_ACCEPTED_ORIGINALS.json',rb);write(B/'SUPPLIER_IMPORTS.json',(P/'IMPORTS.json').read_bytes());write(B/'THIRD_GRAPH_ORIGINAL_HYDRATION.json',tp.read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'IMPORTS_INVERSE.json',{'before':h['imports'],'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':author,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in edits]})
write(B/'run_local_phase11_final_consumers_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'copies':sum(x['action']=='EXACT_ORIGINAL_READ_ONLY_COPY' for x in copies)}))
