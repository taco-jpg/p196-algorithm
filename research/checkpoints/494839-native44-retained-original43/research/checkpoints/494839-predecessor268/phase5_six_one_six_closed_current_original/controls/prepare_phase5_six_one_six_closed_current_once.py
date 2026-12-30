from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth_actual_repair'
B=R/'runtime_pending/actual_continuation/phase5_six_one_six_closed_current'
A=R/'frontier_pending/phase5_six_one_six_closed_current/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Inspect existing preparation; do not repeat.'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='50bea23c8f71b9972d2fedb6a221574d9b50727c'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','inverse'),('SOURCE_INDEX.json','source_index'),('IMPORTS.json','imports')]:assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json');assert len(idx['files'])==42
for x in idx['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert (cmp['pass'],cmp['fail'])==(580,0)
api=read(A/'API.json');assert api['counts']=={'own':22,'called':27,'whole_sources':16,'prints':3}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
oldapi=read(A/'history/PRIOR_API.json');oldown={(x['module'],x['name']):x for x in oldapi['own']}
for x in api['own']:
 y=oldown[x['module'],x['name']];assert x['type']==y['type']
 if x['name']!='six_last_data':assert x['full']==y['full']
inv=read(A/'INVERSE.json');op=inv['operation'];before=inv['before_text'];after=inv['after_text']
assert pin(before.encode())==inv['before']==h['prior_source'] and pin(after.encode())==inv['after']==h['source']
assert before.count(op['before'])==after.count(op['after'])==1
assert before.replace(op['before'],op['after'])==after and after.replace(op['after'],op['before'])==before
accepted_helper=next(x for x in read(P/'AUTHOR_API.json')['own'] if x['name']=='six_last_data')
current_helper=next(x for x in api['own'] if x['name']=='six_last_data')
assert current_helper['body']==accepted_helper['body']
ns=read(A/'NATIVE_SCOPE.json');assert (ns['new_subjects'],ns['retained_originals'],ns['total_modules'],ns['prints'])==(1,90,91,3)
assert ns['accepted_source_compiles']==ns['new_original_endpoint_requests']==0 and len(ns['subjects'])==1
x=ns['subjects'][0];assert x['module']==h['module'] and x['source']==h['source'] and x['source']['git_blob']=='fcd47b5fb6bf31e0b169658c64cd38014754c22c'
raw=Path(x['path']).read_bytes();assert pin(raw)==x['source'] and raw.decode()==after
assert x['audits']==[z['selector'] for z in api['prints']]
cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json')
auth=read(P/'AUTHENTICATION.json');accepted=read(P/'ACCEPTED_ORIGINALS.json')
assert auth['fail_checks']==0 and auth['accepted_count']==1 and len(accepted)==1
assert accepted[0]['source']['git_blob']=='0e5e1199be6fa6ccb880185f4f44d017bf249f2f'
assert accepted[0]['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
assert pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())==h['accepted_actual_rows']
author_imports=read(A/'IMPORTS.json');rows=copy.deepcopy(author_imports['installed'])
assert rows[:83]==imp0['installed'] and rows[83:84]==accepted
assert len(rows)==len({r['module'] for r in rows})==90
oldmap=pr0['complete_import_map'];graph=copy.deepcopy(oldmap)
for r in rows:
 p=Path(r['path']);assert pin(p.read_bytes())==r['object']
 if r['module'] in texts:
  if 'source' in r:assert r['source']==texts[r['module']]['pin']
  else:assert r['source_sha256']==texts[r['module']]['pin']['sha256']
 assert set(r['object'])=={'git_blob','bytes','sha256'}
 if 'source' in r:assert set(r['source'])=={'git_blob','bytes','sha256'}
 else:assert r['retained_original_row']['source_sha256']==r['source_sha256']
root_receipts=[]
original_receipt_paths=list((R/'root_pending/checkpoint257/native').glob('*/RECEIPT.json'))+list((R/'root_pending/checkpoint258/native').glob('*/RECEIPT.json'))
for r in rows[84:]:
 assert r['qualification']=='ROOT_OFFICIAL_ORIGINAL_PASS_RAW_HASH_VERIFIED_RESTORE_ONLY'
 receipt_file=A/r['retained_original_receipt_file'];rb=receipt_file.read_bytes();rec=json.loads(rb)
 assert pin(rb)==r['retained_original_receipt'] and rec['status']=='PASS' and rec['exit_code']==0
 assert rec['module']==r['module'] and rec['source_git_blob']==r['source']['git_blob'] and rec['source_sha256']==r['source']['sha256'] and rec['source_bytes']==r['source']['bytes']
 assert rec['object_sha256']==r['object']['sha256'] and rec['object_bytes']==r['object']['bytes']
 assert rec['original_invocations']==1 and rec['timeout_seconds']==1200 and rec['address_space_bytes']==6442450944
 assert rec['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert rec['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba'
 assert pin(Path(r['source_path']).read_bytes())==r['source']
 graph[r['module']]=re.findall(r'^import (\S+)',texts[r['module']]['source_text'],re.M)
 assert graph[r['module']]==r['subject_dependencies']
 matches=[p for p in original_receipt_paths if pin(p.read_bytes())==pin(rb)];assert len(matches)==1
 original=matches[0].parent;sb=(original/'SOURCE.lean.txt').read_bytes();out=(original/'STDOUT.txt').read_bytes();err=(original/'STDERR.txt').read_bytes()
 assert pin(sb)==r['source'] and pin(out)['sha256']==rec['stdout_sha256'] and pin(err)['sha256']==rec['stderr_sha256']
 audits=[{'declaration':m.group(1),'axioms':[v.strip() for v in (m.group(2) or '').split(',') if v.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
 namespace=re.search(r'^namespace (\S+)',sb.decode(),re.M).group(1)
 expected=[z if z.startswith('W20ScalarT240.') else namespace+'.'+z for z in re.findall(r'^#print axioms (\S+)',sb.decode(),re.M)]
 assert [q['declaration'] for q in audits]==expected and all(set(q['axioms'])<={'propext','Classical.choice','Quot.sound'} for q in audits)
 assert rec['axiom_prints']==out.decode().count('depends on axioms:')
 root_receipts.append({'module':r['module'],'receipt':pin(rb),'path':str(receipt_file),'original_directory':str(original),'stdout':pin(out),'stderr':pin(err),'printed_axioms':audits,'original_object':r['object']})
graph[x['module']]=re.findall(r'^import (\S+)',raw.decode(),re.M)
allmods={r['module'] for r in rows}|{x['module']};assert set(graph)==allmods
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 assert m not in active and m in graph,(m,'missing or cyclic dependency')
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);order.append(m)
visit(x['module']);assert len(order)==91 and set(order)==allmods and order[-1]==x['module']
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free>=120*1024*1024
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-one-six-closed-current-v1'
cfg['scope']={'subjects':1,'original_imports':90,'total_modules':91,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['authorization']={'text':'Standing authorization for this new unheld actual module after complete author source/interface checks. Original3bb remains never invoked. Only the preventive private six_last_data proof changes; all accepted original dependencies are restored without recompilation.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'scope':cfg['scope'],'accepted_actual_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'accepted_actual_rows':pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':x['audits'],'prior_status':'NEW_CURRENT_SOURCE_NOT_INVOKED_PREDECESSOR3BB_NOT_INVOKED','depends_on_subjects':[]}]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and ns['limits']=={'wall_seconds':1200,'rss_bytes':6442450944,'threads':1}
template=P/'run_local_phase5_six_one_six_fifth_actual_repair_once.py';old=template.read_text();new=old
ed=[('phase5_six_one_six_fifth_actual_repair','phase5_six_one_six_closed_current'),('p196-local-phase5-six-one-six-fifth-actual-repair-','p196-local-phase5-six-one-six-closed-current-'),('EXACT_83_ORIGINALS_INSTALLED_READ_ONLY','EXACT_90_ORIGINALS_INSTALLED_READ_ONLY'),('len(hydration["installed"])==83','len(hydration["installed"])==90'),('len({r["module"] for r in hydration["installed"]})==83','len({r["module"] for r in hydration["installed"]})==90'),('len(list(objects.rglob("*.olean")))==83','len(list(objects.rglob("*.olean")))==90'),('CHANGED_ACTUAL_ONLY_ACCEPTED_ALGEBRA_RESTORE_ONLY','NEW_UNINVOKED_ACTUAL_EXACT_NINETY_ORIGINALS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();copies=[]
for r in rows[84:]:
 source=Path(r['path']);target=R/'runtime_cache/accepted_imports'/Path(*r['module'].split('.')).with_suffix('.olean')
 data=source.read_bytes();assert pin(data)==r['object'];prior_mode=oct(source.stat().st_mode&0o777)
 if target.exists():assert pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o777==0o444;action='EXISTING_VERIFIED'
 else:
  target.parent.mkdir(parents=True,exist_ok=True);write(target,data);target.chmod(0o444);action='EXACT_READ_ONLY_COPY'
 assert pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o777==0o444 and oct(source.stat().st_mode&0o777)==prior_mode
 copies.append({'module':r['module'],'object':r['object'],'original_path':str(source),'original_mode':prior_mode,'installed_path':str(target),'action':action})
 r.update(path=str(target),restored_from=str(source),read_only=True,installation_status='EXACT_ORIGINAL_READ_ONLY_COPY_VERIFIED')
for r in rows:assert pin(Path(r['path']).read_bytes())==r['object'] and Path(r['path']).stat().st_mode&0o777==0o444
pr={'schema':'p196-phase5-six-one-six-closed-current-projection-v1','scope':cfg['scope'],'dependency_order':order,'complete_import_map':graph,'accepted_rows':rows,'source_scope':h['native_scope'],'prior_projection':pin((P/'PROJECTION.json').read_bytes())}
imp=copy.deepcopy(author_imports);imp.update(schema='p196-phase5-six-one-six-closed-current-originals-v1',status='EXACT_90_ORIGINALS_INSTALLED_READ_ONLY',installed=rows)
dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
dump(B/'IMPORT_COPY_RECEIPT.json',{'schema':'exact-root-original-import-copies-v1','author_imports':h['imports'],'root_original_receipts':root_receipts,'copies':copies,'copied':sum(c['action']=='EXACT_READ_ONLY_COPY' for c in copies),'native_invocations':0,'accepted_source_replays':0,'original_endpoint_requests':0})
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json','IMPORTS.json','RAW_VERIFICATION.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('SUPPLIER_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'IMPORTS_INVERSE.json',{'before':h['imports'],'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':author_imports,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'template_path':str(template),'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_one_six_closed_current_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope'],'copies':len(copies)}))
