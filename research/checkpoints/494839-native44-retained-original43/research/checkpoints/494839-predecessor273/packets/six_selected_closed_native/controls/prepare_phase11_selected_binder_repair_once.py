from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
P=D/'phase11_final_consumers';B=D/'phase11_selected_binder_repair'
A=R/'runtime_pending/checkpoint269/phase11_selected_repair_author_intake'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'Reconcile existing preparation before any new action.'
expected={'SELECTED_API.json':'4bf651e4599837b518ee8c48ef1ed956dd0311d4','CLOSED_API.json':'659674509313dfa1c12460abe7e105c39165c130','WHOLE_INVERSE.json':'8240e2852ea6e96e310b4ef449e8b153328d0062','COMPARISON.json':'84358dfc3b0daef7721d163ff8367fe5c7bbc5af','NATIVE_SCOPE.json':'4f64b3d76851fac7c9118981f1bbd27cd8d54393'}
for f,s in expected.items():assert pin((A/f).read_bytes())['git_blob']==s
cmp=read(A/'COMPARISON.json');assert (cmp['pass'],cmp['fail'])==(496,0)
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert ns['owner']=='/root/runtime_setup' and ns['combined_same_subjects']=={'new':2,'retained':116,'total':118,'prints':11}
assert ns['stages']==[{'new':1,'retained':116,'total':117,'prints':3},{'new':1,'retained':117,'total':118,'prints':8}]
assert [x['source']['git_blob'] for x in subjects]==['8a53609f22e3ff38e8c7341a8ddf8776f95cbe94','ee76cc4407ef12540fc9463c75f71065285fe564']
oldcfg=read(P/'CONFIG.json');oldpr=read(P/'PROJECTION.json');oldimp=read(P/'IMPORTS.json')
oldattempt=P/'local_phase11_final_consumers_attempt01';oldg=read(oldattempt/'RESULT.json');olda=read(P/'AUTHENTICATION.json')
assert olda['fail_checks']==0 and olda['accepted_count']==oldg['pass_count']==0 and read(P/'ACCEPTED_ORIGINALS.json')==[]
assert oldg['failure_count']==oldg['blocked_count']==oldg['compiler_invocations']==1
assert oldg['results'][0]['source']==ns['original_failed_source'] and oldg['results'][0]['status']=='FAILURE' and oldg['results'][0]['object'] is None
assert oldg['results'][1]['status']=='BLOCKED_NOT_INVOKED' and oldg['results'][1]['compiler_invocations']==0 and not (oldattempt/'source_1').exists()
assert pin((oldattempt/'source_0/RESULT.json').read_bytes())==ns['original_result']
assert olda['global_result']==pin((oldattempt/'RESULT.json').read_bytes())
inv=read(A/'WHOLE_INVERSE.json');before=(oldattempt/'source_0/SOURCE.lean.txt').read_text();after=Path(subjects[0]['path']).read_text()
assert inv['baseline']==pin(before.encode())==ns['original_failed_source'] and inv['current']==pin(after.encode())==subjects[0]['source']
assert inv['baseline_full_text']==before and inv['current_full_text']==after and len(inv['edits'])==1
edit=inv['edits'][0];lo,hi=edit['baseline_char_start'],edit['baseline_char_end']
assert before[lo:hi]==edit['before'] and pin(edit['before'].encode())==edit['before_pin'] and pin(edit['after'].encode())==edit['after_pin']
assert before[:lo]+edit['after']+before[hi:]==after
assert after[:lo]+edit['before']+after[lo+len(edit['after']):]==before
assert edit['before'].count('prefix')==3 and edit['before'].replace('prefix','pref')==edit['after']
texts={};apis=[]
for f,oldf,cnt in [('SELECTED_API.json','AUTHOR_SELECTED_API.json',{'own':6,'called':11,'whole_sources':42,'prints':3}),('CLOSED_API.json','AUTHOR_CLOSED_API.json',{'own':17,'called':14,'whole_sources':43,'prints':8})]:
 api=read(A/f);oldapi=read(P/oldf);apis.append(api);assert api['counts']==oldapi['counts']==cnt
 whole={x['module']:x for x in api['whole_sources']};oldwhole={x['module']:x for x in oldapi['whole_sources']}
 assert set(whole)==set(oldwhole)
 for m,x in whole.items():
  assert pin(x['source_text'].encode())==x['pin']
  if m!=mods[0]:assert x['source_text']==oldwhole[m]['source_text'] and x['pin']==oldwhole[m]['pin']
  else:assert x['source_text']==after
  if m in texts:assert texts[m]['pin']==x['pin']
  texts[m]=x
 for section in ['own','called']:
  prior={(x['module'],x['qualified_name']):x for x in oldapi[section]}
  assert len(prior)==len(api[section])
  for x in api[section]:
   t=whole[x['module']]['source_text'];s=x['span'];old=prior[(x['module'],x['qualified_name'])]
   assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
   for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
   assert x['body']==old['body']
   if x['module']==mods[0] and x['name']=='caps_extend':assert old['type'].replace('prefix','pref')==x['type']
   else:assert x['type']==old['type']
for i,(x,api) in enumerate(zip(subjects,apis)):
 raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
 assert x['prints']==[p['selector'] for p in api['prints']]==oldcfg['sources'][i]['prints']
 assert x['dependencies']==oldcfg['sources'][i]['depends_on_subjects']
 assert re.findall(r'^import (\S+)',raw.decode(),re.M)==oldpr['complete_import_map'][x['module']]
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',raw.decode())
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert pin((P/'AUTHOR_IMPORTS.json').read_bytes())==ns['imports']
assert oldimp['status']=='EXACT_116_ORIGINALS_INSTALLED_READ_ONLY' and len(oldimp['installed'])==len({x['module'] for x in oldimp['installed']})==116
assert set(oldpr['complete_import_map'])=={x['module'] for x in oldimp['installed']}|set(mods)
assert oldpr['dependency_order'][-2:]==mods and oldcfg['scope']=={'subjects':2,'original_imports':116,'total_modules':118,'prints':11,'old_source_compiles':0,'original_endpoint_requests':0}
for i,m in enumerate(oldpr['dependency_order']):assert all(d=='Std' or d in oldpr['dependency_order'][:i] for d in oldpr['complete_import_map'][m])
for row in oldimp['installed']:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
cfg=copy.deepcopy(oldcfg);cfg['schema']='p196-local-phase11-selected-binder-repair-v1'
cfg['authorization']={'text':'Root explicitly released exact private-binder successor8a53609 for one changed-source invocation, followed only after PASS by unchanged uninvoked ee76. Complete496 source/interface checks, all116 accepted originals reused, limits unchanged.','source_scope':pin((A/'NATIVE_SCOPE.json').read_bytes()),'source_api':[pin((A/f).read_bytes()) for f in ['SELECTED_API.json','CLOSED_API.json']],'source_comparison':pin((A/'COMPARISON.json').read_bytes()),'source_inverse':pin((A/'WHOLE_INVERSE.json').read_bytes()),'scope':oldcfg['scope'],'prior_failed_result':pin((oldattempt/'source_0/RESULT.json').read_bytes()),'prior_global_result':pin((oldattempt/'RESULT.json').read_bytes()),'prior_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'accepted_import_inventory':pin((P/'IMPORTS.json').read_bytes()),'historical_source_authorization':oldcfg['authorization']}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':x['prints'],'prior_status':'CHANGED_PRIVATE_BINDER_FIRST_INVOCATION' if i==0 else 'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':x['dependencies']} for i,x in enumerate(subjects)]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1} and ns['limits']=={'wall_seconds':1200,'rss_bytes':6442450944,'threads':1}
old=(P/'run_local_phase11_final_consumers_once.py').read_text();new=old
edits=[('phase11_final_consumers','phase11_selected_binder_repair'),('phase11-final-consumers','phase11-selected-binder-repair'),('TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY','ONE_CHANGED_SELECTED_SOURCE_AND_ONE_UNINVOKED_CONSUMER_ACCEPTED_IMPORTS_RESTORE_ONLY')]
for a,b in edits:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(edits):back=back.replace(b,a)
assert back==old;ast.parse(new);assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);write(B/'IMPORTS.json',(P/'IMPORTS.json').read_bytes())
pr=copy.deepcopy(oldpr);pr['schema']='p196-phase11-selected-binder-repair-projection-v1';pr['source_scope']=pin((A/'NATIVE_SCOPE.json').read_bytes());pr['prior_projection']=pin((P/'PROJECTION.json').read_bytes());dump(B/'PROJECTION.json',pr)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in expected:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PREDECESSOR_'+f),(P/f).read_bytes())
write(B/'PREDECESSOR_GLOBAL_RESULT.json',(oldattempt/'RESULT.json').read_bytes())
for f in ['RESULT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:write(B/('PREDECESSOR_SOURCE_'+f),(oldattempt/'source_0'/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':oldcfg[k],'after':cfg[k]} for k in oldcfg if oldcfg[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in edits]})
write(B/'run_local_phase11_selected_binder_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':cfg['scope'],'config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'original_imports_reverified':116,'source_changes':'three private binder occurrences only'}))
