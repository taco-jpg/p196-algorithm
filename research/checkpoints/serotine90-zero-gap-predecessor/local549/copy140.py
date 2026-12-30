import hashlib,json,os,pathlib,re,zipfile
P=pathlib.Path
root=P('/workspace/shared/p196-root838-recovery549')
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
def check(b,w):
 g=ident(b)
 for k in ('bytes','sha256','git_blob'):
  if g[k]!=w[k]:raise RuntimeError('identity mismatch '+k)
 return g
def put(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():
  if path.read_bytes()!=b:raise RuntimeError('existing mismatch '+str(path))
 else:path.write_bytes(b)
 return ident(b)
old='/home/runner/work/_temp/p196-g1-remaining26-first-native-evidence/'
with zipfile.ZipFile(root/'OriginalG1_52639625080.zip') as z:
 manifest=z.read('Manifest.json')
 assert ident(manifest)['git_blob']=='387fda70fd956d36d9c048e92cca7162c2a88245'
 m=json.loads(manifest)
 raw=z.read('context/RESTORED_PROVIDERS.json')
 assert ident(raw)=={'bytes':235589,'git_blob':'1e8932974670995fed51d7f296fb61b308ae4835','sha256':'dae45b90487e4562cb146e85c1743d87053ee47e48ecb5b464e036734eed29ea'}
 c=json.loads(raw);assert len(c['providers'])==139
 selection=m['providers']+m['supplemental_providers']
 assert len(selection)==139
 selected={p['module']:p for p in selection}
 changes=[];copied=0
 for p in c['providers']:
  assert p['module'] in selected
  for kind,member in p['members'].items():
   path=member['context_path'];assert path.startswith(old+'context/')
   b=z.read(path[len(old):]);check(b,member['identity'])
   target=root/path[len(old):]
   put(target,b);target.chmod(0o444);copied+=1
   changes.append({'old':path,'new':str(target),'identity':member['identity']})
   member['context_path']=str(target)
  for kind in ['source','object']:
   assert p['members'][kind]['identity']['sha256']==selected[p['module']][kind]['sha256']
   assert p['members'][kind]['identity']['bytes']==selected[p['module']][kind]['bytes']
 original=z.read('native/0/RESULT.json');assert ident(original)['git_blob']=='9fb7b92015230e78e420dc4ec588bdd567790130'
 a=json.loads(original);assert a['status']=='PASS'
 assert a['source']['identity']['git_blob']=='5d9ae882f63c26118af1b2f598e1294c1744dea2'
 assert a['audit']['identity']['git_blob']=='9f576dbdc2e226c252a5ab62e59349ca4966a23c'
 assert a['object']['identity']['git_blob']=='be376aec808b40504bef2eef76291dd54a863cf2'
 assert [s['stage'] for s in a['stages']]==['compile','official-replay','imported-full-audit']
 for stage in a['stages']:
  assert stage['returncode']==0 and not stage.get('timeout',False)
  assert stage['cpu_limit_seconds']==180 and stage['wall_limit_seconds']==210
  check(z.read(stage['log']['path'][len(old):]),stage['log']['identity'])
 endpoints=m['targets'][0]['axiom_endpoints']
 assert set(endpoints)==set(a['observed_axioms']) and len(endpoints)==4
 assert all(set(v)<=set(['propext','Classical.choice','Quot.sound']) for v in a['observed_axioms'].values())
 new={'module':a['module'],'members':{},'provenance':{'kind':'original-three-gate-receipt','receipt':ident(original),'run':52639625080,'job':162897890679,'source_commit':a['source_commit']},'recompiled':False,'replayed':False}
 for kind in ['source','audit','object']:
  p=a[kind]['path'];assert p.startswith(old)
  b=z.read(p[len(old):]);check(b,a[kind]['identity'])
  sub={'source':'sources','audit':'audits','object':'lib'}[kind]
  ext='.olean' if kind=='object' else '.lean'
  target=root/'context'/sub/P(*a['module'].split('.')).with_suffix(ext)
  put(target,b);target.chmod(0o444);copied+=1
  new['members'][kind]={'context_path':str(target),'identity':a[kind]['identity']}
 new['imports']=re.findall(r'^import\s+(\S+)',P(new['members']['source']['context_path']).read_text(),re.M)
 assert new['module'] not in {p['module'] for p in c['providers']}
 c['providers'].append(new);c['provider_count']=140;c['LEAN_PATH']=str(root/'context/lib')
 c['local_relocation']={'original_context':ident(raw),'original_archive_sha256':'180ef45274ba08cf5a73818ce0d0b811ffcbd827b03eb87eff67fae5a94f8e4f','accepted_new_receipt':ident(original),'path_only_relocations':changes,'provider_rebuilds':0,'provider_replays':0}
 c['status']='EXACT_140_ACCEPTED_PROVIDERS_COPIED_NO_NATIVE'
 for n in z.namelist():
  if n in ['RESULT.json','Manifest.json','PLAN-0.json','PLAN-1.json','STAGES.json'] or (n.startswith(('native/0/','native/1/')) and not '/lib/' in n):
   assert '..' not in P(n).parts
   put(root/'original-evidence'/n,z.read(n))
 put(root/'original-evidence/context-original.json',raw)
 body=(json.dumps(c,indent=2,sort_keys=True)+'\n').encode();put(root/'context/RESTORED_PROVIDERS140.json',body)
 receipt={'schema':'p196.root838.local-copy140.v1','status':'PASS_DATA_COPY_ONLY','original_artifact':18195305828,'original_context':ident(raw),'context':ident(body),'providers':140,'files_checked_copied':copied,'native_calls':0,'accepted_compile_replay_repeats':0}
 put(root/'COPY140_RECEIPT.json',(json.dumps(receipt,indent=2)+'\n').encode())
 print(json.dumps(receipt))
