import os,sys,json,re,hashlib,pathlib,subprocess,time,fcntl,resource
ROOT=pathlib.Path(__file__).resolve().parent
BASE=pathlib.Path('/workspace/scratch/5c8c105226cc/fresh_restore')
LEAN=BASE/'runtime/lean-4.19.0-linux/bin/lean'
CHECKER=BASE/'runtime/checker_git/.lake/build/bin/lean4checker'
CHILD_ADDRESS_SPACE_LIMIT=6*1024*1024*1024
def limit_child_address_space():
 resource.setrlimit(resource.RLIMIT_AS,(CHILD_ADDRESS_SPACE_LIMIT,CHILD_ADDRESS_SPACE_LIMIT))
def pin(data):
 return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()}
def save(path,obj):
 path.write_text(json.dumps(obj,indent=2)+'\n')
key,module,auditrel=sys.argv[1:4]
out=ROOT/'runs'/key
out.mkdir(parents=True,exist_ok=True)
lock=open(ROOT/'NATIVE_LOCK','a')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
if (out/'START.json').exists(): raise RuntimeError('Existing invocation record: inspect receipt/process before choosing a repaired successor')
source=ROOT.joinpath(*module.split('.')).with_suffix('.lean')
audit=ROOT/auditrel
base_manifest=json.loads((BASE/'inputs/CLOSED_ACCEPTED_OBJECT_MANIFEST.json').read_text())
rows={x['module']:x for x in base_manifest['rows']}
if (ROOT/'inputs/RECOVERED_ACCEPTED_PROVIDERS.json').exists():
 rows.update(json.loads((ROOT/'inputs/RECOVERED_ACCEPTED_PROVIDERS.json').read_text())['providers'])
if (ROOT/'inputs/NEW_VERIFIED_PROVIDERS.json').exists():
 verified=json.loads((ROOT/'inputs/NEW_VERIFIED_PROVIDERS.json').read_text())['providers']
 for mod,row in verified.items():
  receipt=json.loads(pathlib.Path(row['authority']['result_file']).read_text())
  assert receipt['status']=='PASS' and receipt['module']==mod
  assert receipt['source']==row['source'] and receipt['object']==row['object']
 rows.update(verified)
providers={}
pending=[x for x in re.findall(r'^import\s+(\S+)',source.read_text(),re.M) if x.startswith('P196.')]
while pending:
 mod=pending.pop()
 if mod in providers: continue
 if mod not in rows: raise RuntimeError('Missing accepted provider '+mod)
 row=rows[mod]
 rel=pathlib.Path(*mod.split('.'))
 sp=pathlib.Path(row.get('local_source',str(BASE/'providers124/sources'/rel.with_suffix('.lean'))))
 op=pathlib.Path(row.get('local_object',str(BASE/'providers124/lib'/rel.with_suffix('.olean'))))
 expected_s=row.get('raw_source') or row['source']
 expected_o=row.get('raw_object') or row['object']
 actual_s=pin(sp.read_bytes()); actual_o=pin(op.read_bytes())
 assert all(actual_s[k]==expected_s[k] for k in ['bytes','sha256','git_blob']),(mod,'source identity')
 assert all(actual_o[k]==expected_o[k] for k in ['bytes','sha256','git_blob']),(mod,'object identity')
 actual_imports=re.findall(r'^import\s+(\S+)',sp.read_text(),re.M)
 assert actual_imports==row['imports'],(mod,'imports')
 providers[mod]={'source':actual_s,'object':actual_o,'source_path':str(sp),'object_path':str(op),'imports':actual_imports,'authority':row.get('original_authority',row.get('authority'))}
 pending.extend(x for x in actual_imports if x.startswith('P196.'))
for mod,record in providers.items():
 link=ROOT/'lib'/pathlib.Path(*mod.split('.')).with_suffix('.olean')
 link.parent.mkdir(parents=True,exist_ok=True)
 target=pathlib.Path(record['object_path'])
 if link.exists() or link.is_symlink():
  assert pin(link.read_bytes())==record['object'],(mod,'unified search root collision')
 else: link.symlink_to(target)
save(out/'ACCEPTED_DEPENDENCIES.json',{'provider_count':len(providers),'providers':providers,'compilations':0,'replays':0})
env=os.environ.copy()
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
env['LEAN_PATH']=os.pathsep.join([str(ROOT/'lib'),str(ROOT/'accepted/lib'),str(BASE/'providers124/lib')])
version=subprocess.run([str(LEAN),'--version'],cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout
assert 'version 4.19.0' in version,version
start={'status':'RUNNING','pid':os.getpid(),'module':module,'key':key,'source':pin(source.read_bytes()),'audit':pin(audit.read_bytes()),'lean_version':version.strip(),'lean_binary':pin(LEAN.read_bytes()),'checker_binary':pin(CHECKER.read_bytes()),'accepted_provider_count':len(providers),'start_epoch':time.time(),'child_address_space_limit_bytes':CHILD_ADDRESS_SPACE_LIMIT,'provider_compilations':0,'provider_replays':0,'external_native_entries_changed':False}
save(out/'START.json',start)
obj=ROOT/'lib'/pathlib.Path(*module.split('.')).with_suffix('.olean')
obj.parent.mkdir(parents=True,exist_ok=True)
aobj=ROOT/'lib'/pathlib.Path(auditrel).with_suffix('.olean')
aobj.parent.mkdir(parents=True,exist_ok=True)
stages=[
 ('compile',[str(LEAN),'-j','1','--profile','-o',str(obj),str(source.relative_to(ROOT))]),
 ('audit',[str(LEAN),'-j','1','-o',str(aobj),str(audit.relative_to(ROOT))]),
 ('kernel_replay',[str(CHECKER),'-v',module])]
receipt=dict(start);receipt['stages']=[]
for name,cmd in stages:
 t=time.monotonic()
 print(json.dumps({'stage':name,'command':cmd}),flush=True)
 log=out/(name+'.log')
 with open(log,'wb') as f:
  try:
   r=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=900,preexec_fn=limit_child_address_space)
   code=r.returncode
  except subprocess.TimeoutExpired: code=124
 record={'stage':name,'command':cmd,'returncode':code,'elapsed_seconds':time.monotonic()-t,'log':pin(log.read_bytes())}
 receipt['stages'].append(record)
 save(out/'PROGRESS.json',receipt)
 print(json.dumps(record),flush=True)
 if code!=0:
  receipt['status']='FAILED_'+name.upper()
  break
else: receipt['status']='PASS'
logs='\n'.join((out/(s['stage']+'.log')).read_text(errors='replace') for s in receipt['stages'])
matches=re.findall(r"depends on axioms: \[([^\]]*)\]",logs)
axioms=sorted({a.strip() for m in matches for a in m.split(',') if a.strip()})
receipt['axioms_observed']=axioms
receipt['axiom_free_reports']=len(re.findall(r"does not depend on any axioms",logs))
receipt['axiom_reports']=len(matches)+receipt['axiom_free_reports']
bad=sorted(set(axioms)-{'propext','Quot.sound','Classical.choice'})
if receipt['status']=='PASS' and (bad or not receipt['axiom_reports']):
 receipt['status']='FAILED_AXIOM_AUDIT';receipt['unexpected_axioms']=bad
if receipt['status']=='PASS':
 receipt['object']=pin(obj.read_bytes());receipt['object_path']=str(obj)
 receipt['audit_object']=pin(aobj.read_bytes())
receipt['end_epoch']=time.time()
receipt['maxrss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
save(out/'RESULT.json',receipt)
print(json.dumps(receipt),flush=True)
