import pathlib,json,hashlib,shutil,subprocess,sys
ROOT=pathlib.Path('/workspace/scratch/p196-388-N1122-high-native-v114')
C=json.loads((ROOT/'CONFIG.json').read_text())
def pin(p):
 p=pathlib.Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(p,obj):
 p=pathlib.Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 raw=obj if isinstance(obj,str) else json.dumps(obj,ensure_ascii=False,indent=2)+'\n'
 with p.open('x') as f:f.write(raw)
 return pin(p)
assert C['root']==str(ROOT)
assert not (ROOT/'PLAN.json').exists() and not (ROOT/'RESULT.json').exists()
assert [x for x in C['source'].splitlines() if x.startswith('import ')]==['import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction']
donor=pathlib.Path(C['accepted_donor_root']);dr=json.loads((donor/'RESULT.json').read_text())
assert pin(donor/'RESULT.json')['git_blob']==C['accepted_donor_result']
assert pin(donor/'PLAN.json')['git_blob']==C['accepted_donor_plan']
assert dr['status']=='THREEPASS_EXACT_SELECTED_TARGET'
write(ROOT/'evidence/DONOR_RESULT.json',(donor/'RESULT.json').read_text())
write(ROOT/'evidence/DONOR_PLAN.json',(donor/'PLAN.json').read_text())
closure=[]
for dep in C['dependencies']:
 rel=pathlib.Path(*dep['module'].split('.'))
 vals={}
 for group,suf,kind in [('sources','.lean','source'),('objects','.olean','object')]:
  src=donor/group/rel.with_suffix(suf);dst=ROOT/group/rel.with_suffix(suf)
  assert pin(src)['git_blob']==dep[kind]
  dst.parent.mkdir(parents=True,exist_ok=True)
  assert not dst.exists()
  shutil.copyfile(src,dst)
  assert pin(dst)['sha256']==pin(src)['sha256']
  vals[kind]=pin(dst);vals['copy_'+kind]=str(src)
 closure.append({'module':dep['module'],**vals,'authority':'Exact accepted L448 closure '+C['accepted_donor_result']+'; copy only'})
rel=pathlib.Path(*C['module'].split('.'))
sp=write(ROOT/'sources'/rel.with_suffix('.lean'),C['source'])
ap=write(ROOT/'audit/ImportedAudit.lean',C['audit'])
assert {k:sp[k] for k in C['sourcePin']}==C['sourcePin']
assert {k:ap[k] for k in C['auditPin']}==C['auditPin']
runner=pathlib.Path(C['runner_donor']);assert pin(runner)['git_blob']==C['runner_git']
rp=write(ROOT/'RUN.py',runner.read_text())
R=json.loads(pathlib.Path(C['runtime_input_donor']).read_text())
for k in ['compiler','checker']:
 assert pin(R[k])['sha256']==R[k+'SHA256']
foundation=closure[0]
d={'schema':'p196-388-N1122-first-native-input-v1','root':str(ROOT),'operator':388,'holder':370,'module':C['module'],'source':C['source'],'audit':C['audit'],'sourcePin':C['sourcePin'],'auditPin':C['auditPin'],'claim':C['claim'],'claim_record':'Root explicit separate300/defaultchecker120 first-native family. Corrected import descriptor preserved in CONFIG.','compiler':R['compiler'],'compilerSHA256':R['compilerSHA256'],'checker':R['checker'],'checkerSHA256':R['checkerSHA256'],'sysroot':R['sysroot'],'dependency':{'module':foundation['module'],'sourceSHA256':foundation['source']['sha256'],'objectSHA256':foundation['object']['sha256'],'acceptedKey':C['accepted_donor_result']+':Foundation-and-Prefix-copy-only'},'closure':{'rows':closure},'endpoints':C['endpoints'],'bounds':C['bounds'],'prior_native_calls':0,'prior_native_authority':'First target invocation explicitly assigned by Root370; no silent reset. NOPQ family118.64225107296079s remains separate.','qualification':'Exact unchanged source/audit; no accepted provider, author checker, old scalar, inverse or rank replay.','author':C['author'],'scope':C['scope']}
ip=write(ROOT/'INPUT.json',d)
mp=write(ROOT/'MATERIALIZATION.json',{'schema':'p196-388-copy-only-materialization-v1','root':str(ROOT),'module':C['module'],'source':sp,'audit':ap,'dependency_source':foundation['source'],'dependency_object':foundation['object'],'closure':closure,'runtime_verified':{'compiler':pin(R['compiler']),'checker':pin(R['checker'])},'accepted_source_and_object_copy_only':True,'native_calls':0})
prepared=subprocess.run([sys.executable,str(ROOT/'RUN.py'),str(ROOT),'prepare'],capture_output=True,text=True)
receipt={'exit_code':prepared.returncode,'stdout':prepared.stdout,'stderr':prepared.stderr,'configuration':pin(ROOT/'CONFIG.json'),'preparer':pin(__file__),'input':ip,'materialization':mp,'runner':rp,'native_calls':0}
ep=write(ROOT/'PREPARATION.json',receipt)
print(json.dumps({'exit_code':prepared.returncode,'input':ip,'materialization':mp,'runner':rp,'preparation':ep,'plan':pin(ROOT/'PLAN.json') if (ROOT/'PLAN.json').exists() else None,'stderr':prepared.stderr}))
raise SystemExit(prepared.returncode)
