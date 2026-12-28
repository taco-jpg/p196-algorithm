from pathlib import Path
import hashlib,json,os,re,resource,shutil,signal,subprocess,time
B=Path(__file__).resolve().parent;T=B/'foundation48-native';R=B/'runtime36';E=B/'exact38';O=T/'objects';D=T/'attempts'
C=json.loads((T/'CONFIG.json').read_text())
def ident(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def rss(pgid):
 total=0
 for p in Path('/proc').iterdir():
  if not p.name.isdigit():continue
  try:
   v=(p/'stat').read_text();a=v[v.rfind(')')+2:].split()
   if int(a[2])!=pgid:continue
   total+=sum(int(l.split()[1])*1024 for l in (p/'status').read_text().splitlines() if l.startswith('VmRSS:'))
  except (FileNotFoundError,ProcessLookupError,PermissionError,ValueError):pass
 return total
assert not D.exists() and not O.exists(),'Existing native directory; no implicit rerun.'
D.mkdir(parents=True);O.mkdir();(O/'ImportedAudits').mkdir()
iv=json.loads((E/'EXACT38_INVENTORY.json').read_text());iv['files']=[r for r in iv['files'] if r['module'] in C['context_modules']];sr={r['module']:E/r['destination'] for r in iv['files'] if r['extension']=='lean'}
for x in C['modules']:
 s=T/x['source'];a=T/x['audit'];assert ident(s)['sha256']==x['source_sha'];assert ident(a)['sha256']==x['audit_sha'];sr[x['module']]=s
copied=[]
for x in iv['files']:
 p=E/x['destination'];got=ident(p);assert all(got[k]==x[k] for k in ['bytes','sha256','git_blob'])
 if x['extension'] in ['olean','ilean']:
  q=O/Path(x['destination']).relative_to('objects');q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
  dest=ident(q);assert all(dest[k]==x[k] for k in ['bytes','sha256','git_blob'])
  copied.append(dict(module=x['module'],extension=x['extension'],origin=got,destination=dest))
save(T/'OBJECT_COPY.json',dict(records=copied,count=len(copied),proof_calls=0))
nodes={};active=set()
def visit(m):
 if m in nodes:return
 assert m not in active,m
 active.add(m);p=sr[m];deps=re.findall(r'^import\s+(P196\.[A-Za-z0-9_.]+)\s*$',p.read_text(),re.M)
 for dep in deps:visit(dep)
 nodes[m]=dict(module=m,**ident(p),imports=deps);active.remove(m)
for x in C['modules']:visit(x['module'])
lean=R/'lean4/bin/lean';checker=R/'checker/.lake/build/bin/lean4checker'
assert ident(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert ident(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ev=dict(LEAN_PATH=str(O),LEAN_SYSROOT=str(R/'lean4'),NO_COLOR='1');env=os.environ.copy();env.update(ev)
jobs=[];flags=['-j1','-DwarningAsError=true','-DElab.async=false']
for x in C['modules']:
 m=x['module'];rel=m.replace('.','/');(O/Path(rel).parent).mkdir(parents=True,exist_ok=True)
 stem=m.split('.')[-1];auditrel=str(Path(x['audit']).relative_to('sources'))
 jobs.extend([
 dict(id=stem+'.compile',module=m,kind='compile',expected_reports=x['reports'],argv=[str(lean),*flags,'-o',str(O/(rel+'.olean')),'-i',str(O/(rel+'.ilean')),str(Path(x['source']).relative_to('sources'))]),
 dict(id=stem+'.full_audit',module=m,kind='audit',expected_reports=x['reports'],argv=[str(lean),*flags,'-o',str(O/('ImportedAudits/'+Path(auditrel).stem+'.olean')),'-i',str(O/('ImportedAudits/'+Path(auditrel).stem+'.ilean')),auditrel]),
 dict(id=stem+'.default_replay',module=m,kind='replay',expected_reports=0,argv=[str(checker),'--verbose',m])])
plan=dict(schema='p196-manager365-foundation48-native-plan-v1',config=C,owner=365,task_fence=1,selected=[dict(module=x['module'],source=ident(T/x['source']),audit=ident(T/x['audit']),arities=x['arities']) for x in C['modules']],dependencies=list(nodes.values()),source_nodes=len(nodes),source_edges=sum(len(x['imports']) for x in nodes.values()),preflight_records=3,runtime=ident(lean),checker=ident(checker),environment=ev,per_module_aggregate_active_seconds=180,address_space_bytes=8*1024**3,sampled_rss_bytes=3*1024**3,cleanup_seconds=5,failed_attempts_count=True,jobs=jobs)
save(T/'NATIVE_PLAN.json',plan);save(T/'PREFLIGHT.json',dict(status='PASS',records=3,nodes=len(nodes),edges=plan['source_edges'],native_calls=0))
spent={x['module']:0. for x in C['modules']};objects={};results=[]
for j in jobs:
 m=j['module'];rel=m.replace('.','/');assert spent[m]<179.8
 if j['kind']!='compile':assert ident(O/(rel+'.olean'))==objects[m]
 for mod,obj in objects.items():assert ident(O/(mod.replace('.','/')+'.olean'))==obj
 start=time.monotonic();rec=dict(**j,cwd=str(T/'sources'),environment=ev,wall_start_unix=time.time(),remaining_seconds=180-spent[m]);save(D/(j['id']+'.started.json'),rec)
 op=D/(j['id']+'.stdout');ep=D/(j['id']+'.stderr');before=resource.getrusage(resource.RUSAGE_CHILDREN);reason=None;peak=0;cleanup=0.
 with op.open('wb') as out,ep.open('wb') as err:
  p=subprocess.Popen(j['argv'],cwd=T/'sources',env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=limit)
  while p.poll() is None:
   dt=time.monotonic()-start;mem=rss(p.pid);peak=max(peak,mem)
   if spent[m]+dt>=179.8:reason='MODULE_AGGREGATE_WALL_LIMIT'
   elif mem>3*1024**3:reason='RSS_LIMIT'
   if reason:
    os.killpg(p.pid,signal.SIGKILL);kt=time.monotonic()
    try:p.wait(timeout=5)
    except subprocess.TimeoutExpired:reason+=';CLEANUP_TIMEOUT'
    cleanup=time.monotonic()-kt;break
   time.sleep(.05)
 dt=time.monotonic()-start;spent[m]+=dt;after=resource.getrusage(resource.RUSAGE_CHILDREN);out=op.read_text(errors='replace');err=ep.read_text(errors='replace')
 reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out,re.M);axioms=sorted({a.strip() for _,line in reports for a in line.split(',') if a.strip()})
 good=p.returncode==0 and reason is None and set(axioms)<={'propext','Quot.sound','Classical.choice'}
 if j['kind']!='replay':good=good and len(reports)==j['expected_reports']
 rec.update(exit_code=p.returncode,status='PASS' if good else 'FAILED',limit_reason=reason,elapsed_seconds=dt,module_aggregate_seconds=spent[m],cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,sampled_peak_rss_bytes=peak,rusage_maxrss_kib=after.ru_maxrss,cleanup_seconds=cleanup,stdout=out,stderr=err,stdout_identity=ident(op),stderr_identity=ident(ep),axiom_reports=reports,observed_axioms=axioms)
 if j['kind']=='compile' and good:objects[m]=ident(O/(rel+'.olean'));rec.update(output_object=objects[m],output_ilean=ident(O/(rel+'.ilean')))
 if j['kind']!='compile' and m in objects:rec['same_object_after']=ident(O/(rel+'.olean'))==objects[m]
 save(D/(j['id']+'.json'),rec);results.append(rec)
 print(json.dumps(dict(stage=j['id'],status=rec['status'],elapsed=dt,module_aggregate=spent[m],axioms=axioms,stdout=out[-2200:],stderr=err[-2200:])),flush=True)
 if not good:break
save(T/'NATIVE_RESULT.json',dict(schema='p196-manager365-foundation48-native-result-v1',status='PASS' if len(results)==3*len(C['modules']) and all(x['status']=='PASS' for x in results) else 'FAILED_INDIVIDUAL_RESULTS_PRESERVED',config=C,objects=objects,results=results,per_module_active_seconds=spent,native_calls=len(results),P196='UNDECIDED',whole_branch_closures=0))
