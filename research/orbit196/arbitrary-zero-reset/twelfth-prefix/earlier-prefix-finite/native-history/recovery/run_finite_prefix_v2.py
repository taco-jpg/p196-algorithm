from pathlib import Path
import hashlib,json,os,re,resource,shutil,signal,subprocess,time
B=Path(__file__).resolve().parent
T=B/'finite-prefix-native'; R=B/'runtime36'; E=B/'exact38'
M='P196.Direct196Overflow.AZeroTwelfthEarlierPrefixFinite'; Q=M.replace('.','/')
S=T/'sources'/(Q+'.lean'); A=T/'sources/ImportedAudits/AZeroTwelfthEarlierPrefixFinite.full3.lean'
O=T/'objects'; D=T/'attempts2'
def ident(p):
 b=p.read_bytes()
 return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def rss(pgid):
 total=0
 for p in Path('/proc').iterdir():
  if not p.name.isdigit():continue
  try:
   x=(p/'stat').read_text();a=x[x.rfind(')')+2:].split()
   if int(a[2])!=pgid:continue
   total+=sum(int(l.split()[1])*1024 for l in (p/'status').read_text().splitlines() if l.startswith('VmRSS:'))
  except (FileNotFoundError,ProcessLookupError,PermissionError,ValueError):pass
 return total
assert ident(S)['sha256']=='8d499b032eae25be9e3ee686a9839751196a0f59ed78ba96a4b40df6c0115fe3'
assert ident(A)['sha256']=='591c7f4ce021f2624f14ee5fe7b4585b96942f53710fb9d0a6e4a6ae2b0cfe52'
assert not D.exists(),'Existing attempts; no implicit rerun.'
D.mkdir(parents=True);(O/Path(Q).parent).mkdir(parents=True,exist_ok=True);(O/'ImportedAudits').mkdir(exist_ok=True)
iv=json.loads((E/'EXACT38_INVENTORY.json').read_text());sr={x['module']:x for x in iv['files'] if x['extension']=='lean'}
for x in iv['files']:
 y=ident(E/x['destination']);assert all(y[k]==x[k] for k in ['bytes','sha256','git_blob']),x['destination']
nodes={};active=set()
def visit(m):
 if m in nodes:return
 assert m not in active,m
 active.add(m)
 p=S if m==M else E/sr[m]['destination']
 deps=re.findall(r'^import\s+(P196\.[A-Za-z0-9_.]+)\s*$',p.read_text(),re.M)
 for dep in deps:visit(dep)
 nodes[m]=dict(module=m,**ident(p),imports=deps);active.remove(m)
visit(M)
copied=[]
for x in iv['files']:
 if x['extension'] not in ['olean','ilean']:continue
 origin=E/x['destination'];dest=O/Path(x['destination']).relative_to('objects')
 assert not dest.exists(),str(dest)
 dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(origin,dest)
 z=ident(dest);assert all(z[k]==x[k] for k in ['bytes','sha256','git_blob'])
 copied.append(dict(module=x['module'],extension=x['extension'],origin=ident(origin),destination=z))
save(T/'OBJECT_COPY_V2.json',dict(records=copied,count=len(copied),proof_calls=0))
prior=json.loads((T/'NATIVE_RESULT.json').read_text())
assert prior['native_calls']==1 and prior['results'][0]['exit_code']==1 and prior['aggregate_active_seconds']<1
lean=R/'lean4/bin/lean';checker=R/'checker/.lake/build/bin/lean4checker'
assert ident(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert ident(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ev=dict(LEAN_PATH=str(O),LEAN_SYSROOT=str(R/'lean4'),NO_COLOR='1')
env=os.environ.copy();env.update(ev)
flags=['-j1','-DwarningAsError=true','-DElab.async=false']
jobs=[
 dict(id='compile',argv=[str(lean),*flags,'-o',str(O/(Q+'.olean')),'-i',str(O/(Q+'.ilean')),Q+'.lean']),
 dict(id='full3_audit',argv=[str(lean),*flags,'-o',str(O/'ImportedAudits/AZeroTwelfthEarlierPrefixFinite.full3.olean'),'-i',str(O/'ImportedAudits/AZeroTwelfthEarlierPrefixFinite.full3.ilean'),'ImportedAudits/AZeroTwelfthEarlierPrefixFinite.full3.lean']),
 dict(id='official_default_replay',argv=[str(checker),'--verbose',M])]
plan=dict(schema='p196-manager365-earlier-prefix-finite-native-plan-v2',prior_failure=ident(T/'NATIVE_RESULT.json'),repair='Exact76object copies into the single Lean module root; source and audit unchanged',owner=365,task='p196-manager365-earlier-prefix-three-finite-equalities-native',module=M,source=ident(S),audit=ident(A),public_arities=[0,0,0],source_body='Exact definitions and three finite equalities extracted unchanged from565d4b022ba3b0ea99087dc031ad24494cbe9ae9; namespace/imports only changed',scope='Three finite list equalities; no actual-row membership or P196 closure',dependencies=list(nodes.values()),source_nodes=len(nodes),source_edges=sum(len(x['imports']) for x in nodes.values()),preflight_records=114,runtime=ident(lean),checker=ident(checker),environment=ev,aggregate_active_seconds=180,address_space_bytes=8*1024**3,rss_bytes=3*1024**3,cleanup_seconds=5,failed_attempts_count=True,jobs=jobs)
save(T/'NATIVE_PLAN_V2.json',plan);save(T/'PREFLIGHT_V2.json',dict(status='PASS',records=114,nodes=len(nodes),edges=plan['source_edges'],native_calls=0))
results=[];elapsed_total=prior['aggregate_active_seconds'];obj=None
for j in jobs:
 assert elapsed_total<179.8
 if j['id']!='compile':assert ident(O/(Q+'.olean'))==obj
 t=time.monotonic();v=dict(**j,cwd=str(T/'sources'),environment=ev,wall_start_unix=time.time(),remaining_seconds=180-elapsed_total,source=ident(S),audit=ident(A))
 save(D/(j['id']+'.started.json'),v);op=D/(j['id']+'.stdout');ep=D/(j['id']+'.stderr')
 before=resource.getrusage(resource.RUSAGE_CHILDREN);reason=None;peak=0;cleanup=0.
 with op.open('wb') as out,ep.open('wb') as err:
  p=subprocess.Popen(j['argv'],cwd=T/'sources',env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=limit)
  while p.poll() is None:
   dt=time.monotonic()-t;mem=rss(p.pid);peak=max(peak,mem)
   if elapsed_total+dt>=179.8:reason='AGGREGATE_WALL_LIMIT'
   elif mem>3*1024**3:reason='RSS_LIMIT'
   if reason:
    os.killpg(p.pid,signal.SIGKILL);kt=time.monotonic()
    try:p.wait(timeout=5)
    except subprocess.TimeoutExpired:reason+=';CLEANUP_TIMEOUT'
    cleanup=time.monotonic()-kt;break
   time.sleep(.05)
 dt=time.monotonic()-t;elapsed_total+=dt;after=resource.getrusage(resource.RUSAGE_CHILDREN)
 out=op.read_text(errors='replace');err=ep.read_text(errors='replace')
 reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out,re.M)
 axioms=sorted({a.strip() for _,line in reports for a in line.split(',') if a.strip()})
 good=p.returncode==0 and reason is None and set(axioms)<={'propext','Quot.sound','Classical.choice'}
 if j['id'] in ['compile','full3_audit']:good=good and len(reports)==3
 v.update(exit_code=p.returncode,status='PASS' if good else 'FAILED',limit_reason=reason,elapsed_seconds=dt,aggregate_active_seconds=elapsed_total,cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,sampled_peak_rss_bytes=peak,rusage_maxrss_kib=after.ru_maxrss,cleanup_seconds=cleanup,stdout=out,stderr=err,stdout_identity=ident(op),stderr_identity=ident(ep),axiom_reports=reports,observed_axioms=axioms)
 if j['id']=='compile' and good:obj=ident(O/(Q+'.olean'));v.update(output_object=obj,output_ilean=ident(O/(Q+'.ilean')))
 if j['id']!='compile' and obj:v['same_object_after']=ident(O/(Q+'.olean'))==obj
 save(D/(j['id']+'.json'),v);results.append(v)
 print(json.dumps(dict(stage=j['id'],status=v['status'],elapsed=dt,aggregate=elapsed_total,axioms=axioms,stdout=out[-2500:],stderr=err[-2500:])),flush=True)
 if not good:break
save(T/'NATIVE_RESULT_V2.json',dict(schema='p196-manager365-earlier-prefix-finite-native-result-v2',prior_failure=ident(T/'NATIVE_RESULT.json'),prior_native_calls=prior['native_calls'],status='PASS' if len(results)==3 and all(x['status']=='PASS' for x in results) else 'FAILED_INDIVIDUAL_RESULTS_PRESERVED',module=M,source=ident(S),audit=ident(A),object=obj,results=results,aggregate_active_seconds=elapsed_total,native_calls=prior['native_calls']+len(results),new_native_calls=len(results),public_endpoints=3,public_arities=[0,0,0],P196='UNDECIDED',whole_branch_closures=0,actual_membership_verified=False))
