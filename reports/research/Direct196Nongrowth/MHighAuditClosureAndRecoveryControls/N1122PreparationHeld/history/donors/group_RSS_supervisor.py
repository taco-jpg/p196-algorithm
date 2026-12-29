from pathlib import Path
import hashlib,json,os,re,resource,shutil,signal,subprocess,sys,time,datetime,traceback
B=Path(__file__).resolve().parent
R=B.parent/'runtime36'
E=B.parent/'exact38'
M=None
F='P196.Foundations.LychrelDigitSums'
def ident(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
def save(p,x):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+'\n')
def members(g):
 found=[];rss=0;vms=0
 for p in Path('/proc').iterdir():
  if not p.name.isdigit():continue
  try:
   raw=(p/'stat').read_text();a=raw[raw.rfind(')')+2:].split()
   if int(a[2])!=g:continue
   d={}
   for line in (p/'status').read_text().splitlines():
    if line.startswith(('VmRSS:','VmSize:')):d[line.split(':')[0]]=int(line.split()[1])*1024
   found.append(dict(pid=int(p.name),state=a[0],rss=d.get('VmRSS',0),vms=d.get('VmSize',0)))
   rss+=d.get('VmRSS',0);vms+=d.get('VmSize',0)
  except (FileNotFoundError,ProcessLookupError,PermissionError,ValueError):pass
 return found,rss,vms
def cap():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CORE,(0,0))
I=json.loads((B/'INPUT.json').read_text())
M=I['module']
if sys.argv[1]=='prepare':
 assert not (B/'NATIVE_PLAN.json').exists() and not (B/'attempts').exists()
 s=B/'sources'/Path(M.replace('.','/')+'.lean');a=B/'audit/ImportedAudit.lean'
 for p,content,want in [(s,I['source'],I['selected']['source']),(a,I['audit'],I['selected']['audit'])]:
  assert not p.exists();p.parent.mkdir(parents=True,exist_ok=True);p.write_text(content);assert ident(p)['git_blob']==want
 assert re.findall(r'^import\s+(P196\.[A-Za-z0-9_.]+)\s*$',s.read_text(),re.M)==I['direct_imports']
 support=[];source_paths={M:s}
 for rec in I['support_records']:
  p=Path(rec['path']);got=ident(p);assert same(got,rec)
  rel=Path(rec['destination']);assert not rel.is_absolute() and '..' not in rel.parts
  q=B/rel;assert not q.exists();q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q);dest=ident(q);assert same(dest,rec)
  support.append(dict(module=rec['module'],extension=rec['extension'],origin=got,destination=dest))
  if rec['extension']=='lean':source_paths[rec['module']]=q
 assert len(support)==I['support_files']
 graph={m:re.findall(r'^import\s+(P196\.[A-Za-z0-9_.]+)\s*$',p.read_text(),re.M) for m,p in source_paths.items()}
 seen=set();active=set()
 def visit(m):
  assert m in graph,m
  assert m not in active,m
  if m in seen:return
  active.add(m)
  for d in graph[m]:visit(d)
  active.remove(m);seen.add(m)
 visit(M)
 assert seen==set(source_paths) and len(seen)==I['source_nodes']
 assert sum(len(v) for v in graph.values())==I['source_edges']
 runtime=json.loads((B.parent/'mle6-native/RUNTIME_RECEIPT.json').read_text())['records']
 for rec in runtime:assert same(ident(Path(rec['path'])),rec)
 assert any(r['sha256']=='2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d' for r in runtime)
 lean=R/'lean4/bin/lean';checker=R/'checker/.lake/build/bin/lean4checker';O=B/'objects';rel=M.replace('.','/')
 (O/Path(rel).parent).mkdir(parents=True,exist_ok=True);(O/'ImportedAudits').mkdir(parents=True,exist_ok=True)
 flags=['-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false']
 obj=[O/(rel+'.olean'),O/(rel+'.ilean')]
 aud=[O/'ImportedAudits/SelectedAudit.olean',O/'ImportedAudits/SelectedAudit.ilean']
 jobs=[
 dict(id='01',kind='compile',input=str(s),outputs=list(map(str,obj)),argv=[str(lean),*flags,'-o',str(obj[0]),'-i',str(obj[1]),str(s)]),
 dict(id='02',kind='official_default_replay',input=str(obj[0]),outputs=[],argv=[str(checker),M]),
 dict(id='03',kind='full_imported_audit',input=str(a),outputs=list(map(str,aud)),argv=[str(lean),*flags,'-o',str(aud[0]),'-i',str(aud[1]),str(a)])]
 if I.get('mode')=='audit_only':
  for rec in I['reuse_products']:
   origin=ident(Path(rec['path']));assert same(origin,rec)
   dest=B/'objects'/Path(M.replace('.','/')+Path(rec['path']).suffix)
   assert not dest.exists();dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(rec['path'],dest)
   got=ident(dest);assert same(got,rec)
   support.append(dict(extension=dest.suffix.lstrip('.'),origin=origin,destination=got,reused_current_module=True))
  assert len(I['reuse_products'])==2
  jobs=[jobs[2]];jobs[0]['id']='04'
 P=dict(schema='p196-manager365-foundation-scoped-native-plan-v1',owner=365,task=I['claim']['task'],source=ident(s),audit=ident(a),peer_review=I['peer_review_blob'],peer_index=I['handoff_blob'],prior_native_history=I.get('prior_native_history'),continuation_mode=I.get('mode','full'),charged_active_before=I.get('charged_active_before',0),charged_cleanup_before=I.get('charged_cleanup_before',0),correction=I.get('correction'),source_nodes=I['source_nodes'],source_edges=I['source_edges'],dependency_graph=graph,public_endpoints=I['expected'],primary_arities=I['arities'],support=support,runtime=runtime,runner=ident(Path(__file__)),environment=dict(LEAN_SYSROOT=str(R/'lean4'),LEAN_PATH=str(O),NO_COLOR='1'),cwd=str(B),jobs=jobs,bounds=dict(module_active_seconds=180,module_cleanup_seconds=5,replay_seconds=30,sampled_group_rss_bytes=3*1024**3,address_space_bytes=8*1024**3),selected_source_and_audit_edits=0,support_native_calls=0,old_witness_native_calls=0,prior_attempts=0,P196='UNDECIDED',activation=False)
 save(B/'NATIVE_PLAN.json',P);print(json.dumps(dict(status='PREPARED_NO_NATIVE_CALLS',plan=ident(B/'NATIVE_PLAN.json'),runner=ident(Path(__file__)),support_files=len(support),runtime_files=len(runtime))),flush=True);sys.exit(0)
assert sys.argv[1]=='run'
P=json.loads((B/'NATIVE_PLAN.json').read_text());A=json.loads((B/'ACTIVATION.json').read_text())
assert A['authorized'] and A['plan_git_blob']==ident(B/'NATIVE_PLAN.json')['git_blob'] and A['runner_git_blob']==ident(Path(__file__))['git_blob']
pub=json.loads((B/'ACTIVATION_PUBLICATION.json').read_text())
assert pub['literal_readback'] and pub['git_blob']==ident(B/'ACTIVATION.json')['git_blob']
assert A['task']['taskId']==P['task']['taskId'] and A['task']['agentNumber']==365 and A['task']['fence']==P['task']['fence']
assert time.time()*1000<A['task']['expiresAt']
assert not (B/'attempts').exists(),'No implicit retry'
(B/'attempts').mkdir()
kept=[r['destination'] for r in P['support'] if r.get('reused_current_module')];results=[];spent=float(I.get('charged_active_before',0));clean=float(I.get('charged_cleanup_before',0))
def validate():
 vals=[]
 for r in P['support']:
  for role in ['origin','destination']:
   got=ident(Path(r[role]['path']));assert same(got,r[role]);vals.append(dict(role='support_'+role,identity=got))
 for r in P['runtime']:
  got=ident(Path(r['path']));assert same(got,r);vals.append(dict(role='runtime',identity=got))
 for role in ['source','audit']:
  got=ident(Path(P[role]['path']));assert same(got,P[role]);vals.append(dict(role=role,identity=got))
 for r in kept:
  got=ident(Path(r['path']));assert same(got,r);vals.append(dict(role='retained_product',identity=got))
 return vals
for job in P['jobs']:
 assert time.time()*1000<A['task']['expiresAt']
 assert spent<179.8 and clean<5
 ctx=validate();D=B/'attempts'/job['id'];D.mkdir()
 for p in job['outputs']:assert not Path(p).exists()
 pre=dict(job=job,task=A['task'],plan=ident(B/'NATIVE_PLAN.json'),activation=ident(B/'ACTIVATION.json'),context=ctx,spent_before=spent,cleanup_before=clean,input=ident(Path(job['input'])))
 save(D/'PRELAUNCH.json',pre)
 env=os.environ.copy();env.update(P['environment'])
 outp=D/'stdout';errp=D/'stderr';start=time.monotonic();proc=None;reason=None;exception=None;peak=0;peakv=0;count=0
 before=resource.getrusage(resource.RUSAGE_CHILDREN)
 with outp.open('wb') as out,errp.open('wb') as err:
  try:
   proc=subprocess.Popen(job['argv'],cwd=P['cwd'],env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=cap)
   save(D/'STARTED.json',dict(pid=proc.pid,pgid=proc.pid,wall_start_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),prelaunch=ident(D/'PRELAUNCH.json')))
   while proc.poll() is None:
    group,mem,vms=members(proc.pid);count+=1;peak=max(peak,mem);peakv=max(peakv,vms);dt=time.monotonic()-start
    if spent+dt>=179.8:reason='MODULE_ACTIVE_LIMIT'
    elif job['kind']=='official_default_replay' and dt>=29.8:reason='REPLAY_LIMIT'
    elif mem>3*1024**3:reason='GROUP_RSS_LIMIT'
    if reason:break
    time.sleep(.05)
  except Exception:
   exception=traceback.format_exc();reason='PROCESS_OR_OBSERVER_EXCEPTION'
 active=time.monotonic()-start;ct=time.monotonic();killed=False;cerr=None
 if proc is not None:
  group,_,_=members(proc.pid)
  if proc.poll() is None or group:
   try:os.killpg(proc.pid,signal.SIGKILL);killed=True
   except ProcessLookupError:pass
  try:proc.wait(timeout=max(.001,5-clean-(time.monotonic()-ct)))
  except subprocess.TimeoutExpired:cerr='LEADER_REAP_LIMIT'
  while True:
   group,_,_=members(proc.pid);live=[x for x in group if x['state']!='Z']
   if not live:break
   if clean+time.monotonic()-ct>=5:cerr='GROUP_CLEANUP_LIMIT';break
   try:os.killpg(proc.pid,signal.SIGKILL);killed=True
   except ProcessLookupError:pass
   time.sleep(.02)
 else:group=[];live=[]
 cleanup=time.monotonic()-ct;spent+=active;clean+=cleanup;after=resource.getrusage(resource.RUSAGE_CHILDREN)
 save(D/'PROCESS_OUTCOME.json',dict(exit_code=proc.returncode if proc else None,limit_reason=reason,exception=exception,active_seconds=active,cumulative_active_seconds=spent,cleanup_seconds=cleanup,cumulative_cleanup_seconds=clean,cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,sampled_peak_group_rss_bytes=peak,sampled_peak_group_virtual_bytes=peakv,rss_sample_count=count,rusage_maxrss_kib=after.ru_maxrss,kill_sent=killed,cleanup_error=cerr,remaining_group_members=group,remaining_live_group_members=live,group_vacancy_checked=True))
 stdout=outp.read_text(errors='replace');stderr=errp.read_text(errors='replace')
 reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",stdout,re.M)
 axioms=sorted({x.strip() for _,v in reports for x in v.split(',') if x.strip()})
 expected=I['compile_expected'] if job['kind']=='compile' else ([] if job['kind']=='official_default_replay' else I['expected'])
 products=[ident(Path(p)) for p in job['outputs'] if Path(p).exists()]
 after_error=None
 try:afterctx=validate()
 except Exception:afterctx=[];after_error=traceback.format_exc()
 save(D/'CONTEXT_AFTER.json',dict(records=afterctx,error=after_error))
 ok=proc is not None and proc.returncode==0 and reason is None and exception is None and cerr is None and not live and spent<=180 and clean<=5 and after_error is None and [n for n,_ in reports]==expected and set(axioms)<={'propext','Quot.sound','Classical.choice'} and len(products)==len(job['outputs'])
 result=dict(schema='p196-manager365-foundation-scoped-native-stage-v1',**job,status='PASS' if ok else 'FAILED',cwd=P['cwd'],environment=P['environment'],exit_code=proc.returncode if proc else None,limit_reason=reason,exception=exception,active_seconds=active,cumulative_active_seconds=spent,cleanup_seconds=cleanup,cumulative_cleanup_seconds=clean,cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,sampled_peak_group_rss_bytes=peak,sampled_peak_group_virtual_bytes=peakv,rss_sample_count=count,rusage_maxrss_kib=after.ru_maxrss,kill_sent=killed,cleanup_error=cerr,remaining_group_members=group,remaining_live_group_members=live,group_vacancy_checked=True,stdout=stdout,stderr=stderr,stdout_identity=ident(outp),stderr_identity=ident(errp),axiom_reports=reports,observed_axioms=axioms,expected_endpoints=expected,output_products=products,context_after=ident(D/'CONTEXT_AFTER.json'),input_identity=ident(Path(job['input'])))
 save(D/'RESULT.json',result);results.append(result)
 print(json.dumps(dict(stage=job['id'],status=result['status'],active_seconds=active,cumulative_active_seconds=spent,axioms=axioms,stdout=stdout,stderr=stderr)),flush=True)
 if not ok:break
 kept+=products
save(B/'NATIVE_RESULT.json',dict(schema='p196-manager365-foundation-scoped-native-result-v1',status='PASS' if len(results)==len(P['jobs']) and all(x['status']=='PASS' for x in results) else 'FAILED_OR_INCOMPLETE',task=A['task'],source=P['source'],audit=P['audit'],plan=ident(B/'NATIVE_PLAN.json'),runner=ident(Path(__file__)),activation=ident(B/'ACTIVATION.json'),results=results,retained_products=kept,native_calls=len(results),active_seconds=spent-float(I.get('charged_active_before',0)),cleanup_seconds=clean-float(I.get('charged_cleanup_before',0)),cumulative_scope_active_seconds=spent,cumulative_scope_cleanup_seconds=clean,charged_active_before=I.get('charged_active_before',0),charged_cleanup_before=I.get('charged_cleanup_before',0),continuation_mode=I.get('mode','full'),support_native_calls=0,old_witness_native_calls=0,source_and_audit_edits=0,whole_branch_closures=0,P196='UNDECIDED'))
print(json.dumps(dict(result=ident(B/'NATIVE_RESULT.json'),status='PASS' if len(results)==len(P['jobs']) and all(x['status']=='PASS' for x in results) else 'FAILED_OR_INCOMPLETE')),flush=True)
