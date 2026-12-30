#!/usr/bin/env python3
"""New reviewed source only, using exact recovered accepted objects."""
from pathlib import Path
import fcntl,hashlib,json,os,re,resource,signal,subprocess,sys,time,traceback
BASE=Path('/workspace/scratch/p196-2fda-cp161-recovery')
SOURCES=BASE/'new-sources-five553001';PARENTS=BASE/'five553-parents';LIB=PARENTS/'lib'
RUN=BASE/'native-five553001'
MODULE='P196.Actual196TwoFourteenPZeroAOneFiveFiveThree'
SOURCE_PIN={"blob":"d7a83fdf8d9c99f22e957db3e02073f67ba76b96","sha256":"3acd21e9a8aff971b3a69f6be3533d73f00c204936fb1803b42599c4511063fc","bytes":50519}
SELECTION_PIN={"blob":"8905cd926a656c8ca9a2ade7b4ee424639dc191b","sha256":"cbd40e218cfdc1d5fecfb74ae2c79731d50a0e018cc87756fd6a22c72cb4c67a","bytes":1026601}
PEER_PIN={"blob":"63474025b77653075569630e2d41b8399ccf0be1","sha256":"982805344dae0394c95374c5cbd4627c422d1c98fcff336f78794612eed9e453","bytes":5964}
COMPILER={'path':'/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean','sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','bytes':8880}
CHECKER={'path':'/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker','sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','bytes':154840392,'revision':'e11f65c651edd58d68ba260015d2bfde5102cd7f'}
LIMIT={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1210,'threads':1}
ALLOWED=['propext','Classical.choice','Quot.sound']
PARENT_EXTENSION={"module":"P196.Actual196TwoFourteenPZeroAOneNineNineEleven","source":{"blob":"bf63f36822535a03a955efab1258b55210a4410a","sha256":"2bcca1c6cddf1fb5c5a94329287205c3f8463cff6c6a338cd8a6e2b24fc3428c","bytes":41249},"object":{"blob":"792163428914cfe2c9a5a6692e34bbeabeea876a","sha256":"7c7ebfcb3dfbb494416c384197455cada90fcaf190842ffd7b299163e496787f","bytes":2303888},"imports":["P196.Actual196TwoFourteenPZeroAOneTenNineOne"]}
EXTENSION_GATE={"blob":"169b0ced7f1b81e68cafd4f5a49c8873ade72543","sha256":"c9ef82592817d92553393c9fba9cb82756dfda38b51aaddb56a4c185f3b5f285","bytes":12290}
CPU=min(os.sched_getaffinity(0))
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS='1')
ENV['PATH']=str(Path(COMPILER['path']).parent)+os.pathsep+os.environ['PATH']
for name in ('LEAN_SYSROOT','GH_TOKEN','GITHUB_TOKEN'):ENV.pop(name,None)
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(n,v):(RUN/n).write_text(json.dumps(v,indent=2)+'\n')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
 os.sched_setaffinity(0,{CPU})
def stage(n,cmd):
 p=RUN/(n+'.log');start=time.monotonic();timeout=False
 samples=[];peak_rss=0;peak_hwm=0;sample_reads=0;missed_reads=0;last_sample=-30.0
 with p.open('xb') as f:
  proc=subprocess.Popen(cmd,cwd=SOURCES,env=ENV,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
  while True:
   elapsed=time.monotonic()-start
   try:
    status=Path('/proc')/str(proc.pid)/'status'
    vals={}
    for line in status.read_text().splitlines():
     key,_,value=line.partition(':')
     if key in ('VmRSS','VmHWM','VmSize','VmPeak'):
      pieces=value.split();assert len(pieces)==2 and pieces[1]=='kB'
      vals[key+'_bytes']=int(pieces[0])*1024
    sample_reads+=1
    peak_rss=max(peak_rss,vals.get('VmRSS_bytes',0));peak_hwm=max(peak_hwm,vals.get('VmHWM_bytes',0))
    if elapsed-last_sample>=10.0:
     samples.append({'elapsed_seconds':elapsed,**vals});last_sample=elapsed
   except FileNotFoundError:
    missed_reads+=1
   code=proc.poll()
   if code is not None:break
   if elapsed>=LIMIT['wall_seconds']:
    timeout=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait();break
   time.sleep(min(0.25,max(0.01,LIMIT['wall_seconds']-elapsed)))
 observation={'scope':'Only the directly spawned process at /proc/<pid>/status; no memory-cause inference.','pid':proc.pid,'sample_interval_seconds':0.25,'retained_interval_seconds':10.0,'successful_reads':sample_reads,'process_disappeared_reads':missed_reads,'peak_observed_rss_bytes':peak_rss,'peak_observed_hwm_bytes':peak_hwm,'samples':samples}
 r={'name':n,'command':cmd,'cwd':str(SOURCES),'LEAN_PATH':ENV['LEAN_PATH'],'LEAN_NUM_THREADS':'1','cpu_affinity':[CPU],'limits':LIMIT,'exit_code':code,'wall_timeout':timeout,'elapsed_seconds':time.monotonic()-start,'status':'passed' if code==0 and not timeout else 'failed','log':str(p),'log_pin':pin(p.read_bytes()),'bounded_proc_observation':observation}
 save(n+'.json',r);return r
def axioms(path,names):
 out={}
 for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",path.read_text(),re.S):
  assert m.group(1) not in out
  out[m.group(1)]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
 assert list(out)==names,(list(out),names)
 for a in out.values():assert len(a)==len(set(a)) and set(a)<=set(ALLOWED)
 return out
def main():
 assert not RUN.exists(), 'A gate attempt is immutable; use a new attempt after preserving this one.'
 RUN.mkdir()
 source=SOURCES/(MODULE.replace('.','/')+'.lean')
 obj=RUN/(MODULE.split('.')[-1]+'.olean')
 dest=LIB/(MODULE.replace('.','/')+'.olean')
 snap={}
 state={'schema':'p196.cp162.five-five-three.native-gate.v1','status':'PREFLIGHT','module':MODULE,'source':SOURCE_PIN,'source_only_intake':PEER_PIN,'selection':SELECTION_PIN,'driver':pin(Path(__file__).read_bytes()),'compiler':COMPILER,'checker':CHECKER,'limits':LIMIT,'stages':[],'proof_invocations':0,'parent_rebuilds':0,'prior_proof_replays':0,'actual196_resolved':False,'object_encoding_invocations':0}
 save('result.json',state)
 try:
  for r in (COMPILER,CHECKER):
   b=Path(r['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==r['sha256'] and len(b)==r['bytes']
  manpath=BASE/'parent-identities.json';man=json.loads(manpath.read_bytes())
  assert man['selection_pin']==SELECTION_PIN and len(man['rows'])==132
  materialization=json.loads((BASE/'parent-materialization.json').read_bytes())
  assert materialization['status']=='PASS' and materialization['selection']==SELECTION_PIN
  expected={r['module']:r for r in man['rows']}
  extension_gate_path=BASE/'native003/result.json'
  assert pin(extension_gate_path.read_bytes())==EXTENSION_GATE
  extension_gate=json.loads(extension_gate_path.read_bytes())
  assert extension_gate['status']=='PASSED' and extension_gate['source']==PARENT_EXTENSION['source'] and extension_gate['object']==PARENT_EXTENSION['object']
  assert PARENT_EXTENSION['module'] not in expected
  expected[PARENT_EXTENSION['module']]=PARENT_EXTENSION
  assert len(expected)==133
  for n,r in expected.items():
   for kind,directory,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
    p=PARENTS/directory/(n.replace('.','/')+suffix)
    assert p.is_file() and not p.is_symlink() and pin(p.read_bytes())==r[kind]
    snap[str(p)]=r[kind]
  assert {str(p) for p in (PARENTS/'lib').rglob('*.olean')}=={p for p in snap if p.endswith('.olean')}
  raw=source.read_bytes();assert pin(raw)==SOURCE_PIN;text=raw.decode()
  imports=re.findall(r'^import\s+(\S+)\s*$',text,re.M)
  assert imports==['P196.Actual196TwoFourteenPZeroAOneNineNineEleven']
  assert all(n in expected for n in imports)
  assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
  assert 'set_option warningAsError false' not in text
  ns=re.findall(r'^namespace\s+(\S+)\s*$',text,re.M);assert ns==['Actual196TwoFourteenPZeroAOne']
  names=[ns[0]+'.'+n for n in re.findall(r'^theorem\s+([A-Za-z0-9_]+)',text,re.M)]
  prints=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
  assert len(names)==17 and [n if '.' in n else ns[0]+'.'+n for n in prints]==names
  assert not dest.exists()
  LIB.mkdir(exist_ok=True);(RUN/'source.lean.txt').write_bytes(raw);(RUN/'source.lean.txt').chmod(0o444);source.chmod(0o444)
  plan={'schema':'p196.cp162.five-five-three.native-plan.v1','module':MODULE,'source':SOURCE_PIN,'source_only_intake':PEER_PIN,'imports':imports,'endpoints':names,'compiler':COMPILER,'checker':CHECKER,'limits':LIMIT,'allowed_axioms':ALLOWED,'input_manifest':pin(manpath.read_bytes()),'parent_materialization':pin((BASE/'parent-materialization.json').read_bytes()),'input_files':snap,'parent_objects':133,'accepted_parent_extension':PARENT_EXTENSION,'extension_native_gate':EXTENSION_GATE,'actual_used_library':str(LIB),'parent_rebuilds':0,'prior_proof_replays':0,'thread_environment':'1','original_driver':{'blob':'b85e74beae8f08bcdc89e42dc2d68ce31bb65d5a','sha256':'8813f83b06f038ffef85038828186c4f37dfd4027e43f80dab4974a8b2a873e0','bytes':8566}}
  save('plan.json',plan)
  state.update({'status':'RUNNING','plan':pin((RUN/'plan.json').read_bytes()),'endpoints':names})
  save('result.json',state)
  build=stage('strict-build',[COMPILER['path'],'-j1','-DwarningAsError=true','-Dprofiler=true','-Dprofiler.threshold=1000','-o',str(obj),str(source)])
  state['stages'].append(build);state['proof_invocations']+=1;save('result.json',state)
  if build['status']!='passed':state['status']='FAILED_STRICT';return
  state['object']=pin(obj.read_bytes());obj.chmod(0o444)
  state['build_axioms']=axioms(Path(build['log']),names)
  dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(obj.read_bytes());dest.chmod(0o444)
  replay=stage('official-replay',[CHECKER['path'],MODULE])
  state['stages'].append(replay);state['proof_invocations']+=1;save('result.json',state)
  if replay['status']!='passed':state['status']='FAILED_REPLAY';return
  assert pin(obj.read_bytes())==state['object'] and pin(dest.read_bytes())==state['object']
  audit=RUN/'ImportedAudit.lean';audit.write_text('import '+MODULE+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in names));audit.chmod(0o444)
  s=stage('imported-audit',[COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
  state['stages'].append(s);state['proof_invocations']+=1;save('result.json',state)
  if s['status']!='passed':state['status']='FAILED_IMPORTED_AUDIT';return
  state['imported_axioms']=axioms(Path(s['log']),names)
  assert state['imported_axioms']==state['build_axioms']
  assert pin(obj.read_bytes())==state['object'] and pin(dest.read_bytes())==state['object']
  state['same_object_unchanged']=True;state['audited_public_theorems']=len(names);state['status']='PASSED'
 except BaseException as e:
  state['original_exception']={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()}
  state['status']='DRIVER_EXCEPTION'
 finally:
  failures=[]
  for p,expected_pin in {**snap,str(source):SOURCE_PIN}.items():
   try:
    observed=pin(Path(p).read_bytes())
    if observed!=expected_pin:failures.append({'path':p,'expected':expected_pin,'observed':observed})
   except BaseException as e:failures.append({'path':p,'error':str(e)})
  state['terminal_identity_errors']=failures
  state['input_files_unchanged']=not failures
  for p,label in [(obj,'terminal_object'),(dest,'terminal_import_object')]:
   if p.exists():
    try:state[label]=pin(p.read_bytes())
    except BaseException as e:state[label+'_error']=str(e)
  if failures:state['previous_status']=state['status'];state['status']='FAILED_TERMINAL_IDENTITY'
  save('result.json',state)
  print(json.dumps({'status':state['status'],'module':MODULE,'source':SOURCE_PIN,'object':state.get('object'),'stages':[{'name':s['name'],'status':s['status'],'exit_code':s['exit_code'],'elapsed_seconds':s['elapsed_seconds'],'log':s['log']} for s in state['stages']],'input_files_unchanged':state['input_files_unchanged'],'error':state.get('original_exception')}),flush=True)
 if state['status']!='PASSED':sys.exit(1)
if __name__=='__main__':
 with (BASE/'native-heavy.lock').open('a+') as lock:
  fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
  main()
  sys.exit(0 if json.loads((RUN/'result.json').read_bytes())['status']=='PASSED' else 1)
