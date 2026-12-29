#!/usr/bin/env python3
"""Fresh own source only; reuse all closed outer objects without replay."""
from pathlib import Path
import hashlib,json,os,re,resource,signal,subprocess,sys,time
BASE=Path('/dev/shm/p196_2fda_native149/recovered158-construction')
SOURCES=BASE/'sources';LIB=BASE/'lib'
RUN=BASE/'gates'/sys.argv[1];MODULE=sys.argv[2]
assert sys.argv[1]=='gate038' and not RUN.exists()
assert MODULE=='P196.Actual196TwoFourteenOuterOneZeroFiveFamilyNongrowingPorts'
PARENT_PLAN_PATH=BASE/'gates/gate035/plan.json'
PARENT_GATE_PATH=BASE/'gates/gate035/result.json'
PARENT_PLAN=json.loads(PARENT_PLAN_PATH.read_text())
GATE=json.loads(PARENT_GATE_PATH.read_text())
assert GATE['status']=='PASSED' and GATE['audited_public_theorems']==4
COMPILER=PARENT_PLAN['compiler'];CHECKER=PARENT_PLAN['checker'];LIMIT=PARENT_PLAN['limits'];ALLOWED=PARENT_PLAN['allowed_axioms']
CPU=min(os.sched_getaffinity(0))
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS='1')
ENV['PATH']=str(Path(COMPILER['path']).parent)+os.pathsep+os.environ['PATH'];ENV.pop('LEAN_SYSROOT',None)
for secret_name in ('GH_TOKEN','GITHUB_TOKEN'):
 ENV.pop(secret_name,None)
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
 for r in (COMPILER,CHECKER):assert hashlib.sha256(Path(r['path']).read_bytes()).hexdigest()==r['sha256']
 assert pin(PARENT_PLAN_PATH.read_bytes())==GATE['plan']
 manpath=BASE/'recovery/minimal-closure-gate038.json';man=json.loads(manpath.read_text())
 assert man['root']==MODULE and man['counts']['prior_objects']==141
 assert man['old_gate014']=='UNKNOWN_UNRECOVERED'
 assert man['counts']['semantic_parent_objects']==139
 expected={r['module']:r['object'] for r in man['rows'] if r['object'] is not None}
 assert len(expected)==141
 snap={}
 for n,p in expected.items():
  path=LIB/(n.replace('.','/')+'.olean')
  assert path.is_file() and not path.is_symlink() and pin(path.read_bytes())==p
  snap[str(path)]=p
 assert set(snap)=={str(p) for p in LIB.rglob('*.olean')}
 source=SOURCES/(MODULE.replace('.','/')+'.lean');raw=source.read_bytes();text=raw.decode()
 assert pin(raw)==next(r['source'] for r in man['rows'] if r['module']==MODULE)
 imports=re.findall(r'^import\s+(\S+)\s*$',text,re.M)
 assert imports and all(n in expected or (LIB/(n.replace('.','/')+'.olean')).is_file() for n in imports)
 assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
 assert 'set_option warningAsError false' not in text
 ns=re.findall(r'^namespace\s+(\S+)\s*$',text,re.M);assert len(ns)==1
 names=[ns[0]+'.'+n for n in re.findall(r'^theorem\s+([A-Za-z0-9_]+)',text,re.M)]
 prints=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
 assert [n if '.' in n else ns[0]+'.'+n for n in prints]==names
 dest=LIB/(MODULE.replace('.','/')+'.olean');assert not dest.exists()
 RUN.mkdir();(RUN/'source.lean').write_bytes(raw);(RUN/'source.lean').chmod(0o444);source.chmod(0o444)
 obj=RUN/(MODULE.split('.')[-1]+'.olean')
 plan={'schema':'p196.construction.outer-one-zero.fresh-native-plan.v1','module':MODULE,'source':pin(raw),'imports':imports,'endpoints':names,'compiler':COMPILER,'checker':CHECKER,'limits':LIMIT,'allowed_axioms':ALLOWED,'parent_gate':pin(PARENT_GATE_PATH.read_bytes()),'parent_input_manifest':pin(manpath.read_bytes()),'input_objects':snap,'parent_rebuilds':0,'prior_proof_replays':0,'original_gate014':'UNKNOWN_UNRECOVERED','original_gate020':'UNKNOWN_UNRECOVERED','recovery_stage':'DISTINCT_RECOVERED158_GATE038_AUTHORIZED'}
 save('plan.json',plan)
 state={'schema':'p196.construction.outer-one-zero.fresh-native-gate.v1','status':'RUNNING','module':MODULE,'source':pin(raw),'plan':pin((RUN/'plan.json').read_bytes()),'driver':pin(Path(__file__).read_bytes()),'compiler':COMPILER,'checker':CHECKER,'limits':LIMIT,'endpoints':names,'stages':[],'proof_invocations':0,'parent_rebuilds':0,'prior_proof_replays':0,'actual196_resolved':False,'original_gate014':'UNKNOWN_UNRECOVERED','original_gate020':'UNKNOWN_UNRECOVERED','recovery_stage':'DISTINCT_RECOVERED158_GATE038_AUTHORIZED'}
 save('result.json',state)
 def finish():
  assert source.read_bytes()==raw
  for p,x in snap.items():assert pin(Path(p).read_bytes())==x
  state['input_objects_unchanged']=True;save('result.json',state)
  print(json.dumps({k:state[k] for k in ('status','module','source','proof_invocations','input_objects_unchanged')}),flush=True)
 build=stage('strict-build',[COMPILER['path'],'-j1','-DwarningAsError=true','-Dprofiler=true','-Dprofiler.threshold=1000','-o',str(obj),str(source)])
 state['stages'].append(build);state['proof_invocations']+=1;save('result.json',state)
 if build['status']!='passed':state['status']='FAILED_STRICT';finish();return
 state['build_axioms']=axioms(Path(build['log']),names);state['object']=pin(obj.read_bytes());obj.chmod(0o444)
 dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(obj.read_bytes());dest.chmod(0o444)
 replay=stage('official-replay',[CHECKER['path'],MODULE])
 state['stages'].append(replay);state['proof_invocations']+=1;save('result.json',state)
 if replay['status']!='passed':state['status']='FAILED_REPLAY';finish();return
 audit=RUN/'ImportedAudit.lean';audit.write_text('import '+MODULE+'\n'+''.join('#print axioms '+n+'\n' for n in names));audit.chmod(0o444)
 s=stage('imported-audit',[COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
 state['stages'].append(s);state['proof_invocations']+=1;save('result.json',state)
 if s['status']!='passed':state['status']='FAILED_IMPORTED_AUDIT';finish();return
 state['imported_axioms']=axioms(Path(s['log']),names);assert state['imported_axioms']==state['build_axioms']
 assert pin(obj.read_bytes())==state['object'] and pin(dest.read_bytes())==state['object']
 state['same_object_unchanged']=True;state['audited_public_theorems']=len(names);state['status']='PASSED';finish()
if __name__=='__main__':main()
