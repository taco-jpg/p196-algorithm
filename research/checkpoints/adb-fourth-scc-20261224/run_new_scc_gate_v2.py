#!/usr/bin/env python3
"""Check new SCC modules with separate strict-build, replay and audit receipts."""
import hashlib, json, os, re, resource, shutil, signal, subprocess, sys, time
from pathlib import Path
B=Path('/workspace/scratch/ac321dc2a3e3')
N=B/'scc_analysis/lean_env'
S=Path('/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux')
L=S/'bin/lean'
C=Path('/workspace/scratch/aaec22e94ece/lean4checker/.lake/build/bin/lean4checker')
PINS={str(L):'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',str(C):'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'}
def sha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def save(p,d):
 t=p.with_suffix('.tmp');t.write_text(json.dumps(d,indent=2)+'\n');t.replace(p)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 allowed=sorted(os.sched_getaffinity(0))
 os.sched_setaffinity(0,{allowed[2 % len(allowed)]})
def phase(name,argv,d,e):
 log=d/(name+'.log');timing=d/(name+'.time.log')
 cmd=argv
 r={'phase':name,'argv':cmd,'cwd':str(N),'started_unix':time.time(),'status':'STARTED'}
 save(d/(name+'.json'),r);start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
 with log.open('wb') as f:
  p=subprocess.Popen(cmd,cwd=N,env=e,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
  r['pid']=p.pid;save(d/(name+'.json'),r)
  try:
   rc=p.wait(timeout=1210);r['status']='PASS' if rc==0 else 'FAILED'
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGKILL);rc=p.wait();r['status']='WALL_TIMEOUT'
 after=resource.getrusage(resource.RUSAGE_CHILDREN)
 r.update(user_cpu_seconds=after.ru_utime-before.ru_utime,system_cpu_seconds=after.ru_stime-before.ru_stime,returncode=rc,elapsed_seconds=time.monotonic()-start,log_sha256=sha(log),timing_method='Python monotonic',peak_child_rss_upper_bound_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 if timing.exists():
  r['timing_sha256']=sha(timing)
  m=re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing.read_text())
  if m:r['peak_rss_kib']=int(m.group(1))
 save(d/(name+'.json'),r)
 print(json.dumps({k:r.get(k) for k in ('phase','status','returncode','elapsed_seconds','user_cpu_seconds','system_cpu_seconds','peak_child_rss_upper_bound_kib')}),flush=True)
 return r
def main():
 module=sys.argv[1];attempt=sys.argv[2] if len(sys.argv)>2 else '01'
 if not module.startswith('P196.NeutralNineCap.TransparentFourthScc'):raise SystemExit('New SCC modules only')
 rel=Path(*module.split('.'));src=N/rel.with_suffix('.lean');obj=N/rel.with_suffix('.olean')
 if shutil.disk_usage(B).free<64*1024**2:raise SystemExit('Disk guard: fewer than64MiB; no compiler started')
 for p,h in PINS.items():
  if sha(p)!=h:raise SystemExit('Tool identity mismatch: '+p)
 d=B/'scc_gate'/module.rsplit('.',1)[1]/attempt
 if d.exists():raise SystemExit('Existing attempt preserved; inspect receipts before proceeding')
 if obj.exists():raise SystemExit('Existing object needs explicit receipt review before another build')
 source=src.read_text();source_sha=sha(src)
 d.mkdir(parents=True);shutil.copyfile(src,d/'source.lean')
 ns=re.search(r'^namespace\s+(\S+)',source,re.M).group(1)
 eps=re.findall(r'^#print axioms\s+(\S+)\s*$',source,re.M)
 eps=[x if x.startswith('NeutralNineCap.') else ns+'.'+x for x in eps]
 env=dict(os.environ);env.update(LEAN_SYSROOT=str(S),LEAN_NUM_THREADS='1',LEAN_PATH=str(N)+':'+str(B/'lean_env'),PATH=str(S/'bin')+':'+env.get('PATH',''))
 r={'module':module,'runner_sha256':sha(Path(__file__)),'source_sha256':source_sha,'tool_pins':PINS,'environment':{k:env[k] for k in ('LEAN_SYSROOT','LEAN_NUM_THREADS','LEAN_PATH')},'limits':{'cpus':1,'address_space_bytes':8*1024**3,'cpu_seconds':1200,'affinity_cpu':sorted(os.sched_getaffinity(0))[2 % len(os.sched_getaffinity(0))],'wall_seconds':1210,'disk_guard_bytes':64*1024**2},'endpoints':eps,'canonical_repository_gate':False,'status':'STARTED','phases':[]}
 audit=d/'ImportedAudit.lean';audit.write_text('import '+module+'\n'+''.join('#print axioms '+x+'\n' for x in eps))
 save(d/'receipt.json',r)
 steps=[('build',[str(L),'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(obj),str(src)]),('replay',[str(C),module]),('audit',[str(L),'-j1','-DElab.async=false','-DwarningAsError=true',str(audit)])]
 for name,argv in steps:
  if sha(src)!=source_sha:raise SystemExit('Source changed during verification')
  p=phase(name,argv,d,env);r['phases'].append(p)
  if obj.exists():r['object_sha256']=sha(obj)
  if p['returncode']!=0:r['status']='FAILED_'+name.upper()
  save(d/'receipt.json',r)
  if p['returncode']!=0:return 1
 text=(d/'audit.log').read_text();inventories={}
 for x in eps:
  m=re.search(re.escape("'"+x+"'")+r' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])',text)
  if not m:raise SystemExit('Missing imported axiom inventory: '+x)
  a=[] if m.group(2) is None else [s.strip() for s in m.group(2).split(',') if s.strip()]
  if not set(a)<={'propext','Classical.choice','Quot.sound'}:raise SystemExit('Disallowed axioms: '+x)
  inventories[x]=a
 if sha(src)!=source_sha:raise SystemExit('Source changed during verification')
 r.update(status='PASS_LOCAL_STRICT_BUILD_OFFICIAL_REPLAY_IMPORTED_AUDIT',axioms=inventories,object_sha256=sha(obj),object_bytes=obj.stat().st_size)
 save(d/'receipt.json',r)
 print(json.dumps({'module':module,'status':r['status'],'endpoints':len(eps),'source_sha256':source_sha,'object_sha256':r['object_sha256']}),flush=True)
 return 0
if __name__=='__main__':raise SystemExit(main())
