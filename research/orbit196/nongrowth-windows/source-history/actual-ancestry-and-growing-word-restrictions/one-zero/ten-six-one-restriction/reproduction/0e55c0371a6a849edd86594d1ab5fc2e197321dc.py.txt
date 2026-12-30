#!/usr/bin/env python3
"""Continue only the already successful gate018 object after one exact output-parser qualification."""
from pathlib import Path
import hashlib,json,os,re,resource,signal,subprocess,time
BASE=Path('/dev/shm/p196_2fda_native149/recovered153-construction')
RUN=BASE/'gates/gate018';SOURCES=BASE/'sources';LIB=BASE/'lib'
MODULE='P196.Actual196TwoFourteenOuterOneZeroTenSixOneRestriction'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def dump(v):return json.dumps(v,indent=2)+'\n'
def save(n,v):(RUN/n).write_text(dump(v))
PLAN=json.loads((RUN/'plan.json').read_text())
COMPILER=PLAN['compiler'];CHECKER=PLAN['checker'];LIMIT=PLAN['limits'];ALLOWED=PLAN['allowed_axioms']
CPU=min(os.sched_getaffinity(0))
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS='1')
ENV['PATH']=str(Path(COMPILER['path']).parent)+os.pathsep+os.environ['PATH'];ENV.pop('LEAN_SYSROOT',None)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
 os.sched_setaffinity(0,{CPU})
def stage(n,cmd):
 p=RUN/(n+'.log');assert not p.exists()
 start=time.monotonic();timeout=False
 with p.open('xb') as f:
  proc=subprocess.Popen(cmd,cwd=SOURCES,env=ENV,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
  try:code=proc.wait(timeout=LIMIT['wall_seconds'])
  except subprocess.TimeoutExpired:timeout=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
 r={'name':n,'command':cmd,'cwd':str(SOURCES),'LEAN_PATH':ENV['LEAN_PATH'],'LEAN_NUM_THREADS':'1','cpu_affinity':[CPU],'limits':LIMIT,'exit_code':code,'wall_timeout':timeout,'elapsed_seconds':time.monotonic()-start,'status':'passed' if code==0 and not timeout else 'failed','log':str(p),'log_pin':pin(p.read_bytes())}
 save(n+'.json',r);return r
def parse_axioms(text,names):
 out={}
 for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S):
  assert m.group(1) not in out
  out[m.group(1)]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
 assert list(out)==names,(list(out),names)
 for a in out.values():assert len(a)==len(set(a)) and set(a)<=set(ALLOWED)
 return out
def main():
 before=(RUN/'result.json').read_bytes();state=json.loads(before)
 assert state['status']=='RUNNING' and state['proof_invocations']==1 and len(state['stages'])==1
 assert state['module']==MODULE and state['plan']==pin((RUN/'plan.json').read_bytes())
 assert state['stages'][0]['status']=='passed' and state['stages'][0]['exit_code']==0
 assert not (RUN/'postbuild-state-before.json').exists()
 assert not (RUN/'official-replay.log').exists() and not (RUN/'imported-audit.log').exists()
 for x in (COMPILER,CHECKER):assert hashlib.sha256(Path(x['path']).read_bytes()).hexdigest()==x['sha256']
 source=SOURCES/(MODULE.replace('.','/')+'.lean');raw=source.read_bytes()
 assert pin(raw)==state['source'] and raw==(RUN/'source.lean').read_bytes()
 for p,x in PLAN['input_objects'].items():assert pin(Path(p).read_bytes())==x
 obj=RUN/(MODULE.split('.')[-1]+'.olean');assert obj.is_file() and not obj.is_symlink()
 dest=LIB/(MODULE.replace('.','/')+'.olean');assert not dest.exists()
 original=(RUN/'strict-build.log').read_text()
 assert pin(original.encode())==state['stages'][0]['log_pin']
 bad="'Actual196TwoFourteenOuterOneZero.twelve_zero_restriction_preserves_incoming' does not de.olean serialization took 593ms\npend on any axioms"
 good="'Actual196TwoFourteenOuterOneZero.twelve_zero_restriction_preserves_incoming' does not depend on any axioms"
 assert original.count(bad)==1
 normalized=original.replace(bad,good)
 names=PLAN['endpoints'];assert len(names)==17
 old_names=[m.group(1) for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",original,re.S)]
 assert old_names==[n for n in names if n!='Actual196TwoFourteenOuterOneZero.twelve_zero_restriction_preserves_incoming']
 ax=parse_axioms(normalized,names)
 (RUN/'postbuild-state-before.json').write_bytes(before)
 (RUN/'strict-axioms-normalized.log').write_text(normalized)
 qualification={'schema':'p196.native.strict-axiom-output-parser-qualification.v1','owner':'/root/construction','kind':'OBSERVED_PROFILER_TEXT_INTERLEAVING_ONLY','original_driver':state['driver'],'original_gate_state':pin(before),'original_strict_log':pin(original.encode()),'normalized_strict_log':pin(normalized.encode()),'before_fragment':bad,'after_fragment':good,'exact_occurrences':1,'original_parsed_names':old_names,'complete_expected_names':names,'strict_exit_code':0,'source_changed':False,'strict_compilation_repeated':False,'new_object_encoding':False}
 save('postbuild-parser-qualification.json',qualification)
 state['build_axioms']=ax;state['object']=pin(obj.read_bytes());obj.chmod(0o444)
 dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(obj.read_bytes());dest.chmod(0o444)
 state['postbuild_driver']=pin(Path(__file__).read_bytes())
 state['postbuild_parser_qualification']=pin((RUN/'postbuild-parser-qualification.json').read_bytes())
 state['original_pre_parser_gate_state']=pin(before)
 state['strict_compilation_repeated']=False
 state['status']='RUNNING_POSTBUILD'
 save('result.json',state)
 def finish():
  assert source.read_bytes()==raw
  for p,x in PLAN['input_objects'].items():assert pin(Path(p).read_bytes())==x
  assert pin(obj.read_bytes())==state['object'] and pin(dest.read_bytes())==state['object']
  state['input_objects_unchanged']=True;save('result.json',state)
  print(json.dumps({k:state[k] for k in ('status','module','source','object','proof_invocations','input_objects_unchanged','strict_compilation_repeated')}),flush=True)
 replay=stage('official-replay',[CHECKER['path'],MODULE])
 state['stages'].append(replay);state['proof_invocations']+=1;save('result.json',state)
 if replay['status']!='passed':state['status']='FAILED_REPLAY';finish();return
 audit=RUN/'ImportedAudit.lean';assert not audit.exists()
 audit.write_text('import '+MODULE+'\n'+''.join('#print axioms '+n+'\n' for n in names));audit.chmod(0o444)
 imported=stage('imported-audit',[COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
 state['stages'].append(imported);state['proof_invocations']+=1;save('result.json',state)
 if imported['status']!='passed':state['status']='FAILED_IMPORTED_AUDIT';finish();return
 state['imported_axioms']=parse_axioms((RUN/'imported-audit.log').read_text(),names)
 assert state['imported_axioms']==ax
 state['same_object_unchanged']=True;state['audited_public_theorems']=17
 state['status']='PASSED';finish()
if __name__=='__main__':main()
