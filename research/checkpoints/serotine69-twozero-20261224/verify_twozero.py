#!/usr/bin/env python3
"""Three direct Lean compiles; accepted imports are never rebuilt or replayed."""
from pathlib import Path
import argparse, datetime as dt, json, os, re, resource, shutil, signal, subprocess, time, traceback
from preflight_inputs import PACKET,TARGETS,ENDPOINTS,SOURCE_HASHES,TOOLCHAIN,CACHE_KEY,ALLOWED,sha,read,preflight
REPO=PACKET.parents[2]
FLAGS=['-j1','-s65536','-M8192','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false']
def write(p,d):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True);q=p.with_suffix(p.suffix+'.tmp');q.write_text(json.dumps(d,indent=2)+'\n');q.replace(p)
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def modpath(m,suffix):return Path(*m.split('.')).with_suffix(suffix)
def check_frozen(paths):
 for name,digest in paths.items():assert sha(name)==digest,'immutable input changed: '+name
def axiom_output(text,names):
 found={}
 for match in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text.replace('\n ',' '),re.M):
  name=match.group(1)
  if name in names:
   assert name not in found,'duplicate endpoint audit'
   found[name]=[s.strip() for s in (match.group(2) or '').split(',') if s.strip()]
 assert set(found)==set(names),('missing endpoints',set(names)-set(found))
 assert all(set(v)<=ALLOWED for v in found.values()),found
 return found
def stage(command,cwd,env,prefix,frozen,obj=None,expected_object=None):
 check_frozen(frozen)
 if expected_object is not None:assert obj.is_file() and sha(obj)==expected_object
 cpu=min(os.sched_getaffinity(0))
 def limits():
  resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,)*2)
  resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,)*2)
  resource.setrlimit(resource.RLIMIT_CPU,(1200,)*2)
  os.sched_setaffinity(0,{cpu})
 rec={'status':'RUNNING','command':command,'cwd':str(cwd),'started_utc':now(),'LEAN_PATH':env.get('LEAN_PATH'),'limits':{'address_space_bytes':8*1024**3,'stack_bytes':64*1024**2,'cpu_seconds':1200,'wall_seconds':1200,'cpu_affinity':[cpu],'threads':1},'input_object_sha256':expected_object}
 write(prefix.with_suffix('.json'),rec);process=None;started=time.monotonic()
 def interrupted(signum,frame):raise InterruptedError('controller interrupted by signal '+str(signum))
 previous=signal.signal(signal.SIGTERM,interrupted)
 try:
  with prefix.with_suffix('.stdout.log').open('wb') as out,prefix.with_suffix('.stderr.log').open('wb') as err:
   process=subprocess.Popen(command,cwd=cwd,env=env,stdout=out,stderr=err,preexec_fn=limits,start_new_session=True)
   try:rec['returncode']=process.wait(timeout=1200)
   except subprocess.TimeoutExpired:
    rec['wall_timeout']=True;os.killpg(process.pid,signal.SIGKILL);rec['returncode']=process.wait()
  check_frozen(frozen)
  if obj is not None and obj.exists():rec.update(object_sha256=sha(obj),object_bytes=obj.stat().st_size)
  if expected_object is not None:assert rec.get('object_sha256')==expected_object,'object changed during validation'
  rec['status']='PASSED' if rec['returncode']==0 and not rec.get('wall_timeout') else 'FAILED'
 except BaseException as error:
  rec.update(status='FAILED',error=str(error))
  raise
 finally:
  if process is not None and process.poll() is None:
   try:os.killpg(process.pid,signal.SIGKILL)
   except ProcessLookupError:pass
  if process is not None:rec['returncode']=process.wait()
  signal.signal(signal.SIGTERM,previous)
  for stream in ('stdout','stderr'):
   p=prefix.with_suffix('.'+stream+'.log')
   if p.exists():rec[stream]={'sha256':sha(p),'bytes':p.stat().st_size}
  rec.update(seconds=time.monotonic()-started,ended_utc=now());write(prefix.with_suffix('.json'),rec)
 assert rec['status']=='PASSED','native stage failed: '+str(prefix)
 return rec
def runtime(evidence,inputs):
 assert os.environ.get('P196_CACHE_HIT')=='true' and os.environ.get('P196_CACHE_KEY')==CACHE_KEY
 checker_dir=REPO/'lean/.lake/lean4checker';checker=checker_dir/'.lake/build/bin/lean4checker'
 def git(*args):return subprocess.check_output(['git','-C',str(checker_dir),*args]).decode().strip()
 head=git('rev-parse','HEAD');status=git('status','--porcelain','--untracked-files=no')
 assert not status,'producing checker tracked sources changed'
 assert head=='e11f65c651edd58d68ba260015d2bfde5102cd7f','checker differs from pinned official source commit'
 lean=Path(os.environ['P196_LEAN_BINARY']).resolve();assert lean.is_file() and lean.name=='lean' and checker.is_file()
 facts={'checker_source_commit':head,'checker_binary_sha256':sha(checker),'checker_binary_bytes':checker.stat().st_size,'checker_source_hashes':{n:sha(checker_dir/n) for n in git('ls-files').splitlines()},'checker_cache_key':CACHE_KEY,'lean_binary':str(lean),'lean_binary_sha256':sha(lean),'toolchain':TOOLCHAIN,'local_runtime_identity_substituted':False,'cache_builds':0}
 expected=inputs['checker_identity']
 assert facts['checker_binary_sha256']==expected['binary_sha256'] and facts['checker_binary_bytes']==expected['binary_bytes']
 assert facts['checker_source_hashes']==expected['tracked_source_sha256'],'actual producing checker tracked bytes changed'
 facts['original_identity_receipt_sha256']=inputs['checker_identity_receipt_sha256']
 write(evidence/'runtime.json',facts)
 env=os.environ.copy();env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','');env['LEAN_NUM_THREADS']='1'
 return lean,checker,env,facts

def run(evidence):
 inputs=preflight();write(evidence/'preflight.json',inputs);assert inputs['status']=='READY','original dependency receipt/object binding is incomplete'
 work=evidence/'work';assert not work.exists(),'preserve existing attempt; do not overwrite'
 src=work/'sources';imports=work/'accepted-imports';objects=work/'new-objects';audits=work/'audits'
 for d in (src,imports,objects,audits):d.mkdir(parents=True)
 frozen=dict(inputs['packet_bindings'])
 for entry in inputs['dependencies']:
  for kind,suffix in (('object','.olean'),('trace','.trace')):
   source=entry.get(kind+'_path')
   if source is not None:
    dest=imports/modpath(entry['module'],suffix);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest);dest.chmod(0o444);frozen[str(dest)]=entry[kind+'_sha256']
  frozen[entry['source_path']]=entry['source_sha256'];frozen[entry['object_path']]=entry['object_sha256']
  if entry['trace_path']:frozen[entry['trace_path']]=entry['trace_sha256']
 for m in TARGETS:
  dest=src/modpath(m,'.lean');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(inputs['sources'][m],dest);frozen[str(dest)]=SOURCE_HASHES[m]
 lean,checker,env,facts=runtime(evidence,inputs);env['LEAN_PATH']=str(objects)+os.pathsep+str(imports)
 frozen[str(lean)]=facts['lean_binary_sha256'];frozen[str(checker)]=facts['checker_binary_sha256']
 receipt={'status':'RUNNING','source_commit':subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD']).decode().strip(),'toolchain':TOOLCHAIN,'runtime':facts,'targets':[],'dependencies':inputs['dependencies'],'accepted_import_count':16,'new_endpoint_count':11,'old_dependency_compiles':0,'old_dependency_replays':0,'new_compiles':0,'new_replays':0,'new_imported_audits':0,'started_utc':now()}
 write(evidence/'result.json',receipt)
 try:
  version=stage([str(lean),'--version'],src,env,evidence/'version',frozen)
  assert 'Lean (version 4.19.0,' in (evidence/'version.stdout.log').read_text();receipt['version_probe']=version
  for index,m in enumerate(TARGETS,1):
   target={'module':m,'source_sha256':SOURCE_HASHES[m],'status':'RUNNING','endpoints':[m+'.'+n for n in ENDPOINTS[m]],'stages':[]};receipt['targets'].append(target)
   obj=objects/modpath(m,'.olean');obj.parent.mkdir(parents=True,exist_ok=True);assert not obj.exists()
   path=evidence/('%02d-%s'%(index,m.split('.')[-1]));path.mkdir()
   audit=audits/(m.split('.')[-1]+'Audit.lean');audit.write_text('import '+m+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in target['endpoints']));frozen[str(audit)]=sha(audit)
   commands=[('compile',[str(lean),*FLAGS,'-R',str(src),'-o',str(obj),str(modpath(m,'.lean'))]),('replay',[str(checker),'-v',m]),('audit',[str(lean),*FLAGS,str(audit)])]
   accepted_object=None
   for name,command in commands:
    write(evidence/'result.json',receipt)
    result=stage(command,src,env,path/name,frozen,obj,accepted_object if name!='compile' else None)
    result['stage']=name;target['stages'].append(result)
    assert obj.is_file()
    if name=='compile':
     receipt['new_compiles']+=1;accepted_object=sha(obj);target['object_sha256']=accepted_object
     result['endpoint_axioms']=axiom_output((path/'compile.stdout.log').read_text()+(path/'compile.stderr.log').read_text(),target['endpoints'])
    elif name=='replay':
     receipt['new_replays']+=1
     assert 'replaying '+m in (path/'replay.stdout.log').read_text()+(path/'replay.stderr.log').read_text()
    else:
     receipt['new_imported_audits']+=1
     result['endpoint_axioms']=axiom_output((path/'audit.stdout.log').read_text()+(path/'audit.stderr.log').read_text(),target['endpoints'])
    write(path/(name+'.json'),result);write(evidence/'result.json',receipt)
   target['status']='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS';frozen[str(obj)]=accepted_object
   write(evidence/'result.json',receipt)
  assert receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==3
  receipt['status']='THREE_MODULES_ELEVEN_ENDPOINTS_STRICT_PASS'
 except BaseException as error:
  receipt.update(status='FAILED',error=str(error));(evidence/'runner-error.log').write_text(traceback.format_exc());raise
 finally:
  receipt['ended_utc']=now();write(evidence/'result.json',receipt)

def collect(evidence):
 if (evidence/'result.json').exists():files=read(evidence/'result.json')
 else:files={'status':'PROOF_NOT_RUN','preflight_status':read(evidence/'preflight.json')['status'] if (evidence/'preflight.json').exists() else 'NOT_RUN'}
 packet=evidence/'packet';packet.mkdir(exist_ok=True)
 for source in PACKET.rglob('*'):
  if source.is_file() and '__pycache__' not in source.parts:
   dest=packet/source.relative_to(PACKET);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
 write(evidence/'collection.json',{'status':files['status'],'preflight_status':files.get('preflight_status'),'collected_utc':now(),'new_execution_by_collection':0})
 bindings={str(p.relative_to(evidence)):sha(p) for p in evidence.rglob('*') if p.is_file() and p.name!='artifact-bindings.json'}
 write(evidence/'artifact-bindings.json',{'status':files['status'],'files':bindings})

def main():
 parser=argparse.ArgumentParser();parser.add_argument('phase',choices=['preflight','run','collect']);args=parser.parse_args()
 evidence=Path(os.environ['RUNNER_TEMP'])/'r69-twozero-evidence';evidence.mkdir(parents=True,exist_ok=True)
 if args.phase=='preflight':
  try:result=preflight()
  except Exception as error:result={'status':'PREFLIGHT_FAILED','native_proof_executions':0,'error':str(error)}
  write(evidence/'preflight.json',result);print(json.dumps(result));raise SystemExit(0 if result['status']=='READY' else 78)
 if args.phase=='run':
  try:run(evidence)
  except BaseException as error:
   result=read(evidence/'result.json') if (evidence/'result.json').exists() else {'targets':[],'old_dependency_compiles':0,'old_dependency_replays':0}
   result.update(status='FAILED',error=str(error),ended_utc=now());write(evidence/'result.json',result)
   (evidence/'runner-error.log').write_text(traceback.format_exc());raise
 else:collect(evidence)
if __name__=='__main__':main()
