#!/usr/bin/env python3
import pathlib,json,hashlib,subprocess,os,time,resource,re,sys
ROOT=pathlib.Path('/tmp/p196-root95-current9-native')
CONTEXT=ROOT/'context'
SYSROOT=pathlib.Path('/workspace/scratch/760d409a103a/runtime/lean-4.19.0-linux')
LEAN=SYSROOT/'bin/lean'
CHECKER=pathlib.Path('/workspace/scratch/760d409a103a/runtime/lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f/.lake/build/bin/lean4checker')
ALLOWED={'propext','Classical.choice','Quot.sound'}
FLAGS=['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
def pin(p):
 b=pathlib.Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
def write(p,value):
 p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(value,indent=2)+'\n')
def main():
 name=sys.argv[1]
 config=json.loads((ROOT/'SELECTED_TARGETS.json').read_text())
 assert name in config
 attempt=sys.argv[2] if len(sys.argv)>2 else 'repair1'
 assert re.fullmatch(r'[a-zA-Z0-9_-]+',attempt)
 module='P196.Actual196NongrowthAdjacency.'+name
 output=ROOT/'native'/name/attempt
 assert not output.exists(),'Original execution directory already exists'
 output.mkdir(parents=True)
 source=ROOT/'inputs'/(name+'.source.lean')
 audit=ROOT/'inputs'/(name+'.audit.lean')
 module_file=CONTEXT/(module.replace('.','/')+'.lean')
 obj=module_file.with_suffix('.olean')
 assert not obj.exists(), 'An existing object must never be recompiled'
 assert pin(module_file)==config[name]['original_source'], 'Restored selected source differs'
 (output/'original-restored.lean.txt').write_bytes(module_file.read_bytes())
 module_file.write_bytes(source.read_bytes())
 audit_file=CONTEXT/('Audit'+name+'.lean')
 assert not audit_file.exists()
 audit_file.write_bytes(audit.read_bytes())
 (output/'source.lean.txt').write_bytes(source.read_bytes())
 (output/'audit.lean.txt').write_bytes(audit.read_bytes())
 providers=json.loads((ROOT/'PROVIDER_RESTORATION.json').read_text())
 def provider_pins():
  return {x['path']:pin(x['path']) for x in providers['received']}
 original=provider_pins()
 for x in providers['received']:
  assert original[x['path']]=={k:x[k] for k in ['bytes','sha256','git_blob']}
 rv=json.loads((ROOT/'RUNTIME_VERIFICATION.json').read_text())
 assert rv['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
 assert rv['checker_match']
 assert all(x['error']=='missing' and pathlib.Path(x['path']).suffix in {'.a','.o','.ilean'} for x in rv['toolchain_mismatches'])
 assert pin(LEAN)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert pin(CHECKER)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
 runtime_pins={n:pin(SYSROOT/'lib/lean'/n) for n in ['Init.olean','Std.olean','Lean.olean']}
 tmp=output/'tmp';tmp.mkdir()
 env=os.environ.copy()
 env.update({'LEAN_SYSROOT':str(SYSROOT),'LEAN_PATH':str(CONTEXT),'PATH':str(SYSROOT/'bin')+':/usr/bin:/bin','LC_ALL':'C','LEAN_NUM_THREADS':'1','KERNEL_REPLAY_JOBS':'1','KERNEL_REPLAY_BATCH_SIZE':'1','TMPDIR':str(tmp)})
 cpu=min(os.sched_getaffinity(0))
 def limits():
  os.sched_setaffinity(0,{cpu})
  resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
  resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,64*1024**2))
  resource.setrlimit(resource.RLIMIT_CPU,(300,300))
 stages=[('compile',[str(LEAN),*FLAGS,'-o',str(obj.relative_to(CONTEXT)),str(module_file.relative_to(CONTEXT))]),('replay',[str(CHECKER),'-v',module]),('audit',[str(LEAN),*FLAGS,audit_file.name])]
 receipts=[];all_axioms={};object_pin=None
 original_inputs={'source':pin(module_file),'audit':pin(audit_file)}
 write(output/'INPUT.json',{'schema':'p196-root95-local-native-input-v1','module':module,'inputs':original_inputs,'providers':providers,'standard_objects':runtime_pins,'compiler':pin(LEAN),'checker':pin(CHECKER),'cpu':cpu,'limits':{'address_space_bytes':8*1024**3,'cpu_seconds':300,'wall_seconds_per_stage':300},'original_runtime_manifest_sha256':rv['manifest_sha256'],'runtime_qualification':'All3111 retained toolchain files including every .olean and shared library match the original manifest. Only unused .ilean/static linking .a/.o files are absent.','accepted_proof_rebuilds':0,'accepted_proof_replays':0})
 for kind,cmd in stages:
  assert provider_pins()==original
  assert pin(module_file)==original_inputs['source'] and pin(audit_file)==original_inputs['audit']
  before=pin(obj) if obj.exists() else None
  if kind=='compile':assert before is None
  else:assert before==object_pin
  stdout=output/(kind+'.stdout.log');stderr=output/(kind+'.stderr.log')
  start=time.monotonic();timeout=False
  with stdout.open('wb') as out,stderr.open('wb') as err:
   process=subprocess.Popen(cmd,cwd=CONTEXT,env=env,stdout=out,stderr=err,preexec_fn=limits)
   write(output/(kind+'.started.json'),{'command':cmd,'pid':process.pid,'module':module,'kind':kind,'wall_start':time.time()})
   try:ret=process.wait(timeout=300)
   except subprocess.TimeoutExpired:timeout=True;process.kill();ret=process.wait()
  elapsed=time.monotonic()-start
  text=stdout.read_text(errors='replace')+'\n'+stderr.read_text(errors='replace')
  ax={}
  for theorem,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):
   values=[v.strip() for v in body.split(',') if v.strip()]
   assert theorem not in ax
   ax[theorem]=values
  for theorem in re.findall(r"'([^']+)' does not depend on any axioms",text):ax[theorem]=[]
  expected_count=len(config[name]['endpoints'])
  ax_ok=all(set(values)<=ALLOWED for values in ax.values()) and (kind=='replay' or len(ax)==expected_count)
  source_ok=pin(module_file)==original_inputs['source'] and pin(audit_file)==original_inputs['audit']
  provider_ok=provider_pins()==original
  after=pin(obj) if obj.exists() else None
  object_ok=after is not None and (kind=='compile' or after==object_pin)
  pass_stage=ret==0 and not timeout and ax_ok and source_ok and provider_ok and object_ok and not re.search(r'\b(?:warning|error):',text,re.I)
  if kind=='replay':pass_stage=pass_stage and ('replaying '+module in text)
  receipt={'schema':'p196-root95-local-native-stage-v1','module':module,'kind':kind,'command':cmd,'cwd':str(CONTEXT),'environment':{k:env[k] for k in ['LEAN_SYSROOT','LEAN_PATH','PATH','LC_ALL','LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE','TMPDIR']},'status':'PASS' if pass_stage else 'FAILED','returncode':ret,'timed_out':timeout,'elapsed_seconds':elapsed,'source_before':original_inputs,'source_after':{'source':pin(module_file),'audit':pin(audit_file)},'providers_unchanged':provider_ok,'object_before':before,'object_after':after,'stdout':pin(stdout),'stderr':pin(stderr),'observed_axioms':ax,'only_permitted_axioms':all(set(v)<=ALLOWED for v in ax.values()),'single_cpu':cpu,'address_space_limit_bytes':8*1024**3}
  write(output/(kind+'.json'),receipt);receipts.append(receipt);all_axioms[kind]=ax
  print(json.dumps({'module':name,'kind':kind,'status':receipt['status'],'returncode':ret,'seconds':elapsed,'axiom_reports':len(ax),'object':after}),flush=True)
  if not pass_stage:
   print(text[-14000:],flush=True)
   write(output/'RESULT.json',{'schema':'p196-root95-local-native-result-v1','status':'FAILED','module':module,'stages':receipts,'accepted':False,'source':original_inputs['source'],'audit':original_inputs['audit'],'accepted_proof_rebuilds':0,'accepted_proof_replays':0})
   return 1
  object_pin=after
 write(output/'RESULT.json',{'schema':'p196-root95-local-native-result-v1','status':'COMPILE_REPLAY_AUDIT_PASS','module':module,'stages':receipts,'accepted':True,'source':original_inputs['source'],'audit':original_inputs['audit'],'object':object_pin,'observed_axioms':all_axioms,'accepted_proof_rebuilds':0,'accepted_proof_replays':0})
 print(json.dumps({'module':name,'accepted':True,'object':object_pin}),flush=True)
 return 0
if __name__=='__main__':sys.exit(main())

