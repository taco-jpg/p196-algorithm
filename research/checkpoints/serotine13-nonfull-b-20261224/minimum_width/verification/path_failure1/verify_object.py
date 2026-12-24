import os,json,subprocess,pathlib,resource,sys,time,hashlib
cfg=json.load(open('/tmp/p196-direct196-runtime-x05dfni5/runtime.json'))
root=pathlib.Path('/workspace/scratch/4b38b451f007/p196_nonfull_b')
module=sys.argv[1]; label=sys.argv[2]; names=sys.argv[3:]
if not names: raise SystemExit('Provide exact endpoint names')
source=root/'lean'/pathlib.Path(*module.split('.')).with_suffix('.lean')
obj=source.with_suffix('.olean')
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
compiled=json.loads((root/'verification'/f'{module}.{label}.json').read_text())
assert compiled['exit']==0
assert compiled['source_sha256']==sha(source)
assert compiled['object_sha256']==sha(obj)
extra='/tmp/p196-direct196-runtime-x05dfni5/B_obstruction_available/lean'
env=os.environ.copy();env['LEAN_SYSROOT']=cfg['lean_sysroot'];env['LEAN_PATH']=':'.join([str(root/'lean'),extra,cfg['dependency_root']]);env['PATH']=str(pathlib.Path(cfg['lean']).parent)+':'+env['PATH']
def lim():resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
def run(cmd,logpath):
 start=time.monotonic()
 with logpath.open('w') as log:
  try:r=subprocess.run(cmd,env=env,cwd=root/'lean',stdout=log,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=lim);code=r.returncode
  except subprocess.TimeoutExpired:code='TIMEOUT_1200'
 return dict(command=cmd,exit=code,seconds=time.monotonic()-start,log=str(logpath),log_sha256=sha(logpath))
base=root/'verification'/f'{module}.{label}'
before=sha(obj)
replay=run([cfg['checker'],module],base.with_name(base.name+'.replay.log'))
after=sha(obj)
audit=base.with_name(base.name+'.audit.lean')
audit.write_text('import '+module+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
audit_result=run([cfg['lean'],'-j1','-DwarningAsError=true',str(audit)],base.with_name(base.name+'.audit.log'))
audit_text=pathlib.Path(audit_result['log']).read_text()
forbidden=['sorryAx','Lean.ofReduceBool','Lean.trustCompiler']
receipt=dict(module=module,source_sha256=sha(source),object_sha256_before=before,object_sha256_after=after,compiler=compiled,replay=replay,audit=audit_result,audit_endpoints=names,dependency_receipt=cfg['dependency_identity_receipt'],dependency_receipt_sha256=sha(cfg['dependency_identity_receipt']),memory_limit_bytes=8*1024**3,timeout_seconds=1200)
receipt['same_object']=before==after
receipt['audit_forbidden_names_present']=[n for n in forbidden if n in audit_text]
receipt['success']=replay['exit']==0 and audit_result['exit']==0 and before==after and not receipt['audit_forbidden_names_present']
(base.with_name(base.name+'.verified.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2));print(audit_text)
