import os,json,subprocess,pathlib,resource,sys,time,hashlib
cfg=json.load(open('/tmp/p196-direct196-runtime-x05dfni5/runtime.json'))
root=pathlib.Path('/workspace/scratch/4b38b451f007/p196_nonfull_b')
module=sys.argv[1]; label=sys.argv[2] if len(sys.argv)>2 else 'compile'
env=os.environ.copy();env['LEAN_SYSROOT']=cfg['lean_sysroot'];env['LEAN_PATH']=str(root/'lean')+':'+cfg['dependency_root'];env['PATH']=str(pathlib.Path(cfg['lean']).parent)+':'+env['PATH']
p=root/'lean'/pathlib.Path(*module.split('.')).with_suffix('.lean')
cmd=[cfg['lean'],'-j1','-DwarningAsError=true','-o',str(p.with_suffix('.olean')),str(p)]
def lim(): resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
logpath=root/'verification'/f'{module}.{label}.log'; start=time.monotonic()
with logpath.open('w') as log:
 try: r=subprocess.run(cmd,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=lim); code=r.returncode
 except subprocess.TimeoutExpired: code='TIMEOUT_1200'
receipt=dict(command=cmd,exit=code,seconds=time.monotonic()-start,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),log_sha256=hashlib.sha256(logpath.read_bytes()).hexdigest(),memory_limit_bytes=8*1024**3,timeout_seconds=1200)
if code==0: receipt['object_sha256']=hashlib.sha256(p.with_suffix('.olean').read_bytes()).hexdigest()
(root/'verification'/f'{module}.{label}.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2)); print(logpath.read_text())
