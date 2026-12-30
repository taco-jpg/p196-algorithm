import sys,pathlib,time,subprocess,os,hashlib,json,resource
from pathlib import Path
module=sys.argv[1]
src=Path(module+'.lean')
dest=Path(module+'.olean')
history=Path('history')/module
history.mkdir(exist_ok=True,parents=True)
run=history/('%02d'%(len(list(history.iterdir()))+1))
run.mkdir()
(run/'source.lean.in').write_bytes(src.read_bytes())
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
info={'module':module,'source':h(src),'commands':[]}
def invoke(cmd,label):
 before=time.monotonic()
 try:
  p=subprocess.run(cmd,capture_output=True,stderr=None if False else None,text=True,timeout=450)
  out=p.stdout+p.stderr
  rc=p.returncode
 except subprocess.TimeoutExpired as e:
  rc=124
  out=str(e)
 (run/(label+'.log')).write_text(out)
 info['commands'].append({'command':' '.join(cmd),'exit':rc,'seconds':round(time.monotonic()-before,3),'maxrss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
 print(label,info['commands'][-1],flush=True)
 (run/'result.json').write_text(json.dumps(info,indent=2)+'\n')
 if rc:
  print(out[:4800])
  sys.exit(1)
 if label=='compile':print(out[:1400])
invoke(['lean','-j1','-DwarningAsError=true','-o',str(dest),str(src)],'compile')
info['object']=h(dest)
invoke([os.environ['CHECKER'],'-v',module],'replay')
assert h(dest)==info['object']
endpoints=[s.split()[-1] for s in src.read_text().splitlines() if s.startswith('#print axioms')]
assert endpoints
au=Path('Audit'+module+'.lean')
au.write_text('import '+module+'\n\n'+''.join('#check '+e+'\n#print axioms '+e+'\n' for e in endpoints))
(run/'audit.lean.in').write_bytes(au.read_bytes())
invoke(['lean','-j1','-DwarningAsError=true',str(au)],'audit')
audit=(run/'audit.log').read_text()
assert not any(x in audit for x in ['sorryAx','ofReduceBool','admit'])
print('success',run,info['source'],info['object'])
