from pathlib import Path
import subprocess,os,json,hashlib,time,sys,resource
ROOT=Path('/tmp/p196-r532');PROJ=ROOT/'lean';E=ROOT/'refutation-proof-evidence'
module=sys.argv[1];label=sys.argv[2] if len(sys.argv)>2 else 'attempt1'
source=PROJ/Path(*module.split('.')).with_suffix('.lean')
object_path=PROJ/'.lake/build/lib/lean'/Path(*module.split('.')).with_suffix('.olean')
object_path.parent.mkdir(parents=True,exist_ok=True)
folder=E/(module.split('.')[-1]+'-'+label);folder.mkdir(exist_ok=True)
env=os.environ.copy();env['PATH']='/tmp/lean-4.19.0-linux/bin:/usr/local/bin:/usr/bin:/bin'
cmd=['lake','env','lean','-o',str(object_path),str(source)]
source_bytes=source.read_bytes();(folder/'source.lean').write_bytes(source_bytes)
record={'module':module,'source':str(source),'source_sha256':hashlib.sha256(source_bytes).hexdigest(),'command':cmd,'cwd':str(PROJ),'status':'running'}
(folder/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
t0=time.monotonic()
with (folder/'compile.stdout').open('w') as out,(folder/'compile.stderr').open('w') as err:
 try:
  p=subprocess.run(cmd,cwd=PROJ,env=env,stdout=out,stderr=err,timeout=1200)
  record['exit_code']=p.returncode
 except subprocess.TimeoutExpired:record['exit_code']=124
record['max_rss_kb']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
record['elapsed_seconds']=time.monotonic()-t0;record['status']='compiled' if record['exit_code']==0 else 'failed'
if record['exit_code']==0:
 record['object']=str(object_path);record['object_sha256']=hashlib.sha256(object_path.read_bytes()).hexdigest()
(folder/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record));print((folder/'compile.stdout').read_text()[-12000:]);print((folder/'compile.stderr').read_text()[-4000:])
sys.exit(record['exit_code'])
