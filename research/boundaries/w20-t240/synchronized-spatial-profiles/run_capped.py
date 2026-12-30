"""Record one new compile, checker replay or imported audit. Existing receipts are immutable."""
import os,pathlib,hashlib,sys,json,subprocess,time,shlex
from pathlib import Path
module,op,name=sys.argv[1:]
stem='W20Spatial/'+module
source=Path(stem+'.lean')
obj=Path(os.environ['BUILD'])/(stem+'.olean')
base=Path('evidence/attempts')/name
assert not base.exists()
base.mkdir(parents=True)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if op=='build':
    cmd=['prlimit','--data=1400000000','--','lean','-j1','-DwarningAsError=true','-o',str(obj),str(source)]
elif op=='replay':
    cmd=[os.environ.get('LEAN4CHECKER',os.environ['WORK']+'/../decimal-relative/.work/lean4checker/.lake/build/bin/lean4checker'),'W20Spatial.'+module]
elif op=='audit':
    source=Path('Audit'+module+'.lean')
    cmd=['lean','-j1','-DwarningAsError=true',str(source)]
else:
    raise ValueError(op)
import fcntl
lock_path = Path(os.environ.get('LEAN_LOCK',str(Path(os.environ['WORK']).parent / '.p196-lean-queue.lock')))
with lock_path.open('a') as lock:
    queued=time.monotonic()
    fcntl.flock(lock,fcntl.LOCK_EX)
    start=time.monotonic()
    r=subprocess.run(['timeout','35',*cmd],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
dt=time.monotonic()-start
(base/'output.log').write_bytes(r.stdout)
if r.returncode:
    (base/'failed.lean.in').write_bytes(source.read_bytes())
record={'queue_wait_seconds':round(start-queued,4),'op':op,'module':module,'command':shlex.join(cmd),'elapsed_seconds':round(dt,4),
        'returncode':r.returncode,'source_sha256':digest(source),'log_sha256':digest(base/'output.log'),
        'object_sha256':digest(obj) if obj.exists() and (op!='build' or r.returncode==0) else None}
(base/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(record)
print(r.stdout.decode()[:12500])
sys.exit(r.returncode)
