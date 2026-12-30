#!/usr/bin/env python3
"""Capture complete build diagnostics; canonical verification remains mandatory."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]);assert out.is_dir()
intake=json.loads((root/'intake.json').read_bytes())
modules=[]
for path,expected in sorted(intake['source_modules'].items()):
    assert path.startswith('lean/P196/') and path.endswith('.lean')
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==expected
    module=path[5:-5].replace('/','.')
    assert all(p.isidentifier() for p in module.split('.'))
    modules.append(module)
assert os.environ.get('LEAN_NUM_THREADS')=='1'
log=out/'full_build.log';receipt=out/'full_build_receipt.json'
assert not log.exists() and not receipt.exists()
begin=time.monotonic()
with log.open('xb') as f:
    result=subprocess.run(['lake','build',*modules],cwd='lean',stdout=f,stderr=subprocess.STDOUT)
raw=log.read_bytes()
record={'status':'COMPILE_ONLY_CANONICAL_GATE_REQUIRED' if result.returncode==0 else 'ACTUAL_BUILD_FAILED',
    'exit_code':result.returncode,'elapsed_seconds':time.monotonic()-begin,'modules':modules,
    'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
    'log_sha256':hashlib.sha256(raw).hexdigest(),'log_bytes':len(raw),
    'official_replay_performed_by_this_helper':False,'P196_resolved':False}
receipt.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record),flush=True)
if result.returncode:sys.stdout.write(raw.decode('utf-8',errors='replace'))
sys.exit(result.returncode)
