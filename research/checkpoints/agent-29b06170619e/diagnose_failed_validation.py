"""Expose exact diagnostics hidden by the canonical verifier's tail limit.

This runs only after a failed canonical build and does not turn that
failure into a success. No gate, compiler, or proof policy is changed.
"""
from pathlib import Path
import hashlib,json,os,re,resource,subprocess,time

root=Path.cwd()
dest=root/'research/checkpoints/agent-29b06170619e'
report=json.loads((dest/'validation_verification.json').read_text())
phase=report.get('phases',{}).get('build',{})
if phase.get('status')!='failed':
    print('No failed build to diagnose.')
    raise SystemExit(0)
tail=phase.get('diagnostic_tail','')
failed=re.findall(r'^- (P196\.[A-Za-z0-9_.]+)$',tail,re.M)
records=[]

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))

for module in failed:
    source=root/'lean'/Path(module.replace('.','/')+'.lean')
    path=dest/'validation_diagnostics'/(module.replace('.','_')+'.log')
    path.parent.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    with path.open('w') as out:
        try:
            result=subprocess.run(['lake','env','lean','-j1',str(source)],
                cwd=root/'lean',stdout=out,stderr=subprocess.STDOUT,
                preexec_fn=limits,timeout=1210)
            code=result.returncode
        except subprocess.TimeoutExpired:
            code='TIMEOUT'
    record={'module':module,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'exit_code':code,'seconds':time.monotonic()-start,'log':str(path.relative_to(dest)),
            'status':'DIAGNOSTIC ONLY; original canonical verdict remains failed'}
    records.append(record)
    print(json.dumps(record),flush=True)
    print(path.read_text(),flush=True)
(dest/'validation_diagnostics.json').write_text(json.dumps(records,indent=2)+'\n')
