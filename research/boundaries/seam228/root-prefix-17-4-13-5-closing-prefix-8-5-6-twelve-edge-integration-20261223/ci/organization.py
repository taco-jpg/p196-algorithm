"""Record the repository's unchanged metadata and tooling checks."""
from pathlib import Path
import json, os, subprocess, time

out=Path(os.environ['RUNNER_TEMP'])/'d64b-main-whole5-twelve856'
out.mkdir(parents=True,exist_ok=True)
commands=[
    ['python3','-B','-m','unittest','discover','-s','tools','-p','test_*.py'],
    ['python3','tools/research_catalog.py','--check'],
    ['python3','tools/check_references.py','--check'],
    ['python3','tools/audit_checkpoints.py','--check'],
    ['python3','tools/audit_preservation.py','--check'],
    ['python3','calculation/new_structures/U44/test_alert_check.py'],
]
records=[]
with (out/'organization.log').open('xb') as log:
    for command in commands:
        started=time.monotonic()
        log.write((json.dumps({'command':command})+'\n').encode());log.flush()
        try:
            result=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,timeout=1200)
            row={'command':command,'returncode':result.returncode,'wall_seconds':time.monotonic()-started}
        except subprocess.TimeoutExpired:
            row={'command':command,'returncode':None,'status':'TIMEOUT','wall_seconds':time.monotonic()-started}
        records.append(row);log.flush();os.fsync(log.fileno())
        if row['returncode']!=0:break
record={'schema':'p196-main-organization-execution-v1','status':'PASS' if len(records)==len(commands) and all(x['returncode']==0 for x in records) else 'FAILED_OR_INCOMPLETE','source_commit':os.environ['GITHUB_SHA'],'commands':records}
(out/'organization_execution.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record,sort_keys=True),flush=True)
raise SystemExit(0 if record['status']=='PASS' else 1)
