"""Record the repository's unchanged metadata and tooling checks."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

out=Path(os.environ['RUNNER_TEMP'])/'d64b-carry-span-order-flux'
out.mkdir(parents=True,exist_ok=True)
commands=[
    ['python3','tools/research_catalog.py','--write'],
    ['python3','tools/research_catalog.py','--check'],
    ['python3','tools/check_references.py','--check'],
    ['python3','tools/audit_checkpoints.py','--check'],
    ['python3','tools/audit_preservation.py','--check'],
    ['python3','tools/check_documentation_language.py','--check'],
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
record={'schema':'p196-span-order-flux-organization-execution-v1','status':'PASS' if len(records)==len(commands) and all(x['returncode']==0 for x in records) else 'FAILED_OR_INCOMPLETE','source_commit':os.environ['GITHUB_SHA'],'commands':records}
# Use only the canonical generator's declared output paths.
sys.path.insert(0,str(Path.cwd()/'tools'))
from research_catalog import OUTPUTS
generated=[]
for name in sorted(OUTPUTS):
    path=Path(name)
    if path.is_file():
        raw=path.read_bytes()
        generated.append({'path':name,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)})
patch=subprocess.run(['git','diff','--binary','--no-ext-diff','--no-renames','--',*sorted(OUTPUTS)],check=True,capture_output=True).stdout
(out/'catalog.patch').write_bytes(patch)
(out/'generated_catalog_outputs.json').write_text(json.dumps(generated,indent=2,sort_keys=True)+'\n')
record['catalog_output_paths_from_canonical_generator']=sorted(OUTPUTS)
record['generated_catalog_outputs_sha256']=hashlib.sha256((out/'generated_catalog_outputs.json').read_bytes()).hexdigest()
record['catalog_patch_sha256']=hashlib.sha256(patch).hexdigest()
(out/'organization_execution.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record,sort_keys=True),flush=True)
raise SystemExit(0 if record['status']=='PASS' else 1)
