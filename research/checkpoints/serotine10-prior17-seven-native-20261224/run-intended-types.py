#!/usr/bin/env python3
"""Compile the exact seven intended imported types after the canonical gate."""
from pathlib import Path
import hashlib,json,os,re,subprocess,time
root=Path.cwd();packet=root/'research/checkpoints/serotine10-prior17-seven-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-prior17-seven-evidence';out.mkdir(parents=True,exist_ok=True)
frozen=json.loads((packet/'frozen-gate.json').read_text())
source=(root/frozen['intended_audit']['snapshot']).read_bytes()
assert hashlib.sha256(source).hexdigest()==frozen['intended_audit']['source_sha256']
dest=root/'lean'/'Prior17SevenImportedTypes.lean';dest.write_bytes(source)
(out/'ImportedTypes.lean.txt').write_bytes(source)
start_record=json.loads((Path(os.environ['RUNNER_TEMP'])/'r10-prior17-seven-native-start.json').read_text())
remaining=1200-(time.monotonic()-start_record['monotonic'])
assert remaining>0,'Combined native gate budget exhausted'
cmd=['lake','env','lean','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true',str(dest)]
began=time.monotonic()
record={'status':'running','command':cmd,'cwd':str(root/'lean'),'source_sha256':hashlib.sha256(source).hexdigest(),'timeout_seconds':remaining,'started_at_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())}
(out/'started.json').write_text(json.dumps(record,indent=2)+'\n')
with (out/'original.log').open('wb') as log:
    try:
        p=subprocess.run(cmd,cwd=root/'lean',stdout=log,stderr=subprocess.STDOUT,timeout=remaining)
        code=p.returncode
    except subprocess.TimeoutExpired:code=124
text=(out/'original.log').read_text(errors='replace')
seen={name:[] if not axioms else [a.strip() for a in axioms.split(',')] for name,axioms in re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text.replace('\n ',' '),re.M)}
expected=set(frozen['new_endpoints'])
ok=code==0 and set(seen)==expected and all(set(v)<= {'propext','Classical.choice','Quot.sound'} for v in seen.values())
record.update(status='passed' if ok else 'failed',returncode=code,wall_seconds=time.monotonic()-began,observed_axioms=seen,exact_seven_intended_types_compiled=code==0)
(out/'types-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(text,end='')
print(json.dumps(record))
raise SystemExit(0 if ok else 1)
