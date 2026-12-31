#!/usr/bin/env python3
"""Execute only the unchanged pair preparation, preflight, and seal; no Lean tools."""
from pathlib import Path
import hashlib,json,subprocess,time
D=Path('/workspace/library-files/p196-root114-local-pair-recovery-5c8c105226cc')
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root113-two-independent-hosted-v2')
rows=[]
for name,cpu in [('prepare_ram.py',7),('preflight.py',6),('seal_controls.py',6)]:
 command=['taskset','-c',str(cpu),'python3','-B',str(W/name)]
 log=D/(name+'.log');start=time.monotonic()
 with log.open('xb') as f:
  result=subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,timeout=600)
 b=log.read_bytes();rows.append(dict(name=name,command=command,exit_code=result.returncode,seconds=time.monotonic()-start,log=dict(path=str(log),bytes=len(b),sha256=hashlib.sha256(b).hexdigest()),native_actions=0))
 (D/'pure_preparation_result.json').write_text(json.dumps(dict(status='RUNNING' if result.returncode==0 else 'FAILED_PRESERVED_NO_NATIVE',actions=rows,native_actions=0),indent=2)+'\n')
 print(b.decode(),flush=True)
 if result.returncode:raise SystemExit(result.returncode)
record=dict(status='PASS_PURE_PREPARATION_AND_FROZEN_SEAL',actions=rows,native_actions=0,accepted_provider_replays=0,workflow_activated=False)
(D/'pure_preparation_result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'new_required_native_actions':8,'native_actions_executed':0}),flush=True)
