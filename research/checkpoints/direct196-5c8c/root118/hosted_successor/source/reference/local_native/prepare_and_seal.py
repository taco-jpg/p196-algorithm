#!/usr/bin/env python3
"""Execute only exact RAM copying, pure readiness, and sealing; never Lean/checker."""
from pathlib import Path
import json,os,subprocess
W=Path(__file__).resolve().parent
assert os.sched_getaffinity(0)=={6},'CPU6 preparation only'
assert not (W/'stage/attempts').exists() and not (W/'controls/manifest.json').exists()
result=[];record=W.parent/(W.name+'.preparation_result.json')
assert not record.exists(),'preserve any earlier preparation result'
for name in ['prepare_ram.py','preflight.py','seal_controls.py']:
 r=subprocess.run(['python3','-B',str(W/name)],cwd=str(W),capture_output=True,text=True)
 result.append(dict(step=name,exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr))
 record.write_text(json.dumps({'steps':result,'native_actions':0,'accepted_provider_builds':0,'accepted_provider_replays':0},indent=2)+'\n')
 print(json.dumps(result[-1]),flush=True)
 if r.returncode:raise SystemExit(r.returncode)
print(json.dumps({'status':'PREPARED_PREFLIGHTED_SEALED_NO_NATIVE','path_map':str(W/'path_map.json'),'result':str(record)}))
