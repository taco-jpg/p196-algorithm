#!/usr/bin/env python3
"""Print only exact new-target gate evidence and raw target objects, never suppliers."""
from pathlib import Path
import json,os
from log_frames import emit
D=Path(__file__).resolve().parent;p=json.loads((D/'activation_policy.json').read_bytes())
W=Path(p['workspace']);R=Path(p['ram_stage']);files=[]
actions=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def add(name,q):
 if q.exists():
  assert q.is_file() and not q.is_symlink()
  files.append((name,q.read_bytes()))
assert p['new_targets']==['P196.Direct196Overflow.BTwoEightNineFourthBound','P196.Direct196Overflow.BOneFiveTenFourthLowerBound']
for module in p['new_targets']:
 short=module.rsplit('.',1)[1];A=W/'stage/attempts'/short/'attempt01'
 for name in ['outcome.json']+[a+suffix for a in actions for suffix in ('.json','.log')]:
  add('new_gate_evidence/'+short+'/'+name,A/name)
 add('new_raw_objects/'+module.replace('.','/')+'.olean',R/'lib'/(module.replace('.','/')+'.olean'))
for name in ('accepted.json','completion.json'):add('new_gate_evidence/'+name,W/'stage'/name)
assert len(files)<=22
record=emit('native-new-targets',files,dict(run_id=os.environ.get('GITHUB_RUN_ID'),run_attempt=os.environ.get('GITHUB_RUN_ATTEMPT'),commit=os.environ.get('GITHUB_SHA'),new_targets=p['new_targets'],no_provider_binary_or_runtime_or_tokens=True,acceptance_requires_original_four_actual_passes=True,unknown8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED'))
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-export';E.mkdir(exist_ok=True)
(E/'exact_log_export.json').write_text(json.dumps(record,indent=2)+'\n')
