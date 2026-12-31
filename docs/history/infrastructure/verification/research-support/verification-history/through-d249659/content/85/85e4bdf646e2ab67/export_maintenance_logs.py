#!/usr/bin/env python3
"""Emit bounded diagnostics first; retain every generated output in the required artifact."""
from pathlib import Path
import json,os
from io_exact import pin,relative
from log_frames import emit
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-maintenance';E.mkdir(exist_ok=True)
A=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation'
files=[];omitted=[];used=0
def add(name,q,limit=2*1024*1024):
 global used
 if not q.is_file():return
 assert not q.is_symlink();b=q.read_bytes();relative(name)
 if len(b)>limit or used+len(b)>6*1024*1024:omitted.append(dict(path=name,raw=pin(b),reason='Diagnostic channel bound; full bytes retained in the required artifact'));return
 files.append((name,b));used+=len(b)
for name in ('result.json','catalog_outputs.declared.json','working_tree_status.nul'):add('maintenance/'+name,E/name)
if (E/'result.json').is_file():
 result=json.loads((E/'result.json').read_bytes())
 for row in result.get('commands',[]):
  if row['exit_code']!=0 or row['wall_timeout']:add('maintenance/'+row['name']+'.log',E/(row['name']+'.log'))
 for row in result.get('commands',[]):
  if row['exit_code']==0 and not row['wall_timeout'] and not row['name'].startswith('fetch_'):add('maintenance/'+row['name']+'.log',E/(row['name']+'.log'),256*1024)
add('maintenance/activation_guard.json',A/'guard.json')
add('maintenance/detached_review_manifest.json',A/'detached_review_manifest.json')
files.append(('maintenance/diagnostic_omissions.json',(json.dumps(dict(omitted=omitted,generated_outputs_in_main_artifact=True),indent=2)+'\n').encode()))
record=emit('maintenance',files,dict(run_id=os.environ['GITHUB_RUN_ID'],run_attempt=os.environ['GITHUB_RUN_ATTEMPT'],commit=os.environ['GITHUB_SHA'],complete_all_OUTPUTS_bytes_retained_in_main_artifact=True,diagnostics_before_bulk=True,no_proof_or_provider_execution=True,omissions=len(omitted)))
(E/'exact_log_export.json').write_text(json.dumps(record,indent=2)+'\n')
