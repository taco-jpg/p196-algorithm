#!/usr/bin/env python3
"""Expose bounded exact maintenance diagnostics while retaining the full artifact."""
from pathlib import Path
import json,os
from log_frames import emit
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-maintenance'
files=[]
def add(name,q):
 if q.is_file():
  assert not q.is_symlink();files.append((name,q.read_bytes()))
for name in ('result.json','catalog_outputs.declared.json','working_tree_status.nul','generated.diff'):add('maintenance/'+name,E/name)
if (E/'result.json').exists():
 result=json.loads((E/'result.json').read_bytes())
 for row in result.get('commands',[]):
  if not row['name'].startswith('fetch_') or row['exit_code']!=0 or row['wall_timeout']:
   add('maintenance/'+row['name']+'.log',E/(row['name']+'.log'))
 declared={x['path'] for x in result.get('generated_catalog_outputs',[])}
 status=(E/'working_tree_status.nul').read_bytes() if (E/'working_tree_status.nul').exists() else b''
 entries=status.split(b'\0');i=0
 while i<len(entries):
  row=entries[i];i+=1
  if not row:continue
  assert len(row)>=4
  name=row[3:].decode('utf-8')
  if name in declared:add('maintenance/generated_files/'+name,E/'generated_files'/name)
  if b'R' in row[:2] or b'C' in row[:2]:i+=1
guard=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation/guard.json'
add('maintenance/activation_guard.json',guard)
record=emit('maintenance',files,dict(run_id=os.environ.get('GITHUB_RUN_ID'),run_attempt=os.environ.get('GITHUB_RUN_ATTEMPT'),commit=os.environ.get('GITHUB_SHA'),complete_all_OUTPUTS_bytes_retained_in_main_artifact=True,log_subset='actual gate diagnostics plus exact generated diff and changed declared outputs',no_proof_or_provider_execution=True))
E.mkdir(exist_ok=True);(E/'exact_log_export.json').write_text(json.dumps(record,indent=2)+'\n')
