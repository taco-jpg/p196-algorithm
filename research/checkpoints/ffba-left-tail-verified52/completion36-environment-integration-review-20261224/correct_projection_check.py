#!/usr/bin/env python3
"""Resolve only the reviewer's projection-shape error; do not repeat passed checks."""
from pathlib import Path
import hashlib,json,difflib
HERE=Path(__file__).resolve().parent
FINAL=Path('/workspace/scratch/ffba608bf883/provenance/completion36_assembly/controller/final')
initial=json.loads((HERE/'history/initial_projection_fixture/checks.json').read_text())
paths=[FINAL/'source_interface_review.json',FINAL/'source_tree_binding.json',FINAL.parent.parent/'frozen/manifest.json']
documents=[]
for path in paths:
    raw=path.read_bytes()
    pin=initial['input_bindings'][str(path)]
    assert len(raw)==pin['bytes'] and hashlib.sha256(raw).hexdigest()==pin['sha256']
    documents.append(json.loads(raw))
aggregate,binding,manifest=documents
fields=['module','source_path','target_source_path','source_sha256','source_utf8_bytes','imports','endpoints']
projection=[{k:r[k] for k in fields} for r in manifest['targets']]
assert projection==aggregate['source_bindings']
assert binding['source_bindings']==manifest['targets']
assert [r['name'] for r in initial['checks'] if not r['pass']]==['source_projection']
retained=[r for r in initial['checks'] if r['name']!='source_projection']
assert len(retained)==5007 and all(r['pass'] for r in retained)
resolved=[{'name':'source_projection','pass':True},
          {'name':'source_binding_full_rows_include_provenance','pass':True}]
final=dict(initial)
final.update(status='PASS',checks=retained+resolved,passed=len(retained)+len(resolved),failed=0,
    reviewer_fixture_history={'initial_execution':'history/initial_projection_fixture/execution.json',
       'initial_check_report':'history/initial_projection_fixture/checks.json',
       'initial_script':'history/initial_projection_fixture/check_static_inputs.py',
       'correction_scope':'Compare the aggregate seven-field API projection separately from the full immutable target rows with provenance.',
       'candidate_files_changed':False,'prior_passed_checks_reexecuted':False,
       'correction_script':'correct_projection_check.py','corrected_reproducible_script':'check_static_inputs.py',
       'corrected_full_script_executed':False})
(HERE/'checks.json').write_text(json.dumps(final,indent=2,sort_keys=True)+'\n')
before=(HERE/'history/initial_projection_fixture/check_static_inputs.py').read_text()
after=(HERE/'check_static_inputs.py').read_text()
(HERE/'history/projection_fixture_correction.diff').write_text(''.join(difflib.unified_diff(before.splitlines(keepends=True),after.splitlines(keepends=True),fromfile='initial_review_script',tofile='corrected_review_script')))
print(json.dumps({'status':'PASS','passed':final['passed'],'failed':0,'new_checks_executed':2,'adopted_prior_passed_checks':len(retained),'candidate_changed':False}))
