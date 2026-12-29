#!/usr/bin/env python3
"""Reevaluate only two reviewer alpha-renaming comparisons; retain all prior records."""
from pathlib import Path
import ast
import hashlib
import json
import re

root=Path('/workspace/scratch/uniform-one-small-return-full-independent-review195')
packet=Path('/workspace/scratch/cap-one-small-return-full-source195/packet')
before=(root/'INDEPENDENT_REVIEW.py').read_text()
old="    if text.startswith('∀ i,'):\n        text = re.sub(r'\\bi\\b', 'j', text)\n"
new="    bound = re.match(r'∀ ([A-Za-z_][A-Za-z_0-9]*),', text)\n    if bound:\n        variable = bound.group(1)\n        text = re.sub(r'\\b' + re.escape(variable) + r'\\b', '_bound', text)\n"
assert before.count(old)==1
current=before.replace(old,new,1)
assert current.count(new)==1 and current.replace(new,old,1)==before
after_path=root/'INDEPENDENT_REVIEW_CURRENT.py'
assert not after_path.exists()
after_path.write_text(current)
tree=ast.parse(current)
names={'tokens','inherited_type_tokens','binder_records','declaration'}
pure=ast.Module(body=[node for node in tree.body if isinstance(node,ast.FunctionDef) and node.name in names],type_ignores=[])
namespace={'re':re}
exec(compile(pure,'<four-pure-source-functions>','exec'),namespace)
interfaces=json.loads((packet/'PUBLIC_INTERFACES.json').read_text())['interfaces']
actual=dict(namespace['binder_records'](interfaces[0]['caller_telescope']))
supplier_header=namespace['declaration']((packet/'reference/Q1/OneEightLow111OneImmediateReturn.lean').read_text(),'same_low111_one_q_one_base_at_most_two')
supplier=dict(namespace['binder_records'](supplier_header[1]))
initial=json.loads((root/'INDEPENDENT_DATA.json').read_text())
assert initial['passed']==238 and initial['failed']==2
corrections=[]
selected=set()
for name in ['hPU','hsmall']:
    record_id=interfaces[0]['file']+'.direct.supplier.type.'+name
    selected.add(record_id)
    left=namespace['inherited_type_tokens'](actual[name])
    right=namespace['inherited_type_tokens'](supplier[name])
    assert left==right
    corrections.append({'id':record_id,'pass':True,'current_type':actual[name],
      'supplier_type':supplier[name],'normalized_tokens':left,
      'reason':'Only the bound variable k versus j differed. The complete dependent body is alpha-renamed, with no candidate edit.'})
assert {row['id'] for row in initial['records'] if not row['pass']}==selected
replacement={row['id']:{'id':row['id'],'pass':True,'evidence':{'alpha_equivalent':True,'correction':'REVIEW_PREDICATE_CORRECTION.json'}} for row in corrections}
records=[replacement.get(row['id'],row) for row in initial['records']]
def pin(text):
    raw=text.encode() if isinstance(text,str) else text
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
      'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
correction={'schema':'p196-independent-alpha-selector-correction195-v1',
 'status':'PASS_TWO_CORRECTED_REVIEWER_COMPARISONS','initial_report':pin((root/'INDEPENDENT_DATA.json').read_bytes()),
 'reviewer_delta':{'before':old,'after':new,'whole_inverse':True,'old_checker':pin(before),'current_checker':pin(current)},
 'retained_passing_records':238,'reevaluated_predicates':2,'predicate_records':corrections,
 'candidate_source_changes':0,'author_suite_runs':0,'historical_suite_runs':0,'native_runs':0,
 'whole_corrected_checker_executions':0}
report={**initial,'status':'PASS','passed':240,'failed':0,'records':records,
 'initial_observations':{'passed':238,'failed':2,'preserved_file':'INDEPENDENT_DATA_INITIAL.json'},
 'retained_passing_records':238,'reevaluated_predicates':2,
 'correction_file':'REVIEW_PREDICATE_CORRECTION.json'}
(root/'REVIEW_PREDICATE_CORRECTION.json').write_text(json.dumps(correction,ensure_ascii=False,indent=2)+'\n')
(root/'INDEPENDENT_DATA_CURRENT.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'passed':240,'failed':0,'reused':238,'reevaluated':2,'candidate_changes':0,'native_runs':0,'report':pin((root/'INDEPENDENT_DATA_CURRENT.json').read_bytes())}))
