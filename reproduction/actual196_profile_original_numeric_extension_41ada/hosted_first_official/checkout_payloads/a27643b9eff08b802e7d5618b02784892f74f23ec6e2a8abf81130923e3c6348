"""Independent source-only review of the sole new reverse-collector compile."""
from pathlib import Path
import ast
import hashlib
import json

ROOT=Path('/workspace/scratch/41adaf5a294f')
HERE=ROOT/'collector_reverse_correspondence/harness'
def sha(path):
    with path.open('rb') as handle:return hashlib.file_digest(handle,'sha256').hexdigest()
old=ROOT/'inactive_tail_concrete_witness/harness/compile_new_module.py'
new=HERE/'compile_new_module.py'
assert sha(old)=='8ca86b5d0bb4d0323d931cdf3292f93529514cc75ed8cff1af8995322fad342c'
assert sha(new)=='40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5'
derivation=json.loads((HERE/'source_derivation.json').read_text())
assert len(derivation['edits'])==6
text=old.read_text()
for edit in derivation['edits']:
    at=edit['offset'];before=edit['before'];after=edit['after']
    assert text[at:at+len(before)]==before
    text=text[:at]+after+text[at+len(before):]
assert text.encode()==new.read_bytes()
for edit in reversed(derivation['edits']):
    at=edit['offset'];before=edit['before'];after=edit['after']
    assert text[at:at+len(after)]==after
    text=text[:at]+before+text[at+len(after):]
assert text.encode()==old.read_bytes()
ast.parse(new.read_bytes())
assert sha(HERE/'execution_inputs.json')=='8690c5cdfff960866ac5575926dea51994fc82ee12ba08b6678389cf4f4d55da'
inputs=json.loads((HERE/'execution_inputs.json').read_text())
prior=json.loads((ROOT/'inactive_tail_concrete_witness/harness/execution_inputs.json').read_text())
old_rows={row['path']:row['sha256'] for row in prior['protected_files']}
rows={row['path']:row['sha256'] for row in inputs['protected_files']}
assert len(rows)==len(inputs['protected_files'])==232
assert len(old_rows)==207 and all(rows.get(path)==digest for path,digest in old_rows.items())
for path,digest in rows.items():assert sha(Path(path))==digest,path
assert inputs['dependency_count']==77 and inputs['complete_closure_count']==78
assert inputs['source_sha256']=='1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'
plan=json.loads((HERE/'endpoint_plan.json').read_text())
assert plan['module_count']==1 and plan['endpoint_count']==len(plan['endpoints'])==4
assert plan['module']=='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse'
target=ROOT/'anchored_successor_normalization/native/lean'/Path(*plan['module'].split('.'))
assert sha(target.with_suffix('.lean'))==inputs['source_sha256']
assert not target.with_suffix('.olean').exists()
source=new.read_text()
for unchanged in ('"-j1"','"-DwarningAsError=true"','8*1024**3','1<=args.seconds<=1200',
                  '1<=args.stack_kib<=262144','raise RuntimeError("reuse successful object")',
                  'protected_after==protected_before','resource.RLIMIT_AS'):
    assert unchanged in source,unchanged
result={'schema':'p196-reverse-collector-independent-compile-boundary-review-v1',
 'status':'PASS_REVERSE_COLLECTOR_COMPILE_EXECUTION_SOURCE',
 'harness_sha256':sha(new),'parent_harness_sha256':sha(old),
 'execution_inputs_sha256':sha(HERE/'execution_inputs.json'),
 'endpoint_plan_sha256':sha(HERE/'endpoint_plan.json'),
 'new_source_sha256':inputs['source_sha256'],'module':plan['module'],
 'modules':1,'endpoints':plan['endpoints'],'old_protected_bindings':207,
 'current_protected_bindings':232,'accepted_dependencies':77,'complete_closure':78,
 'exact_forward_and_inverse_edits':6,'all_old_pins_preserved':True,
 'all_current_pins_match':True,'target_object_absent_before_first_compile':True,
 'strict_flags_and_limits_unchanged':True,'proposed_timeout_seconds':300,
 'successful_object_repeat_refusal_unchanged':True,'compile_calls':0,'checker_calls':0,
 'proof_calls':0,'review_source_sha256':sha(Path(__file__))}
out=HERE/'root_compile_boundary_review.json'
with out.open('x') as handle:json.dump(result,handle,indent=2,sort_keys=True);handle.write('\n')
print(json.dumps({'status':result['status'],'sha256':sha(out),'protected_files':len(rows)}))
