from pathlib import Path
import json,hashlib,difflib,re
p=Path('/workspace/scratch/ee28969dc423/completewidth/revisions/v2_compile_repair002')
m=json.loads((p/'composite_review_inputs.json').read_text())
files={}
for k,v in m['files'].items():
 b=Path(v['path']).read_bytes()
 assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256'],k
 files[k]=b.decode()
old,prev,new=[files[k] for k in ['failed_source','previous_source','repaired_source']]
headers=lambda s: re.findall(r'(?ms)^theorem\s+.*?\s:=\s',s)
assert len(headers(old))==31 and headers(old)==headers(prev)==headers(new)
prints=lambda s:re.findall(r'(?m)^#print axioms .+$',s)
imports=lambda s:re.findall(r'(?m)^import .+$',s)
assert len(prints(old))==31 and prints(old)==prints(prev)==prints(new)
assert imports(old)==imports(prev)==imports(new)
expected=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='failed202ad/EightBulkCompleteWidthContinuationV2.lean.txt',tofile='repair001/EightBulkCompleteWidthContinuationV2.lean.txt'))
assert expected==files['patch'] and sum(x.startswith('@@ ') for x in expected.splitlines())==4
assert prev.replace('List.zipWith Nat.add','List.zipWith ((· + ·) : Nat → Nat → Nat)',1)==new
b5=json.loads(files['review_b5']);d2=json.loads(files['review_d2']);r=json.loads(files['latest_compile_receipt'])
assert b5['failed_source_sha256']==m['files']['failed_source']['sha256']
assert b5['repaired_source_sha256']==m['files']['previous_source']['sha256']
assert d2['failed_source_sha256']==m['files']['previous_source']['sha256']
assert d2['repaired_source_sha256']==m['files']['repaired_source']['sha256']
assert r['returncode']==1 and r['child_pid']==2542 and not r['timed_out']
assert r['source_before_sha256']==r['source_after_sha256']==m['files']['previous_source']['sha256']
errors=[x for x in files['latest_compile_log'].splitlines() if 'error:' in x]
assert len(errors)==1 and "tactic 'rewrite' failed" in errors[0] and ':496:6:' in errors[0]
assert 'sorryAx' in files['latest_compile_log']
record={
 'schema':'p196-root-cumulative-v2-source-repair-review-v1',
 'status':'PASS_SOURCE_REPAIR_REVIEW_NATIVE_PENDING',
 'reviewer':'researcher24/root independent composite review',
 'failed_source_sha256':m['files']['failed_source']['sha256'],
 'previous_source_sha256':m['files']['previous_source']['sha256'],
 'repaired_source_sha256':m['files']['repaired_source']['sha256'],
 'repaired_source_bytes':m['files']['repaired_source']['bytes'],
 'patch_sha256':m['files']['patch']['sha256'],
 'statement_headers_unchanged':31,
 'printed_endpoint_inventory_unchanged':31,
 'imports_unchanged':True,
 'new_native_processes_launched':0,
 'new_mathematical_credit':0,
 'actual_failed_runs':[51660725300,51667654234],
 'prior_independent_reviews':[m['files'][k] for k in ['review_b5','review_d2']],
 'latest_actual_failure':{'compile_receipt_sha256':m['files']['latest_compile_receipt']['sha256'],'log_sha256':m['files']['latest_compile_log']['sha256'],'exit':1,'pid':2542,'elapsed_seconds':r['elapsed_seconds'],'diagnostic_count':1,'diagnostic':errors[0],'accepted_module_or_stage':False},
 'changes':[
  'Unchanged hk premise is used by a proof-local underscore witness; resolves the actual original unused-variable warning without altering hypotheses.',
  'The existing mass namespace reduction limit rises from1000 to20000; theorem statements and native process limits remain unchanged.',
  'The original zipWith summands are explicitly typed Nat-to-Nat-to-Nat using the same addition notation as the existing sum_zipWith_add pattern. This retains the intended natural-number sum before its Int cast and repairs the actual da454 rewrite diagnostic.',
  'GenuineGuards is unfolded before ordinary decide, exposing its decidable conjunction without changing either actual guard.'
 ],
 'composition':'The exact original202ad-to-new8626 four-hunk diff was recomputed from pinned actual sources. Original b5 review and subsequent d2 one-line review are retained unchanged as historical evidence; no failed run is reclassified.',
 'legacy_diff_labels':'The old repair001 diff filename is a stable format label required by the byte-identical existing verifier. Actual new source identity is8626 at repair002; this record does not relabel da454 as successful.',
 'proof_scope_unchanged':'Same31 declarations:5walk,5suffix,3lap,4mass,14two-edge controls. Finite0-to1-to2 controls are not closed304*k walks. No original196 conclusion.',
 'remaining_requirement':'Actual strict compilation, SAME-object official replay, and all31 explicit imported type/axiom audits must pass in the reviewed bounded host route.'
}
out=p/'root_cumulative_source_repair_review.json';out.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'bytes':out.stat().st_size,'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'statement_headers':31,'patch_hunks':4,'native':0}))
