"""Serialize completed independent review findings; no proof execution."""
from pathlib import Path
import hashlib,json,tarfile
R=Path(__file__).resolve().parent
def fp(p):
    b=Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
data=json.loads((R/'INDEPENDENT_DATA_CHECKS.json').read_text())
assert data['check_count']==131 and data['failed']==[]
inputs=json.loads((R/'REVIEW_INPUTS.json').read_text())
main={
 'schema':1,'status':'PASS_GENUINE_INDEPENDENT_LOCAL_FUTURE25_FUTURE26_COMPONENT_REVIEW',
 'author':'/root','reviewer':'/root/uniform_gluing','reviewer_authored_current_components':False,
 'component_publications':inputs['components'],
 'coverage':{'complete_current_sources':2,'complete_literal_audits':2,'failed_sources_and_diagnostics':2,'public_theorems':3,'recorded_successful_native_stages':6,'recorded_failed_compiles':2,'independent_data_checks':131,'failed_checks':0},
 'mathematical_findings':{
  'Future25':{
   'statement':'The exact admissibility, width L >= 26, growth/nongrowth, small future-output and q20..25 = (12,10,17,1,9,9) hypotheses force carry q (L-25) = carry q (L-26) = 1.',
   'same_history':'B is nextColumns q L; C is nextColumns B (L+1). The third output uses that same C and hsmall.',
   'key_join':'A zero reflected cut at L-25 forces B21..25 = (4,9,9,10,18), low C25 = 0 and C25 in {17,18}. The same third output at 25 then exceeds 9. The q25 = 9 recurrence forces the next reflected cut to 1.',
   'width':'All row accesses use the stated 26 <= L; no additional width or independent witness is assumed.'},
  'Future26':{
   'statement':'The same exact sequence hypotheses with L >= 27 force q26 in {9,14,15,16}. These are necessary alternatives, without a realizability claim.',
   'same_history':'The imported Future25 call retains the same q,L,hq,hB,hg,hB0,hC0,hsmall and all six sequence equalities.',
   'key_join':'Those cuts give B24=11, B25=9, B26=q26%10, low B26=1 and low C25=low C26=0. Reflected B/C recurrences at 26 turn the same third-output bounds at 25 and 26 into the scalar filter premises.',
   'filter':'The public scalar theorem covers q=9..18 and both carry bits. The actual q26 lower bound is derived from the forced reflected cut and the adjacent carry bit.'},
  'conclusion':'No mathematical, same-witness, type or indexing defect identified in the complete current source reading.'},
 'failure_history':{
  'Future25':'Exactly one rw [cl25, Nat.add_zero] at he changed to simp only [cl25, Nat.add_zero] at he.',
  'Future26':'Exactly the local c25 simpa line changed to explicit numeric-zero normalization followed by Nat.zero_add simplification.',
  'inverse':'Complete whole-source forward and inverse substitutions pass. Public statement strings and both audits remain byte-identical.',
  'sorryAx':'Present only in preserved failed elaboration output; neither failed compile is accepted as proof evidence.'},
 'saved_native_evidence':{
  'Future25_seconds':[2.597976524999467,1.3758037679999688,0.26648659100101213],
  'Future26_seconds':[8.760614036000334,2.6796643969992147,0.367803257999185],
  'all_success_codes':0,'official_replay_logs':'Both complete logs are empty.',
  'compile_audit_logs':'Complete contents consist only of the expected theorem axiom reports.',
  'axioms':['propext','Quot.sound'],
  'limits':{'cpus':1,'memory_bytes':8589934592,'stack_bytes':67108864,'cpu_seconds_per_process':60,'wall_seconds_per_process':60},
  'selected_dependencies':'Compiler, checker and Foundation whole-file hashes were independently matched. Each saved stage retains the same exact component object. Both gzip carriers recover those complete raw objects.',
  'full_runtime_inventory_asserted':False},
 'qualifications':[
  'These are checked conditional components, not compiled full original196 endpoints or global accepted-pool admissions.',
  'Complete local sources, audits, failed history, logs, raw objects and gzip carriers are retained under inputs/.',
  'Root supplied immutable publication/readback identities. Local whole bytes and hashes were independently verified; no remote component re-fetch was performed.',
  'README and RESULT publication-pending clauses are immutable prepublication history, superseded by the separately supplied immutable locators.',
  'The full 5,145-entry remote runtime inventory is not asserted by these local component records. The six-target native gate retains its separate complete inventory guard.',
  'The reviewer ran no Lean, native driver, old scalar suite, project helper, original verifier, compact decoder, provider acquisition or ref action.'
 ],
 'data_checker':fp(R/'INDEPENDENT_DATA_CHECKER.py'),'data_report':fp(R/'INDEPENDENT_DATA_CHECKS.json'),
 'exact_types_and_inverses':'INDEPENDENT_DATA_CHECKS.json contains complete_public_and_literal_types and exact_failed_source_inverses.',
 'data_invocation':'python3 INDEPENDENT_DATA_CHECKER.py REVIEW_DIRECTORY REPORT_JSON',
 'native_executions_by_reviewer':0,'accepted_global_pool_change':0,'full_original196_endpoint_admitted':False,'P196':'UNDECIDED'
}
(R/'INDEPENDENT_COMPONENT_REVIEW.json').write_text(json.dumps(main,indent=2,ensure_ascii=False)+'\n')
rows=[{'path':p.relative_to(R).as_posix(),**fp(p)} for p in sorted(R.rglob('*')) if p.is_file() and p.name!='LOCAL_REVIEW_READBACK.json']
readback={'schema':1,'status':'COMPLETE_LOCAL_WHOLE_BODY_RECOVERY','review':fp(R/'INDEPENDENT_COMPONENT_REVIEW.json'),'files':rows,'file_count':len(rows),'bytes':sum(x['bytes'] for x in rows),'github_publication_of_this_review':None,'native_executions':0,'global_pool_change':0}
(R/'LOCAL_REVIEW_READBACK.json').write_text(json.dumps(readback,indent=2)+'\n')
archive=R.with_suffix('.tar.gz')
with tarfile.open(archive,'w:gz') as t:t.add(R,arcname=R.name)
receipt={'root':str(R),'main':fp(R/'INDEPENDENT_COMPONENT_REVIEW.json'),'readback':fp(R/'LOCAL_REVIEW_READBACK.json'),'archive':str(archive),'archive_binding':fp(archive),'files_before_readback':len(rows),'checks':131,'failures':0}
(R.parent/(R.name+'_RECEIPT.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
