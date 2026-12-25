"""Freeze existing source bytes and metadata; never import or run an adapter."""
from pathlib import Path
import ast
import hashlib
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
INPUTS=[
 ('python/reachable_cutoff_adapter.py','anchored_reachable_constructor/reachable_cutoff_adapter.py','0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'),
 ('python/inactive_tail_adapter.py','inactive_tail_constructor/inactive_tail_adapter.py','d07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'),
 ('python/incoming_profile_adapter.py','root_profile_quotient_encoder/incoming_profile_adapter.py','0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0'),
 ('python/inactive_profile_adapter.py','inactive_profile_constructor/inactive_profile_adapter.py','b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'),
 ('python/inactive_collector_adapter.py','inactive_profile_constructor/inactive_collector_adapter.py','4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'),
 ('vendor/folded.py','host_recovery_v3/retained/quotient/vendor/folded.py','5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'),
 ('quotient_table.json','root_profile_quotient_encoder/quotient_table.json','5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'),
 ('source_review.json','inactive_profile_constructor/review/independent_collector_source_review.json','312405ded1a18a139a8ff3dbaf415294fbccba0dc5e5a3034eb6b5fe2df505ba'),
 ('profile_verification.json','inactive_tail_concrete_witness/verification.json','b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'),
]

def sha(raw):return hashlib.sha256(raw).hexdigest()
def row(path,raw):
    return {'path':path,'bytes':len(raw),'sha256':sha(raw),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
require_new=HERE/'plan.json'
assert not require_new.exists() and not (HERE/'inputs').exists()
payload=[]
for name,source,expected in INPUTS:
    raw=(ROOT/source).read_bytes();assert sha(raw)==expected,source
    if name.endswith('.py'):ast.parse(raw)
    payload.append((name,raw,source))
script=HERE/'run_new_guard_controls.py';tree=ast.parse(script.read_bytes())
assert any(isinstance(x,ast.If) and ast.unparse(x.test)=="__name__ == '__main__'" for x in tree.body)
negative=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=='rejection_cases')
negative_count=sum(isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id=='case' for x in ast.walk(negative))
assert negative_count==28
files=[]
for name,raw,source in payload:
    p=HERE/'inputs'/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(raw)
    item=row('inputs/'+name,raw);item['copied_from']=source;files.append(item)
plan={
 'schema':'p196-new-profile-collector-controls-source-plan-v1',
 'status':'PREPARED_SOURCE_ONLY_NOT_EXECUTED',
 'script_sha256':sha(script.read_bytes()),'states':[20,21,23,36],
 'files':files,'source_review_git_blob':'0cc0cfd19b53ebd860b215fac83bb0c4e61bf298',
 'narrow_sha256':'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a',
 'collector_sha256':'4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948',
 'profile_acceptance':next(x for x in files if x['path']=='inputs/profile_verification.json'),
 'expected_result_status':'PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS',
 'result_rows':'sizes: {states, narrow_record, collector_record, valuations, inactive_truth_refusals, singleton_aliases, repeat_refusals}',
 'new_preflight_refusal_cases':negative_count,
 'control_scope':[
   'Exact complete new emitted-clause multisets and independent closed-form counts.',
   'Simultaneous supported/all-false valuations at K=20,21,N-1,N where in range; arbitrary witnesses at K=N.',
   'Left/right/diagonal and distinct inactive-coordinate violations for Rc, SuGroup, SuZ and SuY; raw and final unary violations.',
   'All 26 group singleton and four route singleton aliases for every DFA pair; no alias-key allocation.',
   'Boolean/float and missing-ID corruptions, aliased IDs, malformed collector keys, exact predecessor mismatch and repeated application all refuse before mutation.',
 ],
 'fixture_boundary':{
   'synthetic_recording_ID_map_only':True,'actual_candidate_or_query':False,
   'saved_table_sha256':'5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86',
   'old_closure_tail_reachable_emission_calls':0,'old_step_finish_census_calls':0,
   'old_bookkeeping_only':'The existing expected-record functions construct fixture metadata without emitting old clauses.',
   'long_target_fixture':'The original folded.finish source emits extra-letter pairs only with E; use (out,0), out=0..18.',
   'arbitrary_false_collector_propagation_not_assumed':True,
 },
 'limits':{'address_space_bytes':8*1024**3,'CPU_seconds':300,'free_space_reserve_bytes':512*1024**2},
 'execution_prerequisites':['Exact actual ProfileWitness 1/9 report.','Independent frozen control-source review.','Fresh output directory.'],
 'required_review_fields':{'status':'PASS_INACTIVE_PROFILE_COLLECTOR_CONTROL_SOURCE',
   'plan_sha256':'exact current plan bytes','script_sha256':sha(script.read_bytes()),
   'narrow_sha256':'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a',
   'collector_sha256':'4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'},
 'preparation_execution':{'source_copy_and_hash_only':True,'AST_only':True,'controls_executed':0,
   'adapter_imports':0,'clause_emissions':0,'solver_calls':0,'native_queries':0,'Lean_calls':0,'old_controls_repeated':0},
 'freeze_script_sha256':sha(Path(__file__).read_bytes()),
}
require_new.write_text(json.dumps(plan,indent=2,sort_keys=True)+'\n')
receipt={'status':'PASS_SOURCE_FREEZE_NO_CONTROLS_EXECUTED','plan_sha256':sha(require_new.read_bytes()),
         'script_sha256':sha(script.read_bytes()),'input_files':len(files),'negative_cases_authored':negative_count,
         'controls_executed':0,'adapter_imports':0,'clause_emissions':0}
(HERE/'preparation_readback.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,sort_keys=True))
