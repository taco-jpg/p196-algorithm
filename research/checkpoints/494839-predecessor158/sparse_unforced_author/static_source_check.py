from pathlib import Path
import json,hashlib,re
ROOT=Path(__file__).resolve().parent
OLD=Path('/workspace/scratch/494839441414/frontier_third_column_preparation/persistent_third_column.js')
old=OLD.read_text();new=(ROOT/'sparse_unforced_third_column.js').read_text()
checks=[]
def check(name,value):
 assert value,name
 checks.append({'name':name,'pass':True})
def pin(t):
 b=t.encode();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def block(s,name):
 start=s.index(' function '+name+'(')
 end=s.index('\n }\n',start)+4
 return s[start:end]
reused=[]
for name in ['loadTwo','low','update']:
 a=block(old,name);b=block(new,name);check('complete_exact_'+name,a==b);reused.append({'name':name,'old_full':a,'new_full':b,'pin':pin(a)})
check('norm_exact',old[old.index(' const norm='):old.index('\n function low')]==new[new.index(' const norm='):new.index('\n function low')])
for name in ['forced','witness','incomingContext','allowedTriples','check']:
 check('no_old_search_'+name,' function '+name+'(' not in new)
for text in ['incoming.preimages','twoBase.records','twoBase.incoming_pairs','thirdBase.incoming_contexts','thirdBase.incoming_preimages','thirdBase.future_decisions','oldForced.get','forcedMemo.get']:
 check('no_root_or_recurrence_dependency_'+text,text not in new)
future=block(new,'future');previous=block(old,'future')
check('future_checks_shorter_negative',future.index('if(lowerDead')<future.index('baseThree.get'))
check('future_checks_prior_third_before_new_entry',future.index('old&&(old.v&bit)')<future.index('enterState()'))
check('future_checks_new_cache_before_new_entry',future.index('r&&(r.v&bit)')<future.index('enterState()'))
check('terminal_only_53','if(t===53){live=true;' in future and 't===22' not in future)
check('two_unknown_carry_branches','for(let eta=0;eta<2;eta++)' in future)
check('same_saved_edge_key','out.get(t).get(2*i+u.h0)' in future)
check('same_successor_recursion','future(t+1,j,u.x,u.y,u.z)' in future)
check('negative_commit_after_branches',future.index('r.v|=bit')>future.index('for(let eta=0;eta<2;eta++)'))
check('old_bits_disjoint','assert(!old||(old.v&bit)===0' in future)
check('pending_removed_only_at_commit',future.index('pending.delete(activeKey)')>future.index('r.v|=bit'))
for text in ['if(!(row.requested&bit))continue','counters.root_triples_completed===4332','scheduled===4332&&preservedNegative===23104',
 'known_dead_before,0)===23104','done+pending.size===counters.entered_future_states',
 'used_in_unforced_recurrence:false','incoming_conditioned_result_unchanged:true','if(e!==STOP)throw e;complete=false']:
 check('exact_scope_or_preservation_'+text,text in new)
check('no_function_auto_invocation',new.rstrip().endswith('}') and new.count('function sparseUnforcedThirdColumn(')==1 and new.count('sparseUnforcedThirdColumn(')==1)
parse=json.loads((ROOT/'PARSE_ONLY.json').read_text());check('parse_only_pass',parse['exit_code']==0 and parse['source_function_invocations']==0)
lean=(ROOT/'SparseUnforcedThirdColumnSupport.lean.txt').read_text()
for text in ['(hw15 : 15≤width)','open ExceptionalPrefix PrefixWindow45 JointChargeSupport',
 'width rows hc b hb 22 (by decide) 12 hw15 p hp','let eta := highCarry (b+22) Q 15']:
 check('lean_exact_actual_scope_'+text,text in lean)
check('one_lean_public_endpoint',len(re.findall(r'^theorem ',lean,re.M))==1)
check('one_lean_print',len(re.findall(r'^#print axioms ',lean,re.M))==1)
comparison={'schema':'P196.sparse-third-static-source-comparison.v1','old_source':pin(old),'new_source':pin(new),
 'complete_reused_functions':reused,'future_replacement':{'old_full':previous,'new_full':future},
 'checks':checks,'check_count':len(checks),'subject_function_invocations':0,'model_or_recurrence_calls':0,'Lean_invocations':0}
(ROOT/'SOURCE_COMPARISON.json').write_text(json.dumps(comparison,indent=2)+'\n')
report={'schema':'P196.sparse-third-author-static-review.v1','status':'SOURCE_ONLY_STATIC_PASS_QUERY_NOT_INVOKED',
 'checks':len(checks),'comparison':pin((ROOT/'SOURCE_COMPARISON.json').read_text()),'program':pin(new),'companion':pin(lean),
 'scope':'Full source and exact recurrence reuse; this is not independent review or execution. Root review is pending.'}
(ROOT/'AUTHOR_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
