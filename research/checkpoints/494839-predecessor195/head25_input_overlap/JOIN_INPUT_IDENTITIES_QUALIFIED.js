function joinFrozenInputRootIdentities(inputReader,freeReader,originalInput,freeInput,target){
const aNeedle="unique_projected_request_keys:allKeys.size";
const bNeedle="unique_syntactic_provider_keys:keys.size";
if(inputReader.split(aNeedle).length!==2||freeReader.split(bNeedle).length!==2)throw Error("exact reader boundary");
const a=eval("("+inputReader.replace(aNeedle,aNeedle+",syntactic_keys:[...allKeys].sort()")+")")(originalInput,target);
const b=eval("("+freeReader.replace(bNeedle,bNeedle+",syntactic_keys:[...keys].sort()")+")")(freeInput,target);
const A=new Set(a.syntactic_keys),B=new Set(b.syntactic_keys),union=[...new Set([...A,...B])].sort();
const shared=[...A].filter(x=>B.has(x)).sort(),phase25One=union.filter(x=>x.startsWith("1/25/"));
const historical_count_equality = union.length === 4238;
return{schema:"p196-frozen4238-request-identity-input-union-v1",status:"EXACT_SAVED_INPUT_FIELDS_ONLY",inputs:[a.original_input,b.original_input],identity_fields:["saved_provider_arity","saved_phase","saved_old_index","first_arity_saved_extras","saved_forced_code_or_unforced"],first_input_unique:A.size,second_input_unique:B.size,shared_keys:shared.length,union_count:union.length,historical_count_equality,phase25_one_keys:phase25One,sorted_identity_keys:union,target,qualification:"Keys serialize saved fields and labels only. The observed field-tuple count is not identified with the historical request constructor and establishes no internal traversal/classification result. A deeper state with the same prefix is not a one-depth request.",actions:{old_attempt_reads:0,old_result_reads:0,old_retries:0,predicate_evaluations:0,transition_evaluations:0,new_continuation_invocations:0}};
}