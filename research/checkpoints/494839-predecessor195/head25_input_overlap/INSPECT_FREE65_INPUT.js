function inspectFrozenFree65Input(recovered,target){
const counts={},phases={},shorterPhases={},matches=[],phase25Records=[];let pending="",offset=0,lines=0,shorter=0,one25=0;const keys=new Set();
for(const chunk of recovered.raw_chunks){
pending+=chunk;let nl;
while((nl=pending.indexOf("\n"))>=0){
const raw=pending.slice(0,nl),start=offset;pending=pending.slice(nl+1);offset+=nl+1;
if(!raw)throw Error("blank original line");const r=JSON.parse(raw),s=r.state,p=r.provider;lines++;
if(!s||!p||!Number.isSafeInteger(s.phase)||!Array.isArray(s.prefix))throw Error("input schema");
counts[p.kind]=(counts[p.kind]||0)+1;phases[s.phase]=(phases[s.phase]||0)+1;
if(["ONE_NEGATIVE","TWO_NEGATIVE","THIRD_NEGATIVE"].includes(p.kind)){
shorter++;shorterPhases[s.phase]=(shorterPhases[s.phase]||0)+1;
const n=p.kind==="ONE_NEGATIVE"?1:p.kind==="TWO_NEGATIVE"?2:3;
const key=n+"/"+s.phase+"/"+s.old_index+"/"+s.extras.slice(0,n).join(",")+"/U";keys.add(key);
if(s.phase===25){if(n===1)one25++;phase25Records.push({line:lines,byte_start:start,byte_end_exclusive:offset,syntactic_provider_key:key,original_record:r});if(target.every((x,i)=>s.prefix[i]===x))matches.push(phase25Records.at(-1));}
}}
}
if(pending!==""||offset!==recovered.pin.bytes||lines!==9990||shorter!==8618)throw Error("complete original input counts/boundary");
return{schema:"p196-frozen4238-free65-input-phase25-overlap-v1",status:"EXACT_FROZEN_INPUT_LITERAL_COMPARISON_ONLY",original_input:recovered.pin,original_lines:lines,shorter_occurrences:shorter,provider_counts:counts,phase_counts:phases,shorter_phase_counts:shorterPhases,unique_syntactic_provider_keys:keys.size,target_phase:25,target_depth:12,target_prefix:target,phase25_one_count:one25,phase25_records:phase25Records,phase25_same_take12_records:matches,qualification:"The retained FREE65 output-limit failure remains PARTIAL_NOT_ADOPTED. These are immutable inputs to the consumed4238 request, not its attempt or result. No mathematical predicate or transition is evaluated.",actions:{attempt_reads:0,result_reads:0,original_extraction_retries:0,transition_evaluations:0,classifier_calls:0,native_invocations:0}};
}