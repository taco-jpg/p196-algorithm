function inspectFrozenInputRoots(recovered, target) {
  const chunks=recovered.chunks, size=recovered.chunk_size, length=recovered.raw.bytes;
  const char=i=>i<length?chunks[Math.floor(i/size)].charAt(i%size):"";
  function slice(a,b){const first=Math.floor(a/size),last=Math.floor((b-1)/size);if(first===last)return chunks[first].slice(a%size,(b-1)%size+1);let s=chunks[first].slice(a%size);for(let i=first+1;i<last;i++)s+=chunks[i];return s+chunks[last].slice(0,(b-1)%size+1);}
  const white=c=>c===" "||c==="\n"||c==="\r"||c==="\t";
  let pos=0;const ws=()=>{while(pos<length&&white(char(pos)))pos++;};
  ws();if(char(pos++)!=="[")throw Error("original top-level array");
  const counts={},byPhase={},phase25One=[],phase25PrefixMatches=[],phase25Labels={},allKeys=new Set();
  let records=0,priorLine=0,one36=0,previousEnd=0;
  ws();
  while(char(pos)!=="]"){
    if(records&&char(pos++)!==",")throw Error("array delimiter");
    ws();const start=pos;if(char(pos)!=="{")throw Error("record object");
    let depth=0,quote=false,escape=false;
    do{const c=char(pos++);if(!c)throw Error("truncated record");if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;}else if(c==='"')quote=true;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]")depth--;if(depth<0||pos-start>1048576)throw Error("record boundary");}while(depth||quote);
    const raw=slice(start,pos),r=JSON.parse(raw),s=r.state;
    if(!s||!Number.isSafeInteger(s.phase)||!Array.isArray(s.prefix)||!Number.isSafeInteger(r.original_line)||r.original_line<=priorLine)throw Error("record schema/order");
    priorLine=r.original_line;
    if(!Number.isSafeInteger(s.retained_depth)||s.full_depth!==s.prefix.length||s.full_depth!==s.retained_depth+3)throw Error("saved depth schema");
    if(!/^(ONE|TWO|THIRD)(?:_FORCED)?_NEGATIVE$/.test(r.label))throw Error("provider label");
    counts[r.label]=(counts[r.label]||0)+1;byPhase[s.phase]=(byPhase[s.phase]||0)+1;
    const n=r.label.startsWith("ONE")?1:r.label.startsWith("TWO")?2:3;
    const projected=s.prefix.slice(0,s.retained_depth+n);
    const key=n+"/"+s.phase+"/"+s.old_index+"/"+s.extras.slice(0,n).join(",")+"/"+(s.kind==="forced"?"F"+s.remaining_forced_code:"U");
    allKeys.add(key);
    const receipt={original_input_record:records,byte_start:start,byte_end_exclusive:pos,original_external_line:r.original_line,frozen_provider_key:key,projected_prefix:projected,original_record:r};
    if(s.phase===25){
      phase25Labels[r.label]=(phase25Labels[r.label]||0)+1;
      if(n===1){if(projected.length!==12)throw Error("phase25 ONE depth");phase25One.push(receipt);}
      if(target.every((v,i)=>s.prefix[i]===v))phase25PrefixMatches.push(receipt);
    }
    if(s.phase===36&&n===1)one36++;
    records++;previousEnd=pos;ws();
  }
  pos++;ws();if(pos!==length)throw Error("trailing original input");
  if(records!==28479)throw Error("retained total record count");
  return{schema:"p196-frozen4238-input-phase25-one-overlap-v1",status:"EXACT_FROZEN_INPUT_LITERAL_COMPARISON_ONLY",original_input:recovered.raw,target_phase:25,target_prefix:target,target_depth:12,total_original_records:records,provider_label_counts:counts,phase_counts:byPhase,unique_projected_request_keys:allKeys.size,phase25_label_counts:phase25Labels,phase25_one_records:phase25One,phase25_one_unique_keys:[...new Set(phase25One.map(x=>x.frozen_provider_key))],all_label_phase25_same_take12_records:phase25PrefixMatches,exact_one_matches:phase25One.filter(x=>JSON.stringify(x.projected_prefix)===JSON.stringify(target)),retained_one36_count:one36,qualification:"Comparison of immutable original input rows only. No consumed attempt/result, transition, predicate, feasibility classification, extraction retry or native invocation.",actions:{attempt_reads:0,result_reads:0,retries:0,transition_evaluations:0,predicate_evaluations:0,native_invocations:0}};
}