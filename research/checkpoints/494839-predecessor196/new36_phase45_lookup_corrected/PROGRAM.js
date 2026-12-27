function classifyPhase45Membership(input) {
 const started=Date.now();
 if(input.schema!=="p196-new36-phase45-earlier-one-membership-input-v1"||input.phase!==45||input.depth!==7)throw Error("scope");
 if(input.query_rows.length!==93||input.query_count!==93||input.provider_rows.length!==135||input.provider_count!==135)throw Error("counts");
 if(input.limits.wall_ms!==10000||input.limits.output_utf8_bytes!==131072)throw Error("limits");
 for(const row of [...input.query_rows,...input.provider_rows])if(row.length!==7||row.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("Nat row");
 const records=[];
 for(let query_index=0;query_index<input.query_rows.length;query_index++){
  if(Date.now()-started>input.limits.wall_ms)throw Error("wall limit");
  const row=input.query_rows[query_index],provider_indices=[];
  for(let provider_index=0;provider_index<input.provider_rows.length;provider_index++){
   const other=input.provider_rows[provider_index];
   if(row.every((x,i)=>x===other[i]))provider_indices.push(provider_index);
  }
  records.push({query_index,row,provider_indices,covered:provider_indices.length>0});
 }
 const covered=records.filter(x=>x.covered),missing=records.filter(x=>!x.covered);
 const result={schema:"p196-new36-phase45-earlier-one-membership-result-v1",status:"COMPLETE",phase:45,depth:7,query_count:93,provider_count:135,covered:covered.length,missing:missing.length,records,covered_rows:covered.map(x=>x.row),missing_rows:missing.map(x=>x.row),elapsed_ms:Date.now()-started,transition_calls:0,guard_calls:0,native_calls:0};
 if(JSON.stringify(result).length>input.limits.output_utf8_bytes)throw Error("output limit");
 if(Date.now()-started>input.limits.wall_ms)throw Error("final wall limit");
 return result;
}
