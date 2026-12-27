function classifyFresh84Phase45Membership(input) {
 const started=Date.now();
 if(input.schema!=="p196-fresh84-phase45-provider-membership-input-v1"||input.phase!==45||input.depth!==7)throw Error("scope");
 if(!Array.isArray(input.query_rows)||input.query_rows.length!==84||input.query_count!==84||!Array.isArray(input.query_bindings)||input.query_bindings.length!==84)throw Error("query counts");
 if(!Array.isArray(input.provider_groups)||input.provider_groups.length!==2)throw Error("provider groups");
 const expectedGroups=[["earlier_one45",135],["pending_third45",93]];
 for(let g=0;g<2;g++){const group=input.provider_groups[g];if(group.group_id!==expectedGroups[g][0]||group.count!==expectedGroups[g][1]||!Array.isArray(group.rows)||group.rows.length!==group.count)throw Error("provider counts");}
 for(let q=0;q<84;q++)if(input.query_bindings[q].query_index!==q||input.query_bindings[q].literal_row_index!==q)throw Error("query identity");
 if(input.limits.wall_ms!==10000||input.limits.output_utf8_bytes!==262144||input.limits.max_row_pairs!==19152)throw Error("limits");
 for(const row of [...input.query_rows,...input.provider_groups.flatMap(g=>g.rows)])if(!Array.isArray(row)||row.length!==7||row.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("Nat row");
 const records=[];let row_pairs=0;
 for(let query_index=0;query_index<input.query_rows.length;query_index++){
  if(Date.now()-started>input.limits.wall_ms)throw Error("wall limit");
  const row=input.query_rows[query_index],matches=[];
  for(let provider_group_index=0;provider_group_index<input.provider_groups.length;provider_group_index++){
   const group=input.provider_groups[provider_group_index];
   for(let provider_index=0;provider_index<group.rows.length;provider_index++){
    if(++row_pairs>input.limits.max_row_pairs)throw Error("row pair limit");
    const other=group.rows[provider_index];
    if(row.every((x,i)=>x===other[i]))matches.push({provider_group_index,provider_group:group.group_id,provider_index});
   }
  }
  records.push({query_index,row,query_identity:input.query_bindings[query_index],matches,covered:matches.length>0});
 }
 const covered=records.filter(x=>x.covered),missing=records.filter(x=>!x.covered);
 if(row_pairs!==19152)throw Error("complete row pair count");
 const groups=input.provider_groups.map((g,index)=>({provider_group_index:index,provider_group:g.group_id,provider_count:g.count,matched_queries:records.filter(r=>r.matches.some(m=>m.provider_group_index===index)).length,matched_indices:records.reduce((n,r)=>n+r.matches.filter(m=>m.provider_group_index===index).length,0)}));
 const result={schema:"p196-fresh84-phase45-provider-membership-result-v1",status:"COMPLETE",phase:45,depth:7,query_count:84,provider_groups:groups,row_pairs,covered:covered.length,missing:missing.length,records,covered_query_indices:covered.map(x=>x.query_index),missing_query_indices:missing.map(x=>x.query_index),source_provenance:input.provenance,elapsed_ms:Date.now()-started,transition_calls:0,guard_calls:0,native_calls:0,qualification:"Exact literal equality only; provider theorem prerequisites and native qualifications remain separate."};
 if(JSON.stringify(result).length>input.limits.output_utf8_bytes)throw Error("output limit");
 if(Date.now()-started>input.limits.wall_ms)throw Error("final wall limit");
 return result;
}
