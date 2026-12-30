function compareFresh36ProviderMembership(input) {
 const started=Date.now();
 if(input.schema!=="p196-fresh36-three-provider-membership-input-v1"||input.phase!==36||input.depth!==10)throw Error("scope");
 const expected=[["earlier_one36",1632],["residual_six_root36",42],["pending_third36",36]];
 if(input.query_rows.length!==55||input.query_count!==55||input.provider_groups.length!==3||input.provider_count!==1710)throw Error("counts");
 if(input.limits.wall_ms!==10000||input.limits.output_utf8_bytes!==1048576||
    input.limits.row_equalities!==94050||input.limits.coordinate_tests_max!==940500)throw Error("limits");
 if(input.query_contexts.length!==55)throw Error("query context count");
 for(let g=0;g<3;g++){
  const group=input.provider_groups[g];
  if(group.id!==expected[g][0]||group.expected_count!==expected[g][1]||group.rows.length!==expected[g][1])throw Error("provider group");
 }
 for(const row of [...input.query_rows,...input.provider_groups.flatMap(g=>g.rows)])
  if(row.length!==10||row.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("Nat row");
 for(let i=0;i<55;i++){
  const c=input.query_contexts[i];
  if(c.query_index!==i||!Number.isInteger(c.original_node_id)||c.original_node_id<0||
     JSON.stringify(c.row)!==JSON.stringify(input.query_rows[i])||
     !Array.isArray(c.context_ids)||c.context_ids.length<1||c.context_ids.length>2||
     c.context_ids.some(x=>x!==0&&x!==1)||new Set(c.context_ids).size!==c.context_ids.length)throw Error("query context");
 }
 const records=[],group_totals=expected.map(([id,count])=>({id,provider_count:count,matched_queries:0,matching_pairs:0}));
 let row_equalities=0;
 for(let query_index=0;query_index<input.query_rows.length;query_index++){
  if(Date.now()-started>input.limits.wall_ms)throw Error("wall limit");
  const row=input.query_rows[query_index],groups=[];
  for(let group_index=0;group_index<input.provider_groups.length;group_index++){
   const group=input.provider_groups[group_index],provider_indices=[];
   for(let provider_index=0;provider_index<group.rows.length;provider_index++){
    row_equalities++;
    if(row_equalities>input.limits.row_equalities)throw Error("comparison limit");
    const other=group.rows[provider_index];
    if(row.every((x,i)=>x===other[i]))provider_indices.push(provider_index);
   }
   const matched=provider_indices.length>0;
   if(matched)group_totals[group_index].matched_queries++;
   group_totals[group_index].matching_pairs+=provider_indices.length;
   groups.push({group_index,group_id:group.id,provider_indices,matched});
  }
  const context=input.query_contexts[query_index];
  records.push({query_index,row,original_node_id:context.original_node_id,context_ids:context.context_ids,
    groups,any_literal_match:groups.some(g=>g.matched)});
 }
 if(row_equalities!==94050)throw Error("incomplete comparison");
 const matched=records.filter(x=>x.any_literal_match),missing=records.filter(x=>!x.any_literal_match);
 const result={schema:"p196-fresh36-three-provider-membership-result-v1",status:"COMPLETE",phase:36,depth:10,
  query_count:55,provider_count:1710,provider_group_count:3,row_equalities,group_totals,
  matched_queries:matched.length,unmatched_queries:missing.length,records,
  matched_rows:matched.map(x=>x.row),unmatched_rows:missing.map(x=>x.row),
  elapsed_ms:Date.now()-started,transition_calls:0,guard_calls:0,native_calls:0,
  feasibility_classifications:0,actual_exclusions_claimed:0};
 if(JSON.stringify(result).length>input.limits.output_utf8_bytes)throw Error("output limit");
 if(Date.now()-started>input.limits.wall_ms)throw Error("final wall limit");
 return result;
}
