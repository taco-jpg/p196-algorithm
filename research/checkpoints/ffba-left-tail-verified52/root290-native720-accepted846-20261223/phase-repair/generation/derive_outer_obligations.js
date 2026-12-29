function deriveHighThreeOuterObligations(state,plan,endpointRows){
 const queries=state.completedQueries.filter(q=>q.kind==="outer");
 if(queries.length!==2||queries[0].port!==0||queries[1].port!==1)throw Error("Complete ordered two-root boundary required");
 const roots=[],necessaryWords={};
 for(const query of queries){
  const allowed=plan.fixed_rows[query.port===0?"low":"high"];
  const allowedKeys=new Set(allowed.map(w=>w.join(",")));
  const rows=Array.from(endpointRows(state.nodes,query.root));
  if(rows.length!==query.row_count)throw Error("Stored row-count projection");
  let allowedOccurrences=0;
  rows.forEach((row,index)=>{
   if(row[0].length!==8)throw Error("Outer word length");
   const key=row[0].join(",");
   if(allowedKeys.has(key)){allowedOccurrences++;return;}
   if(!necessaryWords[key])necessaryWords[key]={word:row[0],supports:[]};
   necessaryWords[key].supports.push({port:query.port,root:query.root,occurrence:index,source_endpoint:row[1],image_endpoint:row[2]});
  });
  roots.push({query,rows,allowed_occurrences:allowedOccurrences,rejected_candidate_occurrences:rows.length-allowedOccurrences,
   unique_words:new Set(rows.map(row=>row[0].join(","))).size});
 }
 return {schema:"p196-high-three-outer-obligations/v1",namespace:state.namespace,roots,necessary_words:necessaryWords,
  necessary_word_count:Object.keys(necessaryWords).length,qualification:"Exact traversal of only the two newly constructed proof roots; full endpoint order and multiplicity preserved."};
}
