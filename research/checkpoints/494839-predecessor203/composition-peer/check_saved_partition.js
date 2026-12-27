function checkFresh43SavedPartition(own,called,result){
 const checks=[],ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,...detail});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const literal=d=>{ck("numeric list syntax "+d.qualified_name,/^[0-9,\s\[\]]+$/.test(d.body));return JSON.parse(d.body);};
 ck("original complete fixed84",result.status==="COMPLETE"&&result.query_count===84&&result.records.length===84);
 ck("phase45 depth7",result.phase===45&&result.depth===7);
 ck("saved operation counters",result.transition_calls===0&&result.guard_calls===0&&result.native_calls===0);
 ck("two exact saved provider labels",eq(result.provider_groups.map(p=>[p.provider_group,p.provider_count]),[["earlier_one45",135],["pending_third45",93]]));
 const projected={earlierMatched45:[],pendingMatched45:[],unmatched45:[]},identityRows=[];
 for(const [i,r] of result.records.entries()){
  ck("query ordinal "+i,r.query_index===i&&r.query_identity.query_index===i&&r.query_identity.literal_row_index===i);
  ck("seven-entry saved row "+i,r.row.length===7&&r.row.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
  ck("saved coverage marker "+i,r.covered===(r.matches.length>0));
  for(const [j,m] of r.matches.entries()){
   const g=result.provider_groups[m.provider_group_index];
   ck("saved label and provider index "+i+":"+j,!!g&&g.provider_group===m.provider_group&&Number.isInteger(m.provider_index)&&m.provider_index>=0&&m.provider_index<g.provider_count);
  }
  const id=r.query_identity,cs=id.source_context_identities;
  ck("saved context root identity "+i,eq(cs.map(x=>x.root_id),id.source_root_ids));
  ck("saved original55 identity "+i,eq(cs.map(x=>x.original55_query_index),id.original55_query_ids));
  ck("saved original575116 identity "+i,eq(cs.map(x=>x.original575116_node_id),id.original575116_node_ids));
  ck("saved phase27 context union "+i,eq([...new Set(cs.flatMap(x=>x.original_phase27_context_ids))].sort((a,b)=>a-b),[...id.original_phase27_context_ids].sort((a,b)=>a-b)));
  if(r.matches.some(m=>m.provider_group==="earlier_one45"))projected.earlierMatched45.push(r.row);
  if(r.matches.some(m=>m.provider_group==="pending_third45"))projected.pendingMatched45.push(r.row);
  if(!r.covered)projected.unmatched45.push(r.row);
  identityRows.push({query_index:i,row:r.row,query_identity:r.query_identity,saved_matches:r.matches,covered:r.covered});
 }
 for(const n of Object.keys(projected))ck("exact saved-field literal projection "+n,eq(literal(own.find(d=>d.name===n)),projected[n]),{rows:projected[n].length});
 ck("13/28/43 exact lengths",eq(Object.values(projected).map(a=>a.length),[13,28,43]));
 ck("source rows45 equals original query stream",eq(literal(called.find(d=>d.name==="rows45")),result.records.map(r=>r.row)));
 ck("covered query indices preserved",eq(result.records.filter(r=>r.covered).map(r=>r.query_index),result.covered_query_indices));
 ck("missing query indices preserved",eq(result.records.filter(r=>!r.covered).map(r=>r.query_index),result.missing_query_indices));
 ck("41 covered and43 missing",result.covered===41&&result.missing===43);
 const total=result.records.reduce((n,r)=>n+r.query_identity.source_context_identities.length,0);
 const missing=result.records.filter(r=>!r.covered).reduce((n,r)=>n+r.query_identity.source_context_identities.length,0);
 ck("220 total context incidences",total===220);
 ck("102 unmatched context incidences",missing===102);
 return{schema:"p196-fresh43-saved-partition-independent-comparison-v1",status:"PASS_SAVED_FIELDS_ONLY",counts:{queries:84,earlier:13,pending:28,unmatched:43,total_context_incidences:total,unmatched_context_incidences:missing,checks:checks.length},checks,projected_literals:projected,identityRows,operations:{new_provider_equality_comparisons:0,transition_evaluations:0,guard_evaluations:0,native_invocations:0}};
}
