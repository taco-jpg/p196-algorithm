function backwardFirstInlet(result){
 if(result.status!=="COMPLETE")throw Error("complete saved result required");
 const terminal=new Set(result.nodes.filter(n=>n.phase===69).map(n=>n.id)),live=new Set(terminal);
 for(let i=result.edges.length-1;i>=0;i--){const e=result.edges[i];if(e.target_id!==null&&live.has(e.target_id))live.add(e.source_id);}
 const rows=result.root_summaries.map(r=>{const first=result.edges.filter(e=>e.phase===53&&e.source_id===r.root);if(first.length!==2||first[0].eta!==0||first[1].eta!==1)throw Error("both inlet bindings");
 const surviving=first.filter(e=>e.target_id!==null&&live.has(e.target_id)).map(e=>e.eta);
 if((surviving.length>0)!==(r.status==="SURVIVES_THROUGH69"))throw Error("saved root classification mismatch");
 return{root:r.root,prefix:r.prefix,first_edges:first.map(e=>({edge_id:e.id,eta:e.eta,target_id:e.target_id,has_suffix_to69:e.target_id!==null&&live.has(e.target_id)})),surviving_first_inlets:surviving};});
 return{schema:"p196-saved97-backward-first-inlet-projection-v1",status:"SAVED_GRAPH_PROJECTION_NOT_A_NEW_PHYSICAL_QUERY",root_count:rows.length,co_reachable_node_ids:[...live].sort((a,b)=>a-b),rows,qualification:"A combinatorial property of the already retained complete graph. New conditional first-inlet exclusions need a corresponding Lean certificate; no first-inlet constraint may be assumed in the depth6 query without that proof.",physical_evaluations:0,original_queries:0,native_calls:0};
}