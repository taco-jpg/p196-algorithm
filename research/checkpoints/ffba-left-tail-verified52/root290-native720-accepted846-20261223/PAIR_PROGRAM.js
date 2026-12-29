async function refineSavedClosingChunk(tools,store,load,H,J,U,put){
 const cur=load("PairPass:current"),plan=load("PairPass:plan"),census=load("Root19:closingCurrent");
 if(!cur||cur.completed_chunks>=census.chunks.length)throw Error("Pair pass cursor");
 const cm=census.chunks[cur.completed_chunks],key="PairPass:sourceChunk"+(cur.completed_chunks+1);
 if(!load(key+"Readback")){const text=U(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:cm.git_blob})).content;const id=H.id(text);if(id.git_blob!==cm.git_blob||id.sha256!==cm.sha256||id.bytes!==cm.bytes)throw Error("Saved census chunk identity");store(key,JSON.parse(text));store(key+"Blob",id);store(key+"Readback",true);}
 const chunk=load(key),inputs=load("R17:closingInputs"),q1=load("R17:q1Compact").queries;
 if(!chunk||chunk.query_start!==cur.completed||chunk.query_end!==cm.query_end||chunk.queries.length!==cm.query_end-cm.query_start)throw Error("Saved chunk position");
 const expected=plan.program_ranges.findLast(x=>chunk.query_start>=x.start);
 if(chunk.program.git_blob!==expected.program||chunk.plan.git_blob!==expected.plan)throw Error("Historical census program");
 for(const [k,sha]of [["R16:pairAdapter","51d6ce96933403771d3dca088c46670e01812367"],["R16:pairFactory","e7447eb740c85e57f42b4b9b7ee9a41f7b8d81d7"],["R17:checker","b272a41cf15e1ef4c6490f697f9558af5a630087"]])if(load(k+"Blob").git_blob!==sha||!load(k+"Readback"))throw Error("Arithmetic code identity");
 const checker=new Function("return ("+load("R17:checkerText")+")")();
 const arithmetic=new Function("return ("+load("R16:pairFactoryText")+")")()(checker);
 const adapter=new Function("return ("+load("R16:pairAdapterText")+")")()(arithmetic,load("R16:pairFactoryBlob").git_blob);
 let pending=load("PairPass:pending");
 if(pending&&pending.source_chunk.git_blob!==cm.git_blob)throw Error("Different pending chunk");
 if(!pending)pending={schema:"p196-saved-origin-pair-refinement-chunk/v1",source_chunk:{bytes:cm.bytes,sha256:cm.sha256,git_blob:cm.git_blob},query_start:cm.query_start,query_end:cm.query_end,plan:load("PairPass:planBlob"),program:load("PairPass:programBlob"),records:[]};
 try{
  for(let j=pending.records.length;j<chunk.queries.length;j++){
   const q=chunk.queries[j],i=cm.query_start+j,Y=inputs.inputs[i],pairs=inputs.endpoint_pairs_by_input[i],origins=inputs.origins_by_input[i];
   if(q.index!==i||J(q.Y)!==J(Y)||Y.length!==10||!pairs?.length||!origins?.length)throw Error("Original input association "+i);
   const resolved=[];for(const g of origins)for(const ei of g.endpoint_indices){const source=q1[g.q1_query];if(source?.index!==g.q1_query||!source.kept_endpoints[ei])throw Error("Original Q1 occurrence");const row=source.kept_endpoints[ei];if(J(row[0])!==J(Y)||!pairs.some(p=>p[0]===row[1]&&p[1]===row[2]))throw Error("Original pair mismatch");resolved.push({q1_query:g.q1_query,endpoint_index:ei,row,provenance:{git_blob:plan.q1.git_blob,field:"kept_endpoints",index:ei}});}
   const family=plan.certified_prefix_covers.find(f=>f.prefix.every((x,j)=>Y[j]===x));
   let result,method,certificate=null;
   if(family){
    if(q.long_terminal_rows.length!==0||q.long_possible_rows.length!==0)throw Error("Saved finite data contradicts accepted empty cover");
    certificate=family;method="ACCEPTED_ARBITRARY_SUFFIX_EMPTY_COVER";
    const pairDecisions=pairs.map(p=>({originalPair:p,originalOriginPositions:resolved.flatMap((r,k)=>r.row[1]===p[0]&&r.row[2]===p[1]?[k]:[]),compatibleCoverIndices:[],incompatibleCoverIndices:[],status:"rejected_under_supplied_complete_cover"}));
    let position=0;const originDecisions=[];for(let g=0;g<origins.length;g++)for(let e=0;e<origins[g].endpoint_indices.length;e++){const r=resolved[position];const pi=pairs.findIndex(p=>p[0]===r.row[1]&&p[1]===r.row[2]);originDecisions.push({position,reference:{q1_query:r.q1_query,endpoint_index:r.endpoint_index,origin_group:g,original_position:e},pairDecisionIndex:pi,status:"rejected_under_supplied_complete_cover"});position++;}
    result={pairDecisions,originDecisions,closingRowInspections:[],status:"rejected_under_supplied_complete_cover"};
   }else{
    method="ACCEPTED846_PREDICATE_ON_COMPUTATIONAL_COMPLETE_COVER";
    if(!Array.isArray(q.long_roots)||q.long_roots.length!==2||!Array.isArray(q.long_terminal_rows)||!Array.isArray(q.long_possible_rows))throw Error("Incomplete computed cover");
    const parameters=[[0,1,0,0,3],[0,1,0,1,4]];
    for(let r=0;r<2;r++){const id=q.long_roots[r],n=chunk.nodes[id-chunk.node_start];if(!n||J(n.slice(0,7))!==J([Y,[],...parameters[r]]))throw Error("Saved root parameter binding");}
    const terminalSet=new Set(q.long_terminal_rows.map(r=>J(r)));
    if(q.long_possible_rows.some(r=>!terminalSet.has(J(r))||![4,8,9].includes(r[0][0])))throw Error("Saved necessary rows");
    const packet={schema:"p196-original-q1-closing-endpoint-input/v1",input:{input_index:i,Y,endpoint_pairs:pairs,origins,provenance:{git_blob:plan.inputs.git_blob}},resolved_origins:resolved,cover:{schema:"p196-saved-ten-cell-terminal-cover/v1",input_index:i,target:Y,scope:"ClosingTerminalRows_with_ClosingLongRowPossible",complete:true,artifact:cm.git_blob,query_index:i,roots:q.long_roots.map((id,r)=>({root_id:id,seed:[],parameters:parameters[r],complete:true})),checker:{git_blob:"b272a41cf15e1ef4c6490f697f9558af5a630087",state:1,endpoint:"row.sourcePort"},entries:q.long_possible_rows.map((row,r)=>({row,origin_refs:[{git_blob:cm.git_blob,query_index:i,row_index:r,provenance:{field:"long_possible_rows",local_query:j}}],provenance:{field:"long_possible_rows",index:r}})),provenance:{status:"COMPUTATIONAL_COMPLETE_TWO_ROOT_COVER",source_program:chunk.program}}};
    result=adapter.refineSavedInput(packet);
   }
   pending.records.push({index:i,Y,method,certificate,source_query:{git_blob:cm.git_blob,index:i,local_index:j,field:"long_possible_rows"},original_endpoint_pairs:pairs,original_origins:origins,baseline_ten_nonempty:q.long_possible_rows.length>0,closing_row_inspections:result.closingRowInspections.map(x=>[x.image,x.inlet,x.imagePort,x.initialPad,x.pad,x.sum,x.requiresOriginalZero,x.requiresOriginalOne]),pair_decisions:result.pairDecisions,origin_decisions:result.originDecisions,status:result.status});
  }
 }catch(e){store("PairPass:pending",pending);throw e;}
 store("PairPass:pending",pending);
 const outKey="PairPass:chunk"+(cur.completed_chunks+1);await put(outKey,JSON.stringify(pending)+"\n",true,tools,store,load,H,J,U);
 const rows=pending.records,stats={inputs:rows.length,certified_prefix_inputs:rows.filter(r=>!!r.certificate).length,baseline_nonempty_inputs:rows.filter(r=>r.baseline_ten_nonempty).length,retained_inputs:rows.filter(r=>r.status==="retained").length,newly_rejected_nonempty_inputs:rows.filter(r=>r.baseline_ten_nonempty&&r.status!=="retained").length,original_pairs:rows.reduce((s,r)=>s+r.pair_decisions.length,0),retained_pairs:rows.reduce((s,r)=>s+r.pair_decisions.filter(p=>p.status==="retained").length,0),newly_rejected_pairs:rows.reduce((s,r)=>s+(r.baseline_ten_nonempty?r.pair_decisions.filter(p=>p.status!=="retained").length:0),0),origin_occurrences:rows.reduce((s,r)=>s+r.origin_decisions.length,0),retained_origin_occurrences:rows.reduce((s,r)=>s+r.origin_decisions.filter(p=>p.status==="retained").length,0),closing_rows_inspected:rows.reduce((s,r)=>s+r.closing_row_inspections.length,0)};
 const totals={...cur.totals};for(const [k,v]of Object.entries(stats))totals[k]=(totals[k]||0)+v;
 const next={...cur,completed:cm.query_end,completed_chunks:cur.completed_chunks+1,chunks:[...cur.chunks,{key:outKey,...load(outKey+"Blob"),source:pending.source_chunk,query_start:cm.query_start,query_end:cm.query_end,stats}],totals};
 await put("PairPass:current",next,false,tools,store,load,H,J,U);store("PairPass:pending",null);store(key,null);store(key+"Text",null);store(outKey,null);store(outKey+"Text",null);
 return{completed:next.completed,completed_chunks:next.completed_chunks,stats,totals,chunk:load(outKey+"Blob"),current:load("PairPass:currentBlob")};
}