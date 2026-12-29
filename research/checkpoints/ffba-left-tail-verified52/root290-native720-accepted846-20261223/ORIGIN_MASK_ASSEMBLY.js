async function assemble(tools,store,load,H,J,U,put){
 const cur=load("PairPass:current"),plan=load("PairPass:plan"),input=load("R17:closingInputs"),q1=load("R17:q1Compact"),same=(a,b)=>J(a)===J(b);
 if(cur.completed!==12054||cur.completed_chunks!==48||cur.chunks.length!==48)throw Error("Incomplete pair pass");
 const qmap=new Map(q1.queries.map(q=>[q.index,q])),known=new Set();for(const q of q1.queries)for(let i=0;i<q.kept_endpoints.length;i++)known.add(q.index+":"+i);
 if(known.size!==32633)throw Error("Original origin coverage");
 const decisions=[],seen=new Set(),newlyRejected=[];let expected=0,retained=0;
 for(let base=0;base<cur.chunks.length;base+=4){
  const batch=cur.chunks.slice(base,base+4),rr=await Promise.allSettled(batch.map(c=>tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:c.git_blob})));
  for(let j=0;j<batch.length;j++){
  const c=batch[j];if(rr[j].status!=="fulfilled")throw rr[j].reason;const v=U(rr[j].value),t=v.content,id=H.id(t);
  if(!same(id,{bytes:c.bytes,sha256:c.sha256,git_blob:c.git_blob}))throw Error("Pair chunk identity");
  const chunk=JSON.parse(t);if(chunk.query_start!==expected||chunk.query_end!==c.query_end||!same(chunk.plan,load("PairPass:planBlob"))||!same(chunk.program,load("PairPass:programBlob")))throw Error("Pair chunk binding");
  for(const row of chunk.records){
   if(row.index!==expected||!same(row.Y,input.inputs[expected])||!same(row.original_origins,input.origins_by_input[expected]))throw Error("Input origin identity");
   if(row.baseline_ten_nonempty&&row.status==="rejected_under_supplied_complete_cover")newlyRejected.push({index:row.index,Y:row.Y,origins:row.original_origins,source_query:row.source_query,result_chunk:c.git_blob});
   for(const d of row.origin_decisions){
    const q=d.reference.q1_query,pos=d.reference.endpoint_index,key=q+":"+pos,pair=row.pair_decisions[d.pairDecisionIndex],endpoint=qmap.get(q)?.kept_endpoints[pos];
    if(!known.has(key)||seen.has(key)||!endpoint||!pair||!same(endpoint[0],row.Y)||!same(endpoint.slice(1),pair.originalPair)||d.status!==pair.status||!["retained","rejected_under_supplied_complete_cover"].includes(d.status))throw Error("Exact origin decision");
    const allow=d.status==="retained";decisions.push([q,pos,allow]);seen.add(key);if(allow)retained++;
   }
   expected++;
  }
  if(expected!==c.query_end)throw Error("Pair chunk range");
  }
 }
 if(expected!==12054||seen.size!==known.size||retained!==cur.totals.retained_origin_occurrences||newlyRejected.length!==cur.totals.newly_rejected_nonempty_inputs)throw Error("Complete mask totals");
 const mask={schema:"p196-complete-q1-endpoint-origin-mask/v1",source_graph:load("R17:maskContract").graph,complete:true,decisions};
 const maskText=J(mask);notify({maskOutputExpected:H.id(maskText),origins:decisions.length,retained,newlyRejectedWords:newlyRejected.length});
 await put("Mask:complete",mask,false,tools,store,load,H,J,U);
 await put("Mask:report",{schema:"p196-closing-pair-mask-assembly/v1",status:"EXACT_PROJECTION_OF_SAVED_DECISIONS",mask:load("Mask:completeBlob"),source_current:load("PairPass:currentBlob"),source_plan:load("PairPass:planBlob"),source_program:load("PairPass:programBlob"),assembly_program:load("Mask:builderBlob"),source_graph:mask.source_graph,q1:plan.q1,origins:decisions.length,retained_origins:retained,rejected_origins:decisions.length-retained,totals:cur.totals,newly_rejected_words:newlyRejected,new_predicate_or_inverse_evaluations:0,qualification:"Finite complete covers remain computational except separately compiled prefix exclusions. This is a lossless mask projection, not new Lean acceptance."},false,tools,store,load,H,J,U);
 return {mask:load("Mask:completeBlob"),report:load("Mask:reportBlob"),origins:decisions.length,retained,newlyRejectedWords:newlyRejected.length};
}