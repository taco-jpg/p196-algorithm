async function runHighThreeCertificateBatch(state,schedule,budget,run,packedMemo,endpointRows,H,J,seal,tools,persist,notify){
 if(state.blocked)throw Error("Counterexample boundary already blocks construction");
 const completed=new Set(state.completedQueries.map(q=>q.key));
 const requests=schedule.requests.filter(q=>!completed.has("phase26:"+q.word.join(",")+":"+q.port)).slice(0,budget);
 const sealed=[];
 for(const request of requests){
  const chunk=run(state,request,packedMemo);
  const text=J(chunk),expected=H.id(text);
  persist("HT_PREFIX_PENDING_CHUNK",{text,identity:expected,query:chunk.query});
  persist("HT_PREFIX_STATE",state);
  notify({saving:chunk.query.key,expected});
  const actual=await seal(text,tools,H);
  state.nodeChunks.push({query:chunk.query,...actual});
  persist("HT_PREFIX_STATE",state);persist("HT_PREFIX_PENDING_CHUNK",null);
  sealed.push({query:chunk.query.key,root:chunk.query.root,nodes:chunk.new_nodes.length,rows:chunk.query.row_count,...actual});
  if(chunk.query.row_count!==0){
   const first=endpointRows(state.nodes,chunk.query.root).next().value;
   state.blocked={query:chunk.query,first_preimage:first,necessary:state.necessaryWords[request.word.join(",")]};
   const failureText=J({schema:"p196-high-three-fixed-claim-counterexample/v1",namespace:state.namespace,counterexample:state.blocked});
   notify({saving:"fixed-claim counterexample",expected:H.id(failureText)});
   state.counterexample_artifact=await seal(failureText,tools,H);
   persist("HT_PREFIX_STATE",state);
   break;
  }
 }
 const checkpoint={schema:"p196-high-three-proof-construction-checkpoint/v1",namespace:state.namespace,
  plan:load("HT_PREFIX_PLAN_ID"),schedule:load("HT_PREFIX_SCHEDULE_ID"),necessity:load("HT_PREFIX_OUTER_OBLIGATIONS_ID"),
  completed_query_count:state.completedQueries.length,complete_node_count:state.nodes.length,
  node_chunks:state.nodeChunks,blocked:state.blocked||null,
  qualification:"All listed new node ranges were created and fully read back before each next authorized query; no old census, native or accepted proof execution."};
 const checkpointText=J(checkpoint);notify({saving:"proof construction checkpoint",expected:H.id(checkpointText)});
 const checkpointId=await seal(checkpointText,tools,H);
 persist("HT_PREFIX_CHECKPOINT",checkpoint);persist("HT_PREFIX_CHECKPOINT_ID",checkpointId);
 return {sealed_count:sealed.length,new_nodes:sealed.reduce((n,q)=>n+q.nodes,0),checkpoint:checkpointId,
  total_queries:state.completedQueries.length,total_nodes:state.nodes.length,blocked:state.blocked||null};
}
