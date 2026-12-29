async function refilterQ7Carry(tools,store,load,H,J,U,put){
 const ck="Root15:q7Carry",plan=load(ck+"Plan"),index=load(ck+"NextChunk")||0;
 if(index>=plan.chunks.length&&!load(ck+"Pending"))throw Error("All Q7 carry chunks completed");
 let pending=load(ck+"Pending");
 if(!pending){
  const c=plan.chunks[index],base=plan.epoch_bases.find(x=>x.epoch===c.epoch)||null;
  async function get(id){const t=U(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:id.git_blob})).content;if(J(H.id(t))!==J({bytes:id.bytes,sha256:id.sha256,git_blob:id.git_blob}))throw Error("Saved graph identity");return JSON.parse(t);}
  const rs=await Promise.allSettled([get(c),base?get(base):Promise.resolve({nodes:[]})]);for(const x of rs)if(x.status!=="fulfilled")throw Error(String(x.reason));
  const packet=rs[0].value,b=rs[1].value;
  if(packet.node_start!==b.nodes.length||packet.query_start!==c.query_start||packet.query_end!==c.query_end||packet.epoch!==c.epoch)throw Error("Saved chunk/base boundary");
  const nodes=[...b.nodes,...packet.nodes];if(nodes.length!==packet.node_end)throw Error("Saved node total");
  const rows=new Function("return ("+load("Root15:endpointTraversalSource")+")")(),check=new Function("return ("+load("Root15:exactCarryDiagnosticSource")+")")(),out=[];
  for(const q of packet.queries){const old=new Set(q.terminal_compatible.map(v=>v.join(","))),seen=new Set(),oldFound=new Set(),keep=[],keptWords=new Map();let count=0,oldEndpointCount=0;
   for(const root of q.roots)for(const row of rows(nodes,root)){count++;const [Z,r,s]=row,k=Z.join(",");seen.add(k);if(![0,1].includes(r)||![0,1].includes(s))throw Error("Invalid saved endpoint");if(!old.has(k))continue;oldFound.add(k);oldEndpointCount++;if(check(Z,7,r)||(r===0&&s===0&&check(Z,7,1))){keep.push(row);keptWords.set(k,Z);}}
   if(count!==q.raw_count||seen.size!==q.unique_count||oldFound.size!==old.size)throw Error("Original projection coverage");
   out.push({index:q.index,Z:q.Z,epoch:q.epoch,roots:q.roots,original_raw_count:count,original_unique_count:seen.size,old_word_count:old.size,old_endpoint_count:oldEndpointCount,kept_endpoints:keep,kept_words:[...keptWords.values()]});
  }
  pending={index,phase:"computed",key:ck+"Chunk"+(index+1),packet:{schema:"p196-q7-exact-carry-refilter/v1",status:"COMPUTATIONAL_ONLY_GENERIC_AND_ACTUAL_LEAN_PENDING",plan:load(ck+"PlanBlob"),input_chunk:c,input_base:base,query_start:packet.query_start,query_end:packet.query_end,queries:out,new_inverse_queries:0,retained_graph_edges_recomputed:0,projection_checks:"Every raw count, distinct-word count and retained old word is matched to the saved query. Traversal preserves root/edge order and duplicate endpoint tuples."}};
  store(ck+"Pending",pending);
 }
 if(pending.phase==="computed"){
 if((load(ck+"NextChunk")||0)!==pending.index)throw Error("Refilter pending cursor");
 const id=await put(pending.key,JSON.stringify(pending.packet),true,tools,store,load,H,J,U);
 const packets=[...(load(ck+"Chunks")||[]),{key:pending.key,...id,query_start:pending.packet.query_start,query_end:pending.packet.query_end}];
 store(ck+"Chunks",packets);store(ck+"Queries",[...(load(ck+"Queries")||[]),...pending.packet.queries]);store(ck+"NextChunk",pending.index+1);
 pending.phase="chunk_saved";pending.id=id;store(ck+"Pending",pending);
 }
 const id=pending.id,packets=load(ck+"Chunks");
 const stats={queries:load(ck+"Queries").length,old_surviving_queries:load(ck+"Queries").filter(q=>q.old_word_count).length,surviving_queries:load(ck+"Queries").filter(q=>q.kept_words.length).length,old_word_occurrences:load(ck+"Queries").reduce((s,q)=>s+q.old_word_count,0),kept_word_occurrences:load(ck+"Queries").reduce((s,q)=>s+q.kept_words.length,0)};
 await put(ck+"Current",{schema:"p196-q7-exact-carry-refilter-current/v1",status:"COMPUTATIONAL_ONLY_GENERIC_AND_ACTUAL_LEAN_PENDING",plan:load(ck+"PlanBlob"),completed_chunks:pending.index+1,total_chunks:plan.chunks.length,statistics:stats,chunks:packets},false,tools,store,load,H,J,U);
 store(ck+"Pending",null);return{...stats,chunk:id,current:load(ck+"CurrentBlob")};
}