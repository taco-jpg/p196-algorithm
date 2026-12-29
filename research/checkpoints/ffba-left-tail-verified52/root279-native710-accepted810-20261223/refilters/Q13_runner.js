async function runSavedRefilterChunk(kind,tools,store,load,H,J){
 const prefix="TREF_"+kind;
 const fetchExact=async(id)=>{const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:id.git_blob});const t=r.structuredContent?.content;if(typeof t!=="string")throw Error("missing blob "+id.git_blob);const actual=H.id(t);for(const k of ["git_blob","bytes","sha256"])if(id[k]!==undefined&&actual[k]!==id[k])throw Error("blob identity "+k+" "+id.git_blob);return JSON.parse(t);};
 let pending=load(prefix+"_PENDING");
 if(!pending){
  const index=load(prefix+"_INDEX"),chunkIndex=load(prefix+"_NEXT_CHUNK"),entry=index.chunks[chunkIndex];if(!entry)return{kind,complete:true};
  let chunk;if(chunkIndex===0&&load(prefix+"_FIRST_CHUNK"))chunk=load(prefix+"_FIRST_CHUNK");else chunk=await fetchExact(entry);
  let nodes=load(prefix+"_NODES"),epoch=load(prefix+"_EPOCH");const nextEpoch=entry.epoch||chunk.epoch||1;let epochVerification=null;
  if(nextEpoch!==epoch){
   const baseEntry=kind==="Q11"?index.epoch_bases.find(x=>x.epoch===nextEpoch):index.dag_base;
   if(!baseEntry)throw Error("missing epoch base");
   const base=kind==="Q13"&&nextEpoch===2&&load("TREF_Q13_BASE2")?load("TREF_Q13_BASE2"):await fetchExact(baseEntry);
   if(base.old_node_count!==nodes.length||base.retained_node_count!==base.nodes.length||base.origin_ids.length!==base.nodes.length)throw Error("base node extent");
   const map=new Map(base.origin_ids.map((oldId,newId)=>[oldId,newId]));
   for(let i=0;i<base.nodes.length;i++){const old=nodes[base.origin_ids[i]],cur=base.nodes[i];if(!old)throw Error("missing base origin");const want=[...old.slice(0,7),old[7].map(e=>{if(!map.has(e[4]))throw Error("missing retained child");return[...e.slice(0,4),map.get(e[4])];}),old[8]];if(JSON.stringify(want)!==JSON.stringify(cur))throw Error("base remap mismatch "+i);}
   epochVerification={base:baseEntry,old_nodes:nodes.length,retained_nodes:base.nodes.length,complete_literal_state_and_child_remap_equal:true};
   nodes=base.nodes;epoch=nextEpoch;
  }
  if(nodes.length!==chunk.node_start)throw Error("node cursor "+nodes.length+" "+chunk.node_start);
  nodes=nodes.concat(chunk.nodes);
  const knownReverse=new Function("return ("+load("TREF_KNOWN_REVERSE_TEXT")+")")();
  const old781=new Function("knownReverse","return ("+load("TREF_OLD781_CHECKER_TEXT")+")")(knownReverse);
  const old791=new Function("knownReverse","return ("+load("TREF_OLD_CHECKER_TEXT")+")")(knownReverse);
  const endpointRows=new Function("return ("+load("TREF_TRAVERSAL_TEXT")+")")();
  const ordinaryFactory=new Function("nodes","return ("+load("TREF_ORDINARY_ROWS_FRAGMENT")+")");
  const exact=new Function("return ("+load("TREF_CHECKER_TEXT")+")")();
  const refilter=new Function("return ("+load("TREF_REFILTER_PROGRAM")+")")();
  const output=refilter({kind,nodes,chunk,chunkIdentity:entry,planIdentity:load(prefix+"_PLAN_ID"),planInputs:load(prefix+"_PLAN").inputs,baselineQueries:kind==="Q13"?load("TREF_Q13_BASELINE_QUERIES"):null,latestQueries:kind==="Q13"?load("TREF_Q13_OLD").queries:null,linkedExpected:kind==="Q11"?load("TREF_Q11_EXPECTED"):null},H,J,endpointRows,ordinaryFactory,exact,old781,old791);
  output.epoch_base_verification=epochVerification;output.program=load("TREF_SEALED_program");output.plan=load("TREF_SEALED_plan");output.helpers=load("TREF_SEALED_helpers");
  const text=JSON.stringify(output);pending={phase:"computed",kind,chunk_index:chunkIndex,epoch,output,text,identity:H.id(text)};
  store(prefix+"_PENDING_NODES",nodes);store(prefix+"_PENDING",pending);
 }
 if(pending.phase==="computed"){
  notify({stage:"REFILTER_OUTPUT_CREATE_INTENT",kind,chunk:pending.chunk_index+1,...pending.identity});
  const c=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:pending.text,encoding:"utf-8"});if(c.structuredContent?.sha!==pending.identity.git_blob)throw Error("output create mismatch");pending.phase="created";store(prefix+"_PENDING",pending);
 }
 const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:pending.identity.git_blob});if(r.structuredContent?.content!==pending.text)throw Error("output readback mismatch");
 const outputs=load(prefix+"_OUTPUTS");const out={...pending.identity,created:true,full_readback_exact:true,query_start:pending.output.query_start,query_end:pending.output.query_end,epoch:pending.epoch,totals:pending.output.totals,source_chunk:pending.output.source_chunk,epoch_base_verification:pending.output.epoch_base_verification};
 outputs.push(out);store(prefix+"_OUTPUTS",outputs);
 const compact=load(prefix+"_COMPACT")||[];for(const q of pending.output.queries)compact.push({index:q.index,input:q.input,retained:q.retained,retained_unique_words:q.retained_unique_words});store(prefix+"_COMPACT",compact);
 store(prefix+"_NODES",load(prefix+"_PENDING_NODES"));store(prefix+"_EPOCH",pending.epoch);store(prefix+"_NEXT_CHUNK",pending.chunk_index+1);
 store(prefix+"_PENDING_NODES",null);store(prefix+"_PENDING",null);if(pending.chunk_index===0)store(prefix+"_FIRST_CHUNK",null);
 if(kind==="Q13"&&pending.epoch===2)store("TREF_Q13_BASE2",null);
 return{kind,chunk:pending.chunk_index+1,...out};
}