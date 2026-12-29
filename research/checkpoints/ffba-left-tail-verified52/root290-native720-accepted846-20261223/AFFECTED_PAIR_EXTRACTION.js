async function readAffectedPairChunk(tools,H,current,position){
 const cm=current.chunks[position];
 const z=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:cm.git_blob});
 const r=z.structuredContent??z;if(typeof r.content!=="string")throw Error("Missing complete saved result");
 const id=H.id(r.content);
 if(id.git_blob!==cm.git_blob||id.bytes!==cm.bytes||id.sha256!==cm.sha256)throw Error("Result identity mismatch");
 const data=JSON.parse(r.content),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(data.query_start!==cm.query_start||data.query_end!==cm.query_end||data.records.length!==cm.query_end-cm.query_start)throw Error("Result range mismatch");
 if(!(data.source_chunk.bytes===cm.source.bytes&&data.source_chunk.sha256===cm.source.sha256&&data.source_chunk.git_blob===cm.source.git_blob)||!(data.plan.bytes===current.plan.bytes&&data.plan.sha256===current.plan.sha256&&data.plan.git_blob===current.plan.git_blob)||data.program.git_blob!=="10cd2839255389fd5502ce9d7b6d4fe9c20442f7")throw Error("Result authority mismatch");
 const affected=[];
 let pairCount=0,wordCount=0;
 for(let j=0;j<data.records.length;j++){
  const row=data.records[j];
  if(row.index!==cm.query_start+j)throw Error("Original input position mismatch");
  if(!row.baseline_ten_nonempty)continue;
  const rejected=row.pair_decisions.flatMap((p,k)=>p.status==="retained"?[]:[{pair_decision_position:k,...p}]);
  if(!rejected.length)continue;
  if(row.method!=="ACCEPTED846_PREDICATE_ON_COMPUTATIONAL_COMPLETE_COVER"||row.certificate!==null)throw Error("Affected row method mismatch");
  if(rejected.some(p=>p.status!=="rejected_under_supplied_complete_cover"))throw Error("Unknown rejection status");
  if(row.pair_decisions.length!==row.original_endpoint_pairs.length||row.pair_decisions.some((p,k)=>!same(p.originalPair,row.original_endpoint_pairs[k])))throw Error("Original pair position mismatch");
  pairCount+=rejected.length;
  if(row.status!=="retained"){if(row.status!=="rejected_under_supplied_complete_cover")throw Error("Unknown word status");wordCount++;}
  affected.push({result_chunk:id,result_local_index:j,rejected_pair_decisions:rejected,record:row});
 }
 if(pairCount!==cm.stats.newly_rejected_pairs||wordCount!==cm.stats.newly_rejected_nonempty_inputs)throw Error("Saved status counts disagree with current manifest");
 return{position,result_identity:id,source_chunk:data.source_chunk,query_start:cm.query_start,query_end:cm.query_end,source_plan:data.plan,source_program:data.program,affected_records:affected,new_pair_decisions:pairCount,new_fully_rejected_words:wordCount,qualification:"Extracted existing recorded statuses only; no predicate, inverse or checker evaluation."};
}

function assembleAffectedPairInventory(current,currentIdentity,report,reportIdentity,chunks,programIdentity,history){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const require=(v,m)=>{if(!v)throw Error(m);};
 require(current.completed===current.total&&current.chunks.length===current.completed_chunks,"Incomplete pass");
 let cursor=0;for(const cm of current.chunks){require(cm.query_start===cursor,"Chunk range gap");cursor=cm.query_end;}
 require(cursor===current.total,"Final range mismatch");
 const positive=current.chunks.flatMap((cm,p)=>cm.stats.newly_rejected_pairs>0?[p]:[]);
 require(eq(chunks.map(v=>v.position),positive),"Affected chunk coverage mismatch");
 for(const chunk of chunks){
  const cm=current.chunks[chunk.position];
  require(chunk.result_identity.git_blob===cm.git_blob&&chunk.result_identity.bytes===cm.bytes&&chunk.result_identity.sha256===cm.sha256,"Result identity mismatch");
  require(chunk.new_pair_decisions===cm.stats.newly_rejected_pairs&&chunk.new_fully_rejected_words===cm.stats.newly_rejected_nonempty_inputs,"Result counts mismatch");
 }
 const affected=chunks.flatMap(v=>v.affected_records);
 require(new Set(affected.map(v=>v.record.index)).size===affected.length,"Repeated original input");
 require(affected.every((v,i)=>!i||affected[i-1].record.index<v.record.index),"Original order lost");
 const pairCount=affected.reduce((n,v)=>n+v.rejected_pair_decisions.length,0);
 const full=affected.filter(v=>v.record.status==="rejected_under_supplied_complete_cover").map(v=>({Y:v.record.Y,index:v.record.index,origins:v.record.original_origins,result_chunk:v.result_chunk.git_blob,source_query:v.record.source_query}));
 require(pairCount===current.totals.newly_rejected_pairs&&full.length===current.totals.newly_rejected_nonempty_inputs,"Manifest count mismatch");
 require(eq(full,report.newly_rejected_words),"Whole-word mask report mismatch");
 const groups=new Map(),sourceClasses={forbidden0:[],forbidden1:[]};
 for(const item of affected){
  const row=item.record, pairs=item.rejected_pair_decisions.map(p=>p.originalPair),forbidden=pairs[0][0];
  require((forbidden===0||forbidden===1)&&eq(pairs,[[forbidden,0],[forbidden,1]]),"Unexpected affected endpoint pattern");
  sourceClasses["forbidden"+forbidden].push(row.index);
  const key=row.Y.slice(0,8).join(",");
  if(!groups.has(key))groups.set(key,{prefix8:row.Y.slice(0,8),cases:[]});
  groups.get(key).cases.push({index:row.index,last2:row.Y.slice(8),recorded_forbidden_source:forbidden,recorded_image_ports:[0,1],fully_rejected_relative_to_saved_origins:row.status!=="retained"});
 }
 return {
  schema:"p196-saved-closing-new-original-pair-inventory/v1",
  source_current:currentIdentity,source_mask_report:reportIdentity,extraction_program:programIdentity,
  exact_manifest:current,
  scope:{completed_inputs:current.total,all_result_chunks:current.chunks.length,complete_positive_chunk_readbacks:chunks.length,zero_count_chunk_declarations_adopted:current.chunks.length-chunks.length,zero_count_scope:"The remaining chunks declare zero new pair rejections in the pinned complete CURRENT. Their payloads are not reread by this inventory."},
  counts:{affected_words:affected.length,rejected_original_pair_decisions:pairCount,fully_rejected_saved_words:full.length,partially_restricted_words:affected.length-full.length,forbidden_source0_words:sourceClasses.forbidden0.length,forbidden_source1_words:sourceClasses.forbidden1.length},
  affected_records:affected,
  positive_result_readbacks:chunks.map(({affected_records,...v})=>v),
  zero_count_result_declarations:current.chunks.flatMap((cm,p)=>cm.stats.newly_rejected_pairs===0?[{position:p,...cm}]:[]),
  full_word_report_join:full,source_port_classes:sourceClasses,shared_prefix8_groups:[...groups.values()],
  already_authored:{index:37,generic:"d7da0ffc60f5906103d9ca18d5b58cd2437dfe62",concrete:"31ef90ae2470edc486e0112b939d15699a7a6a83",author_index:"3ddc671c45c9e1987e9504347dda71c0ddbaa49e",independent_peer_index:"d89799c694ddb0211c1841e93df6118504797f27",status:"Source and independent API review complete; native admission is not asserted here."},
  mathematical_qualification:"These are recorded computational restrictions under supplied complete closing covers. A fully rejected saved word means every recorded original origin was rejected; it is not an unconditional whole-word theorem. Original query indices, pair positions, image ports, row multiplicity, and source references are retained literally. Remaining Lean obligations must preserve the SAME whole parent and certify the closing cover; any original entrance must be supplied separately.",
  execution:{saved_status_extraction_only:true,new_inverse_calls:0,new_checker_calls:0,new_predicate_calls:0,new_native_calls:0},
  correction_history:history
 };
}
