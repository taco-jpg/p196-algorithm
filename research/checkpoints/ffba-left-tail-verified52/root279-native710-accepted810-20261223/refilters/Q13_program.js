function refilterSavedChunk(ctx,H,J,endpointRows,ordinaryRowsFactory,exactCheck,old781,old791){
 const {kind,nodes,chunk,planInputs,baselineQueries,latestQueries,linkedExpected}=ctx;
 const isQ11=kind==="Q11";const state=isQ11?6:2;const expectedSourceInlet=isQ11?1:0;const imageInlet=0;
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(chunk.node_end!==nodes.length||chunk.node_start+chunk.nodes.length!==chunk.node_end)throw Error("node extent mismatch");
 if(chunk.query_end-chunk.query_start!==chunk.queries.length)throw Error("query extent mismatch");
 let structuralNodes=0;
 for(let id=chunk.node_start;id<chunk.node_end;id++){
  const n=nodes[id];if(!Array.isArray(n)||n.length!==9||!Array.isArray(n[0])||!Array.isArray(n[1])||!Array.isArray(n[7]))throw Error("node shape "+id);
  if(!n[0].length){if(n[8]!==1||n[7].length)throw Error("leaf shape "+id);if(![0,1].includes(n[4])||![0,1].includes(n[5]))throw Error("leaf port "+id);}
  else{let count=0;for(const e of n[7]){if(e.length!==5||!Number.isInteger(e[4])||e[4]<0||e[4]>=id)throw Error("stored child order "+id);const c=nodes[e[4]];if(!equal(c[0],n[0].slice(1)))throw Error("stored target suffix "+id);count+=c[8];}if(count!==n[8]||!Number.isSafeInteger(count))throw Error("stored row count "+id);}
  structuralNodes++;
 }
 const ordinaryRows=ordinaryRowsFactory(nodes),out=[];
 const totals={queries:0,raw_rows:0,unique_words:0,old781_unique:0,old791_unique:0,exact_raw_rows:0,exact_unique_words:0,surviving_inputs:0};
 for(const q of chunk.queries){
  const input=isQ11?q.C:q.B;if(!equal(input,planInputs[q.index]))throw Error("query input order "+q.index);
  const target=isQ11?input:[11,...input];const seeds=isQ11?[[]]:[[2],[6]];
  const expectedRoots=[];for(const seed of seeds){expectedRoots.push([target,seed,isQ11?1:0,0,isQ11?1:0,0,isQ11?2:7]);expectedRoots.push([target,seed,isQ11?1:0,0,isQ11?1:0,1,isQ11?3:8]);}
  if(q.roots.length!==expectedRoots.length)throw Error("root count "+q.index);
  for(let k=0;k<q.roots.length;k++)if(!equal(nodes[q.roots[k]].slice(0,7),expectedRoots[k]))throw Error("root state/order "+q.index+"/"+k);
  const annotations=[],plain=[];
  for(const root of q.roots){for(const row of endpointRows(nodes,root))annotations.push(row);for(const word of ordinaryRows(root))plain.push(word);}
  const projection=annotations.map(r=>r[0]);if(!equal(projection,plain))throw Error("complete ordered raw projection "+q.index);
  if(plain.length!==q.raw_count||plain.length!==q.roots.reduce((s,r)=>s+nodes[r][8],0))throw Error("raw count "+q.index);
  const seen=new Set(),unique=[];for(const word of plain){const key=word.join(",");if(!seen.has(key)){seen.add(key);unique.push(word);}}
  if(unique.length!==q.unique_count)throw Error("unique count "+q.index);
  const keep781=unique.filter(word=>old781(word,state).possible),keep791=unique.filter(word=>old791(word,state).possible);
  if(isQ11){
   if(keep781.length!==q.old_terminal_compatible_count||!equal(keep791,q.terminal_compatible))throw Error("Q11 old retained projection "+q.index);
   const linked=linkedExpected[String(q.index)];if(linked){if(!equal(linked.C,input)||!equal(linked.D,keep791))throw Error("Q11 original linked projection "+q.index);}else if(keep791.length)throw Error("Q11 missing linked input "+q.index);
  }else{
   const b=baselineQueries[q.index],z=latestQueries[q.index];
   if(!equal(b.B,input)||b.raw_count!==q.raw_count||b.unique_count!==q.unique_count||!equal(b.roots,q.roots)||!equal(b.terminal_compatible,keep781)||!equal(q.terminal_compatible,keep781))throw Error("Q13 old781 projection "+q.index);
   if(!equal(z.B,input)||!equal(z.C,keep791))throw Error("Q13 old791 projection "+q.index);
  }
  const retained=[],uniqueRetained=[],seenRetained=new Set();
  for(let i=0;i<annotations.length;i++){const row=annotations[i];if(row[0].length!==target.length||![0,1].includes(row[1])||![0,1].includes(row[2]))throw Error("annotated endpoint shape "+q.index);if(exactCheck(row[0],state,row[1])){if(!old791(row[0],state).possible)throw Error("exact checker resurrects old rejection "+q.index);retained.push([i,row[0],row[1],row[2]]);const key=row[0].join(",");if(!seenRetained.has(key)){seenRetained.add(key);uniqueRetained.push(row[0]);}}}
  out.push({index:q.index,epoch:chunk.epoch||q.epoch||1,input,roots:q.roots,raw_count:plain.length,unique_count:unique.length,old781_unique_count:keep781.length,old791_unique_count:keep791.length,exact_raw_count:retained.length,exact_unique_count:uniqueRetained.length,projection_checks:{complete_ordered_raw_equal:true,unique_count_equal:true,old781_equal:true,old791_equal:true,old_linked_projection_equal:isQ11?true:undefined,ordered_raw_sha256:H.id(JSON.stringify(plain)).sha256,ordered_unique_sha256:H.id(JSON.stringify(unique)).sha256,old781_sha256:H.id(JSON.stringify(keep781)).sha256,old791_sha256:H.id(JSON.stringify(keep791)).sha256,all_annotations_sha256:H.id(JSON.stringify(annotations)).sha256},retained,retained_unique_words:uniqueRetained});
  totals.queries++;totals.raw_rows+=plain.length;totals.unique_words+=unique.length;totals.old781_unique+=keep781.length;totals.old791_unique+=keep791.length;totals.exact_raw_rows+=retained.length;totals.exact_unique_words+=uniqueRetained.length;if(retained.length)totals.surviving_inputs++;
 }
 return{schema:"p196-saved-endpoint-refilter-chunk/v1",status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",kind,query_start:chunk.query_start,query_end:chunk.query_end,epoch:chunk.epoch||1,source_endpoint_inlet:expectedSourceInlet,image_endpoint_inlet:imageInlet,terminal_state:state,terminal_suffix:isQ11?[10,13]:[4,10],rows_encoding:"retained rows are [original_raw_ordinal, word, source_endpoint, image_endpoint], in original root/edge order with duplicates preserved",source_chunk:ctx.chunkIdentity,source_plan:ctx.planIdentity,node_extent:[chunk.node_start,chunk.node_end],structural_nodes_checked:structuralNodes,totals,queries:out,actions:{inverse_transition_calls:0,inverse_queries:0,compiler:0,native:0,original:0,intake:0,ref:0}};
}