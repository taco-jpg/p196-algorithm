function(d,H){
 const rows=[],ck=(name,ok)=>rows.push({name,ok:!!ok});
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v),eq=(a,b)=>canon(a)===canon(b);
 for(const [label,cur,prior,iv] of [["program",d.program,d.oldProgram,d.programInverse.value],["driver",d.driver,d.oldDriver,d.driverInverse.value]]){
  ck(label+" whole inputs",iv.whole_before===prior.text&&iv.whole_after===cur.text&&eq(H.pin(prior.text),iv.before)&&eq(H.pin(cur.text),iv.after));
  let s=prior.text;
  iv.operations.forEach((o,i)=>{ck(label+" forward "+i,s.split(o.old).length-1===o.count);s=s.split(o.old).join(o.new);});ck(label+" forward whole",s===cur.text);
  [...iv.operations].reverse().forEach((o,i)=>{ck(label+" reverse "+i,s.split(o.new).length-1===o.count);s=s.split(o.new).join(o.old);});ck(label+" reverse whole",s===prior.text);
 }
 const i=d.input.value,o=d.oldResult.result,ids=o.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH69").map(r=>r.root),seen=[];
 ck("original97 complete",d.oldResult.adoptable===true&&d.oldResult.post_retention_checked===true&&o.status==="COMPLETE");
 ck("seven exact roots",eq(ids,[74,75,79,80,93,94,95]));
 ck("unchanged seven root records",eq(i.predecessor_roots,ids.map(id=>o.root_context_groups[id])));
 ck("unchanged left rows",eq(i.left_rows,d.oldInput.value.left_rows));
 ck("133 roots1368 contexts",i.roots.length===133&&i.context_table.length===1368&&new Set(i.roots.map(r=>r.prefix.join(","))).size===133);
 for(let g=0;g<7;g++)for(let x=0;x<19;x++){
  const r=i.roots[19*g+x],p=o.root_context_groups[ids[g]];
  ck("extension "+r.id,r.id===19*g+x&&r.predecessor_root_id===p.id&&r.source_terminal53_node_id===p.source_terminal53_node_id&&r.sixth_coefficient===x&&eq(r.fifth_prefix,p.prefix)&&eq(r.prefix,p.prefix.concat([x]))&&eq(r.source_context_ids,p.context_ids)&&r.context_ids.length===p.context_ids.length);
  p.context_ids.forEach((oldId,j)=>{const id=r.context_ids[j],c=i.context_table[id];seen.push(id);ck("exact source context "+id,c.id===id&&c.root===r.id&&c.predecessor_root_id===p.id&&c.sixth_coefficient===x&&c.source_terminal53_node_id===p.source_terminal53_node_id&&c.source_context_id===oldId&&eq(c.source_binding,o.context_table[oldId]));});
 }
 ck("all contexts partitioned",seen.length===1368&&new Set(seen).size===1368&&seen.every(id=>Number.isInteger(id)&&0<=id&&id<1368));
 ck("empty audited cache",d.cache.value.record_count===0&&d.cache.value.records.length===0&&i.limits.max_prior_records===0);
 const api=d.codeApi.value,src=new Map([d.program,d.driver,d.builder].map(r=>[r.pin.git_blob,r]));
 for(const r of [...api.top_level_functions,...api.nested_functions]){const s=src.get(r.source.git_blob);ck("complete code API "+(r.qualified_name??r.name),!!s&&eq(s.pin,r.source)&&s.text.slice(r.span.start_byte,r.span.end_byte)===r.full&&eq(H.pin(r.full),r.full_pin)&&r.full.startsWith(r.signature)&&r.full.endsWith(r.body));}
 const p=api.physics;ck("unchanged physics",d.oldProgram.text.includes(p.original_block.full)&&d.program.text.includes(p.current_block.full)&&p.original_block.full.replace(p.only_change.old,p.only_change.new)===p.current_block.full);
 const b=d.boundary.value;for(const[k,v]of[["program",d.program],["driver",d.driver],["input",d.input],["saved_cache",d.cache],["integrity_helper",d.integrity],["control_api",d.codeApi]])ck("boundary "+k,eq(b[k],v.pin));
 ck("depth schedule",eq(b.scope.depth_schedule,Array.from({length:21},(_,j)=>14-Math.floor((j+32)/4))));
 ck("no unproved pruning",eq(b.scope.inlets,[0,1])&&b.scope.provider_membership_pruning===false&&b.scope.backward_inlet_cuts===false);
 ck("same original history",eq(b.scope.source_guard_phases,[53,55,56])&&b.scope.history_forgotten_at===57);
 ck("bounded once",b.authorized_calls===1&&b.old_query_replays===0&&b.native_calls===0&&b.limits.total_wall_ms===45000&&b.limits.max_nodes===30000&&b.limits.max_bit_obligations===60000&&b.limits.max_physical_records===60000&&b.limits.output_utf8_bytes===134217728);
 ck("canonical peer",d.entryPeer.value.status==="CLOSED_SOURCE_MATH_API_NATIVE_PENDING"&&d.entryPeer.value.counts.failed===0);
 return{schema:"p196.remaining7.depth6.root_independent_preexecution_review.v1",status:rows.every(r=>r.ok)?"CLOSED_FIXED_QUERY_SOURCE_INPUT_CONTROL":"FAIL",checks:rows.length,failed:rows.filter(r=>!r.ok),rows,program:d.program.pin,driver:d.driver.pin,input:d.input.pin,boundary:d.boundary.pin,operations:{new_query:0,old_query_replay:0,physical_evaluation:0,Lean:0}};
}