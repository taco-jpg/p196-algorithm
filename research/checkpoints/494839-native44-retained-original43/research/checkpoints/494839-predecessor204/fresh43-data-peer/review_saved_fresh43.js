function reviewSavedFresh43(v) {
 const {result:r,input,cache,execution,release,consumed}=v;
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sorted=a=>[...new Set(a)].sort((x,y)=>x-y);
 function ck(n,ok,e){checks.push({n,ok:ok===true,e});}
 ck("schema/status",r.schema==="p196-fresh43-phase45-through53-result-v1"&&r.status==="COMPLETE",r.status);
 ck("fixed scope",r.scope.source_phase===45&&r.scope.terminal_phase===53&&r.scope.roots===43&&
    r.scope.linked_contexts===102&&eq(r.scope.inlets,[0,1]),r.scope);
 ck("input limits exact",eq(r.scope.limits,input.limits),r.scope.limits);
 ck("input provenance exact",eq(r.provenance,input.provenance),r.provenance);
 ck("all original contexts exact",eq(r.context_table,input.context_table),r.context_table.length);
 ck("completed cursor",r.progress.last_complete_phase===53&&r.progress.failure===null&&
    eq(r.progress.pending_layer,[])&&r.progress.cursor.stage==="COMPLETE_OBLIGATION",r.progress);
 ck("single authorized attempt",release.authorized_calls===1&&execution.original_calls===1&&
    execution.retries===0&&consumed.request_ordinal===1&&execution.attempt===release.attempt&&
    consumed.attempt===execution.attempt,execution.attempt);
 ck("authoritative returned outcome",execution.adoptable===true&&
    execution.post_retention_checked===true&&execution.driver_failure===null&&
    execution.driver_elapsed_ms<=release.limits.total_wall_ms,execution.driver_elapsed_ms);
 for(const key of ["program","input","driver","boundary"])
    ck("control pin "+key,eq(execution[key],release[key]),execution[key]);
 ck("consumed release and boundary",eq(consumed.release,execution.release)&&
    eq(consumed.boundary,execution.boundary),consumed.status);
 ck("original peer binding",eq(execution.peer,release.independent_peer),execution.peer);
 ck("execution raw identity",eq(execution.result_identity,v.whole),v.whole);
 const contexts=new Map(input.context_table.map(x=>[x.id,x]));
 ck("context ids exact",eq(input.context_table.map(x=>x.id),Array.from({length:102},(_,i)=>i)),102);
 const nodes=new Map(r.nodes.map(n=>[n.id,n]));
 const cacheBy=new Map(cache.records.map(x=>[x.key,x]));
 const nodeKeys=new Set(),incoming=new Map(),outgoing=new Map();
 for(const n of r.nodes) { incoming.set(n.id,[]);outgoing.set(n.id,[]); }
 ck("unique node ids",nodes.size===r.nodes.length,r.nodes.length);
 for(let i=0;i<r.nodes.length;i++){
    const n=r.nodes[i],key=n.phase+"|"+n.prefix.join(",");
    ck("node_id",n.id===i,i);
    ck("node_unique_literal",!nodeKeys.has(key),i);nodeKeys.add(key);
    ck("node_phase_depth",Number.isInteger(n.phase)&&n.phase>=45&&n.phase<=53&&
       n.prefix.length===13-Math.floor((n.phase-21)/4),i);
    ck("node_natural_prefix",n.prefix.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=18),i);
    ck("node_contexts",n.context_ids.length>0&&eq(n.context_ids,sorted(n.context_ids))&&
       n.context_ids.every(c=>contexts.has(c)),i);
 }
 ck("nine layers",eq(r.layers.map(l=>l.phase),[45,46,47,48,49,50,51,52,53]),r.layers.length);
 for(const layer of r.layers)
    ck("layer_partition",eq(layer.node_ids,r.nodes.filter(n=>n.phase===layer.phase).map(n=>n.id)),layer.phase);
 for(const root of input.roots){
    const n=nodes.get(root.id);
    ck("initial_exact_root",n&&n.phase===45&&eq(n.prefix,root.prefix)&&eq(n.context_ids,root.context_ids),root.id);
    ck("initial_context_owner",root.context_ids.every(id=>contexts.get(id).root===root.id),root.id);
 }
 ck("all 43 initial roots",eq(r.layers[0].node_ids,input.roots.map(x=>x.id)),43);
 let reused=0,fresh=0,carried=0;
 for(let i=0;i<r.edges.length;i++){
    const e=r.edges[i],src=nodes.get(e.source_id);
    ck("edge_id",e.id===i,i);
    ck("edge_source",!!src&&e.phase===src.phase&&e.phase>=45&&e.phase<53,i);
    ck("edge_bit",e.eta===0||e.eta===1,i);
    if(!src)continue;
    outgoing.get(src.id).push(e);
    ck("edge_source_contexts",eq(e.source_context_ids,src.context_ids),i);
    const key=e.phase+"|"+src.prefix.join(",")+"|"+e.eta,old=cacheBy.get(key);
    ck("edge_record_key",e.record_origin.key===key,i);
    ck("edge_record_structures",Array.isArray(e.raw)&&Array.isArray(e.destination)&&
       e.raw.every(x=>Number.isSafeInteger(x)&&x>=0)&&
       e.destination.every(x=>Number.isSafeInteger(x)&&x>=0)&&
       e.destination.length===13-Math.floor((e.phase+1-21)/4),i);
    const physical=e.partial_edge,guard=e.target_guard;
    ck("stored_physical_flags",Object.keys(physical.checks).length===8&&
       Object.values(physical.checks).every(x=>typeof x==="boolean")&&
       physical.value===Object.values(physical.checks).every(Boolean),i);
    ck("stored_guard_flag_composition",
       typeof guard.restriction==="boolean"&&typeof guard.profile_ok==="boolean"&&
       typeof guard.pair53_ok==="boolean"&&
       guard.value===((guard.restriction&&guard.profile_ok)&&guard.pair53_ok),i);
    ck("stored_guard_same_target_trim",eq(guard.base,e.destination.slice(0,-1)),i);
    if(old){
       reused++;
       ck("exact_old_origin",e.record_origin.kind==="SAVED_OLD87"&&
          e.record_origin.result===cache.source.git_blob&&e.record_origin.edge_id===old.original_edge_id&&
          e.record_origin.source_id===old.original_source_id,i);
       for(const field of ["raw","destination","partial_edge","target_guard"])
          ck("exact_cached_"+field,eq(e[field],old[field]),i);
    }else{
       fresh++;
       ck("new_origin_only_on_cache_miss",e.record_origin.kind==="NEW_FRESH43_EVALUATION",i);
    }
    const accepted=physical.value&&guard.value;
    ck("carried_all_or_none",eq(e.carried_context_ids,accepted?src.context_ids:[]),i);
    ck("target_presence",accepted?(e.target_id!==null&&nodes.has(e.target_id)):e.target_id===null,i);
    if(e.target_id!==null&&nodes.has(e.target_id)){
       carried++;
       const target=nodes.get(e.target_id);
       ck("exact_saved_target",target.phase===e.phase+1&&eq(target.prefix,e.destination),i);
       incoming.get(target.id).push(...e.carried_context_ids);
    }
 }
 for(const n of r.nodes){
    const out=outgoing.get(n.id);
    ck("both_bits_or_terminal",n.phase===53?out.length===0:
       out.length===2&&out[0].eta===0&&out[1].eta===1,n.id);
    if(n.phase>45)ck("complete_target_context_union",eq(n.context_ids,sorted(incoming.get(n.id))),n.id);
 }
 const terminals=r.nodes.filter(n=>n.phase===53),witnessPairs=new Set();
 for(let i=0;i<r.witnesses.length;i++){
    const w=r.witnesses[i],c=contexts.get(w.context_id),target=nodes.get(w.terminal_id);
    const pair=w.terminal_id+"/"+w.context_id;
    ck("witness_pair_unique",!witnessPairs.has(pair),i);witnessPairs.add(pair);
    ck("witness_context_binding",!!c&&eq(w.source_binding,c)&&w.root===c.root&&
       w.source_lookup_query_index===c.source_lookup_query_index,i);
    ck("witness_terminal_binding",!!target&&target.phase===53&&eq(w.terminal_prefix,target.prefix)&&
       target.context_ids.includes(w.context_id),i);
    ck("witness_length",w.edge_ids.length===8,i);
    let node=c?.root;
    for(let j=0;j<w.edge_ids.length;j++){
       const id=w.edge_ids[j],e=r.edges[id];
       ck("witness_exact_edge",!!e&&e.id===id&&e.phase===45+j&&e.source_id===node&&
          e.target_id!==null&&e.carried_context_ids.includes(w.context_id),[i,j]);
       node=e?.target_id;
    }
    ck("witness_endpoint",node===w.terminal_id,i);
 }
 for(const n of terminals)for(const c of n.context_ids)
    ck("terminal_context_has_witness",witnessPairs.has(n.id+"/"+c),[n.id,c]);
 ck("no extra witnesses",witnessPairs.size===terminals.reduce((n,t)=>n+t.context_ids.length,0),witnessPairs.size);
 const summaries=[];
 for(const root of input.roots){
    const terminal_ids=terminals.filter(n=>root.context_ids.some(c=>n.context_ids.includes(c))).map(n=>n.id);
    const last=Math.max(...r.nodes.filter(n=>root.context_ids.some(c=>n.context_ids.includes(c))).map(n=>n.phase));
    const expected={root:root.id,query_index:root.query_index,prefix:root.prefix,context_ids:root.context_ids,
       status:terminal_ids.length?"SURVIVES_THROUGH53":"DEAD_BY53",last_reachable_phase:last,terminal_ids};
    summaries.push(expected);
    ck("root_summary_exact_saved_context_projection",eq(r.root_summaries[root.id],expected),root.id);
 }
 const observed={physical_nodes:r.nodes.length,bit_obligations_attempted:r.edges.length,
    bit_obligations_completed:r.edges.length,new_evaluations_entered:fresh,new_evaluations_completed:fresh,
    reused_old87_bit_records:reused,carried_edges:carried,terminal_nodes:terminals.length,
    surviving_roots:summaries.filter(x=>x.terminal_ids.length).length,
    dead_roots:summaries.filter(x=>!x.terminal_ids.length).length,terminal_context_witnesses:r.witnesses.length};
 ck("complete count projection",eq(r.counts,observed),observed);
 ck("execution count projection",eq(execution.counts,observed),observed);
 ck("execution layers",eq(execution.layers,r.layers.map(x=>({phase:x.phase,nodes:x.node_ids.length}))),execution.layers);
 ck("execution survivors",eq(execution.surviving_roots,summaries.filter(x=>x.terminal_ids.length)),execution.surviving_roots.map(x=>x.root));
 const deadCounts={};for(const x of summaries.filter(x=>!x.terminal_ids.length))deadCounts[x.last_reachable_phase]=(deadCounts[x.last_reachable_phase]||0)+1;
 ck("execution dead last-phase projection",eq(execution.dead_by_last_phase,deadCounts),deadCounts);
 return {schema:"p196-fresh43-saved-dag-independent-comparison-v1",
   status:checks.every(x=>x.ok)?"PASS_SAVED_DATA_ONLY":"FAIL",
   checks,check_count:checks.length,failures:checks.filter(x=>!x.ok),observed,
   surviving_roots:summaries.filter(x=>x.terminal_ids.length).map(x=>x.root),dead_by_last_phase:deadCounts,
   scope:{new_physical_evaluations:0,new_guard_evaluations:0,query_invocations:0,old_query_replays:0,
      stored_boolean_consistency_only:true,cached_original_reused_rows:reused,
      new_edge_semantics_basis:"Closed source correspondence; finite Lean claims still require native verification."}};
}
