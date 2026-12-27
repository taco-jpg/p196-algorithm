function compareResidual36SavedSources(saved,input,sources,api,generated,priorInput){
 const checks=[],tables=[],edgeRows=[];
 const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const cmp=(a,b)=>{for(let k=0;k<Math.min(a.length,b.length);k++)if(a[k]!==b[k])return a[k]-b[k];return a.length-b.length;};
 const unique=a=>[...new Set(a)];
 const own=new Map(api.own.map(r=>[r.name,r]));
 const byNode=new Map(saved.nodes.map(n=>[n.id,n]));
 ck("complete_single_frozen_scope",saved.status==="COMPLETE"&&saved.scope.source_phase===27&&saved.scope.terminal_phase===36);
 ck("count_physical_nodes",saved.counts.physical_nodes===saved.nodes.length);
 ck("count_edges",saved.counts.bit_obligations===saved.edges.length);
 ck("terminal_count",saved.counts.terminal_nodes===saved.nodes.filter(n=>n.phase===36).length);
 ck("limits",saved.edges.length<=2000&&saved.nodes.length===312);
 for(let i=0;i<6;i++){
   const n=saved.nodes[i],r=input.roots[i];
   ck("initial."+i,n.phase===27&&same(n.prefix,r.prefix)&&same(n.context_ids,r.context_ids));
 }
 for(const n of saved.nodes){
   ck("node_identity."+n.id,byNode.get(n.id)===n);
   ck("node_contexts."+n.id,n.context_ids.length>0&&same(n.context_ids,unique(n.context_ids).sort((a,b)=>a-b))&&n.context_ids.every(c=>input.context_table[c]?.id===c));
   ck("node_depth."+n.id,n.prefix.length===13-Math.floor((n.phase-21)/4));
   if(n.phase<36){
     const es=saved.edges.filter(e=>e.source_id===n.id);
     ck("both_bit_obligations."+n.id,es.length===2&&same(es.map(e=>e.eta).sort(),[0,1]));
   }
 }
 for(const e of saved.edges){
   const n=byNode.get(e.source_id),accepted=e.partial_edge.value&&e.target_guard.value;
   ck("edge_source."+e.id,!!n&&e.phase===n.phase&&27<=e.phase&&e.phase<=35);
   ck("edge_source_contexts."+e.id,same(e.source_context_ids,n.context_ids));
   ck("edge_recorded_conjunction."+e.id,e.partial_edge.value===Object.values(e.partial_edge.checks).every(Boolean)&&e.target_guard.value===(e.target_guard.head_ok&&e.target_guard.fifth36_ok));
   ck("edge_context_propagation."+e.id,same(e.carried_context_ids,accepted?n.context_ids:[]));
   ck("edge_target_presence."+e.id,(e.target_id!==null)===accepted);
   if(accepted){
     const t=byNode.get(e.target_id);
     ck("edge_exact_saved_target."+e.id,!!t&&t.phase===e.phase+1&&same(t.prefix,e.destination)&&e.carried_context_ids.every(c=>t.context_ids.includes(c)));
   }
   edgeRows.push({id:e.id,phase:e.phase,source_id:e.source_id,eta:e.eta,target_id:e.target_id,
     source_context_ids:e.source_context_ids,carried_context_ids:e.carried_context_ids,recorded_acceptance:accepted});
 }
 const parseTree=text=>{
   const tokens=text.match(/\.(?:node|empty)|[0-9]+|[()\[\],]/g)||[];
   ck("tree_token_coverage."+tables.length,tokens.join("")===text.replace(/\s+/g,""));
   let at=0;
   const walk=()=>{
     const t=tokens[at++];
     if(t==="("){const x=walk();if(tokens[at++]!==")")throw Error("tree close");return x;}
     if(t===".empty")return [];
     if(t!==".node")throw Error("tree constructor");
     const left=walk();if(tokens[at++]!=="[")throw Error("row open");const row=[];
     while(tokens[at]!=="]"){const v=tokens[at++];if(v!==",")row.push(Number(v));}
     at++;const right=walk();return left.concat([row],right);
   };
   const rows=walk();if(at!==tokens.length)throw Error("trailing tree");return rows;
 };
 for(let s=27;s<=36;s++){
   const d=own.get("pTree"+s);
   const branches=[...d.body.matchAll(/^  \| ([0-5]) => ([^\n]+)$/gm)];
   ck("tree_six_branches."+s,branches.length===6);
   for(const m of branches){
     const root=Number(m[1]),rows=parseTree(m[2]),expected=saved.nodes.filter(n=>n.phase===s&&n.context_ids.some(c=>input.context_table[c].root===root)).map(n=>n.prefix).sort(cmp);
     ck("exact_tree_rows."+s+"."+root,same(rows,expected));
     tables.push({phase:s,root,rows,declaration:d.full_pin,source:d.source});
   }
 }
 for(const p of generated.partitions){
   const d=own.get(p.name),rows=JSON.parse(d.body.trim()),table=tables.find(t=>t.phase===p.phase&&t.root===p.root);
   ck("part_rows."+p.name,same(rows,p.rows)&&rows.length<=32&&rows.every(q=>table.rows.some(v=>same(v,q))));
   const proof=own.get(p.name+"_ok");
   ck("part_proof."+p.name,proof.body.trim()==="by\n  decide +kernel"&&proof.type.includes("forestStepClaim "+p.phase)&&proof.type.includes("pForest"+(p.phase+1))&&proof.type.includes("oneGuard "+(p.phase+1)));
 }
 for(let s=27;s<=35;s++)for(let root=0;root<6;root++){
   const ps=generated.partitions.filter(p=>p.phase===s&&p.root===root);
   const rows=ps.flatMap(p=>p.rows),table=tables.find(t=>t.phase===s&&t.root===root);
   ck("partition_cover."+s+"."+root,same(rows,table.rows));
   const proof=own.get("step"+s+"_"+root);
   ck("step_assembly."+s+"."+root,proof.body.includes("unfold forestStepClaim")&&proof.body.includes("intro eta")&&proof.body.includes("rewrite [source_rows"+s+"_"+root+"]")&&ps.every(p=>proof.body.includes(p.name+"_ok eta")));
 }
 const rootsAlive=saved.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH36");
 ck("only_root4_survives",rootsAlive.length===1&&rootsAlive[0].root===4);
 ck("five_terminal_lists_empty",tables.filter(t=>t.phase===36&&t.root!==4).every(t=>t.rows.length===0));
 ck("forty_two_root4_rows",tables.find(t=>t.phase===36&&t.root===4).rows.length===42);
 const liveContexts=unique(saved.witnesses.map(w=>w.context_id)).sort((a,b)=>a-b);
 ck("three_original_contexts",same(liveContexts.map(c=>[input.context_table[c].seed,input.context_table[c].code]),[[0,4],[2,5],[4,5]]));
 for(const w of saved.witnesses){
   const edges=w.edge_ids.map(id=>saved.edges[id]);
   ck("witness."+w.context_id+"."+w.terminal_id,edges.length===9&&edges[0].source_id===w.root&&edges.at(-1).target_id===w.terminal_id&&edges.every((e,n)=>e.carried_context_ids.includes(w.context_id)&&(n===0||edges[n-1].target_id===e.source_id)));
 }
 const wr=own.get("witnessRows"),wi=own.get("witnessInlets"),wroot=own.get("witnessRoots");
 ck("witness_source_rows",same(JSON.parse(wr.body.trim()),generated.witness_bindings.map(w=>w.rows)));
 ck("witness_source_inlets",same(JSON.parse(wi.body.trim()),generated.witness_bindings.map(w=>w.inlets)));
 ck("witness_source_roots",same(JSON.parse(wroot.body.trim()),generated.witness_bindings.map(w=>w.root)));
 const actual=sources.Terminal22Selected16ResidualThrough36Actual.text;
 for(let s=27;s<=35;s++){
   const k=13-Math.floor((s-21)/4);
   ck("actual_same_row_step."+s,actual.includes(s+" (by decide) "+k+" (by decide) (by omega)")&&actual.includes("(pAt"+s+" i) (pForest"+(s+1)+" i) (oneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" (step"+s+" i)"));
 }
 const cons=sources.Terminal22Selected16ResidualThrough36Consequences.text;
 for(const i of [1,3,5]){
   const d=own.get("caps_original_head"+i+"_impossible");
   ck("exact_original_head_excluded."+i,d.type.includes(JSON.stringify(priorInput.seeds[i].prefix))&&d.type.includes("hcode : code.val=")&&d.type.includes("hw15 : 15≤width")&&d.type.includes("(h27 :")&&d.type.includes("(h36 :"));
 }
 ck("no_escape_tokens",Object.values(sources).every(r=>!/(^|\s)(sorry|axiom|admit)(\s|$)/m.test(r.text)));
 return {schema:"p196-six-phase27-36-static-source-data-comparison-v1",
   status:"ALL_STATIC_SAVED_LITERAL_SOURCE_CHECKS_PASS_NATIVE_PENDING",
   counts:{checks:checks.length,source_count:Object.keys(sources).length,tree_tables:tables.length,
    finite_parts:generated.partitions.length,root_phase_steps:54,physical_edges:saved.edges.length,
    terminal_rows:42,saved_context_witnesses:saved.witnesses.length,source_witness_paths:generated.witness_bindings.length},
   checks,full_tree_tables:tables,complete_saved_edge_context_projection:edgeRows,
   actions:{physical_predicate_evaluations:0,recurrence_or_classification_calls:0,Lean_invocations:0},
   qualification:"The original arithmetic booleans are retained, not re-evaluated. The full Lean implications are the independent native obligations; this comparison checks exact saved literals, both-bit coverage, context propagation and source assembly."};
}
