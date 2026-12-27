function compareResidual27SavedLiterals(input,result,sources,api) {
 const checks=[], ck=(label,ok,detail)=>{
   checks.push({label,ok,detail});if(!ok)throw Error(label);
 };
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sortRows=a=>a.slice().sort((x,y)=>{
   for(let j=0;j<x.length;j++)if(x[j]!==y[j])return x[j]-y[j];return 0;
 });
 const own=api.own;
 const get=name=>{const r=own.find(x=>x.name===name);if(!r)throw Error(name);return r;};
 const parseTree=text=>{
   const tokens=text.match(/\(|\)|\.node|\.empty|\[[0-9,]*\]/g)||[];
   ck("tree_lexical."+checks.length,tokens.join("")===text.replace(/\s/g,""));
   let p=0;
   const go=()=>{
     if(tokens[p++]==="("){
       const op=tokens[p++];
       if(op===".empty"){if(tokens[p++]!==")")throw Error("empty");return [];}
       if(op!==".node")throw Error("node");
       const left=go(), value=JSON.parse(tokens[p++]), right=go();
       if(tokens[p++]!==")")throw Error("close");
       return left.concat([value],right);
     }
     if(tokens[p-1]===".empty")return [];
     throw Error("tree token");
   };
   const rows=go();ck("tree_consumed."+checks.length,p===tokens.length);
   return rows;
 };
 ck("seed_literals",eq(JSON.parse(get("seedRows").body.trim()),input.seeds.map(x=>x.prefix)));
 for(let s=22;s<=27;s++)for(let i=0;i<6;i++)for(let code=0;code<8;code++){
   const expected=sortRows(result.nodes.filter(n=>n.phase===s&&
     n.contexts.some(c=>c[0]===i&&c[1]===code)).map(n=>n.prefix));
   let actual;
   if(s===22)actual=[input.seeds[i].prefix];
   else {
     const line=get("pTree"+s).body.split("\n").find(x=>x.startsWith("  | "+i+" => "));
     const m=line.match(/^  \| \d+ => if code\.val∈\((\[[0-9,]*\]) : List Nat\) then (.*) else \.empty$/);
     if(!m)throw Error("literal branch "+s+"/"+i);
     const codes=JSON.parse(m[1]);
     actual=codes.includes(code)?parseTree(m[2]):[];
   }
   ck("full_members."+s+"."+i+"."+code,eq(actual,expected),{actual,expected});
 }
 const ids=new Map(result.nodes.map(n=>[n.id,n]));
 for(const edge of result.edges){
   const source=ids.get(edge.source_id);
   ck("edge_source."+edge.id,!!source&&source.phase===edge.phase);
   ck("edge_contexts."+edge.id,edge.carried_contexts.every(c=>
     edge.source_contexts.some(d=>eq(c,d))&&edge.gate_pass_contexts.some(d=>eq(c,d))));
   if(edge.target_id!==null){
     const target=ids.get(edge.target_id);
     ck("edge_target."+edge.id,!!target&&target.phase===edge.phase+1&&eq(target.prefix,edge.destination));
     ck("edge_context_destination."+edge.id,edge.carried_contexts.every(c=>target.contexts.some(d=>eq(c,d))));
   }
 }
 for(const n of result.nodes.filter(x=>x.phase<27)){
   const es=result.edges.filter(e=>e.source_id===n.id);
   ck("both_saved_bits."+n.id,es.length===2&&eq(es.map(e=>e.eta).sort(),[0,1]));
 }
 const tables=get("traceNodeIds").body.split("\n");
 for(let i=0;i<6;i++){
   const line=tables.find(x=>x.startsWith("  | "+i+" => "));
   const m=line.match(/^  \| \d+ => \((.*) : List \(List Nat\)\)\.getD pattern\.val \[\]$/);
   if(!m)throw Error("trace table");
   const table=JSON.parse(m[1]);
   const paths=result.paths.filter(x=>x.seed===i);
   ck("complete_inlet_words."+i,paths.length===32&&table.length===32);
   const words=[];
   for(const path of paths){
     const edges=path.edge_ids.map(x=>result.edges[x]);
     const word=edges.reduce((n,e,j)=>n+e.eta*2**j,0);words.push(word);
     const expected=[edges[0].source_id,...edges.map(e=>e.target_id)];
     ck("saved_path_table."+i+"."+word,eq(table[word],expected),{word,node_ids:expected});
     ck("saved_path_start."+i+"."+word,eq(ids.get(expected[0]).prefix,input.seeds[i].prefix));
     ck("saved_path_end."+i+"."+word,ids.get(expected[5]).phase===27&&eq(ids.get(expected[5]).prefix,path.terminal_prefix));
     ck("saved_path_chain."+i+"."+word,edges.length===5&&edges.every((e,j)=>
       e.phase===22+j&&e.source_id===expected[j]&&e.target_id===expected[j+1]&&
       e.carried_contexts.some(c=>c[0]===i&&c[1]===path.code)));
   }
   ck("inlet_word_set."+i,eq(words.slice().sort((a,b)=>a-b),Array.from({length:32},(_,j)=>j)));
 }
 for(let i=0;i<6;i++)for(let s=22;s<=26;s++){
   const r=get("step"+s+"_"+i);
   ck("closed_finite_quantifier."+s+"."+i,r.type.includes("∀ code : Fin 8")&&
     r.body.trim()==="by\n  decide +kernel");
   ck("full_source_gate_phase."+s+"."+i,
     s<=24?r.type.includes("forcedOneStepClaim "+s):r.type.includes("forestStepClaim "+s));
   ck("exact_same_code_destination."+s+"."+i,r.type.includes("(pForest"+(s+1))&&r.type.includes(" code)"));
 }
 ck("result_complete",result.status==="COMPLETE");
 ck("original_bit_count",result.edges.length===result.counts.bit_obligations);
 ck("original_node_count",result.nodes.length===result.counts.physical_nodes);
 ck("original_path_count",result.paths.length===result.counts.complete_paths);
 return {schema:"p196-residual27-saved-literal-comparison-v1",status:"COMPLETE_STATIC_COMPARISON",
   method:"Read exact saved nodes, contexts, edges, paths and generated source literals. No recurrence, guard predicate, feasibility classification or Lean evaluation was run.",
   checks,counts:{checks:checks.length,all_pass:checks.every(c=>c.ok),new_sources:Object.keys(sources).length,
     complete_own_declarations:api.own.length,complete_called_declarations:api.called.length,
     seed_code_phase_tables:288,saved_paths:result.paths.length,closed_steps:30}};
}
