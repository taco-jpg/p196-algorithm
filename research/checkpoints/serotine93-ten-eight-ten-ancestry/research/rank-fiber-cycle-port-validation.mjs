// Bind only the already selected saved entry/cycle edges.
// No inverse generator, new predecessor query, or native process is invoked.
export function bindSavedCyclePacket(cycleResult, previousNewRows, originalBase, originalDelta) {
  const wordKey = p => p.join(",");
  const encode = p => p.reduce((a,x)=>19*a+x,0);
  const decode = n => { const a=[0,0,0,0,0]; for(let i=4;i>=0;i--){a[i]=n%19;n=Math.floor(n/19);} return a; };
  const bits = n => Array.from({length:6},(_,i)=>(n>>i)&1);
  const rows = [...previousNewRows,...cycleResult.new_rows];
  const by = new Map(rows.map(row=>[wordKey(row.target),row]));
  const S=cycleResult.outputs.find(o=>wordKey(o.root)==="9,9,0,17,11");
  const Q=cycleResult.outputs.find(o=>wordKey(o.root)==="10,8,10,8,17");
  const errors=[], cacheBindings=[], selected=[];
  if(JSON.stringify(Q.entry.slice(3))!==JSON.stringify(S.entry))errors.push("Q/S shared tail mismatch");
  if(S.entry.length!==283 || Q.entry.length!==286 || S.cycle.length!==10)errors.push("literal path length mismatch");
  if(JSON.stringify(S.cycle)!==JSON.stringify(Q.cycle))errors.push("root cycles differ");
  for(const output of [S,Q])for(const [path,edges,name] of [[output.entry,output.entry_edges,"entry"],[output.cycle,output.cycle_edges,"cycle"]]){
    if(path.length!==edges.length+1)errors.push(name+" edge count");
    edges.forEach((edge,i)=>{
      if(wordKey(edge.target)!==path[i]||wordKey(edge.source)!==path[i+1])errors.push(name+" join "+i);
    });
  }
  const allEdges=[...Q.entry_edges,...Q.cycle_edges];
  let columnChecks=0;
  allEdges.forEach((edge,index)=>{
    const key=wordKey(edge.target);
    let row=by.get(key),cacheOrigin=null;
    if(!row){
      const id=encode(edge.target);
      let packedRows=originalBase.graph,field="graph";
      let i=packedRows.findIndex(r=>r[0]===id);
      let blob="436c6411a2326f76165aaa073bdedbc673e0d3ca";
      if(i<0){packedRows=originalDelta.new_graph;field="new_graph";blob="023328304a72ab9eb59af552ec50b82778df5fe6";i=packedRows.findIndex(r=>r[0]===id);}
      if(i<0){errors.push({kind:"missing_original_target",target:edge.target});return;}
      const packed=packedRows[i],ports=packed[3].map(([s,g,l,b])=>({source:decode(s),carry:g,low:bits(l),back:bits(b)}));
      row={target:edge.target,depth:packed[1],minimum_admissible_width:packed[2],rows:ports,sources:[...new Set(ports.map(r=>wordKey(r.source)))]};
      cacheOrigin={git_blob:blob,field,index:i,encoded_target:id};
      cacheBindings.push({origin:cacheOrigin,packed,row});
      by.set(key,row);
    }
    const matches=row.rows.filter(r=>["source","carry","low","back"].every(k=>JSON.stringify(r[k])===JSON.stringify(edge[k])));
    if(matches.length===0)errors.push({kind:"missing_exact_port",edge});
    if(edge.source.length!==5||edge.low.length!==6||edge.back.length!==6||
       edge.source[0]===0||edge.source.some(x=>!Number.isInteger(x)||x<0||x>18)||
       ![0,1].includes(edge.carry)||edge.low[0]!==0||edge.back[0]!==edge.carry||
       edge.low.concat(edge.back).some(x=>x!==0&&x!==1))errors.push({kind:"port_domain",edge});
    for(let i=0;i<5;i++){
      columnChecks++;
      const x=edge.source[i],l=edge.low[i],b=edge.back[i+1];
      const emit=edge.carry===0?(x+l)%10+(x+b)%10:i===0?1+(x+l)%10:(x+l)%10+(edge.source[i-1]+edge.back[i])%10;
      if(Math.floor((x+l)/10)!==edge.low[i+1]||Math.floor((x+b)/10)!==edge.back[i]||emit!==edge.target[i])
        errors.push({kind:"column_equation",edge,index:i});
    }
    selected.push({edge_index:index,role:index<Q.entry_edges.length?"Q_entry":"cycle",exact_selected_edge:edge,complete_original_target_row:row,original_cache_origin:cacheOrigin});
  });
  return {status:errors.length?"FAIL":"PASS_SAVED_PATH_BINDING_AND_PORT_ARITHMETIC",
    inverse_queries:0,native_processes:0,new_rows:rows.length,original_cached_targets:cacheBindings.length,
    selected_edges:allEdges.length,column_checks:columnChecks,
    entry_S:S.entry,entry_Q:Q.entry,cycle:S.cycle,
    positive_cycle:S.cycle.length>1&&S.cycle[0]===S.cycle.at(-1),
    simple_cycle:new Set(S.cycle.slice(0,-1)).size===S.cycle.length-1,
    cacheBindings,selected,errors};
}
