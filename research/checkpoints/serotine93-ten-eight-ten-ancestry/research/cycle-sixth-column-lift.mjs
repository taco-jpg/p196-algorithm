export function analyzeSixthLift(raw) {
  const cycle=raw.outputs[0].cycle;
  const nodes=new Map(raw.new_rows.map(n=>[n.target.join(","),n]));
  const edges=[];
  for(let i=0;i<9;i++) {
    const row=nodes.get(cycle[i]);
    if(!row) throw Error("Missing original complete cycle row");
    const ports=row.rows.filter(r=>r.source.join(",")===cycle[i+1]);
    if(!ports.length) throw Error("No original port");
    const transitions=[];
    for(const [port_index,p] of ports.entries())
      for(let source=0;source<19;source++) for(let new_back=0;new_back<2;new_back++) {
        if(Math.floor((source+new_back)/10)!==p.back[5])continue;
        const target=p.carry===0
          ?(source+p.low[5])%10+(source+new_back)%10
          :(source+p.low[5])%10+(p.source[4]+p.back[5])%10;
        if(target<=18)transitions.push({target,source,port_index,new_back,new_low:Math.floor((source+p.low[5])/10)});
      }
    edges.push({phase:i,target:row.target,source:ports[0].source,ports,transitions});
  }
  const monodromy=[],witnesses={};
  for(let start=0;start<19;start++) {
    let reached=new Map([[start,[]]]);
    for(const edge of edges) {
      const next=new Map();
      for(const [value,path] of reached) for(const tr of edge.transitions)
        if(tr.target===value&&!next.has(tr.source))next.set(tr.source,path.concat(tr));
      reached=next;
    }
    monodromy[start]=[...reached.keys()];
    for(const [end,path] of reached)witnesses[start+","+end]=path;
  }
  const color=Array(19).fill(0),stack=[];let found=null;
  function visit(a) {
    if(found)return;color[a]=1;stack.push(a);
    for(const b of monodromy[a]) {
      if(color[b]===1){found=stack.slice(stack.indexOf(b)).concat(b);break;}
      if(color[b]===0)visit(b);
      if(found)break;
    }
    stack.pop();color[a]=2;
  }
  for(let a=0;a<19&&!found;a++)if(!color[a])visit(a);
  return {schema:"r93-nine-cycle-sixth-column-port-product-v1",status:"COMPUTATIONAL_ONLY",
    original_cycle_result:"9559169e2630d33aedd5969185c29108b044fbaf",cycle,edges,monodromy,witnesses,
    monodromy_cycle:found,closed_period9_starts:monodromy.flatMap((x,i)=>x.includes(i)?[i]:[]),
    new_inverse_queries:0,scope:"Every saved port on the named nine-phase cycle. No Q/S six-prefix entry or actual196 membership asserted."};
}
