// Reproduce only the fixed-path sixth-coordinate composition.
// No predecessor queries, graph expansion, network access, or Lean invocation.
import fs from "node:fs";
import path from "node:path";

function fixedSixLift(selected, fixedEdges, requestedRoots) {
  const key=w=>w.join(",");
  const same=(a,b)=>key(a)===key(b);
  const assert=(b,m)=>{if(!b)throw new Error(m);};
  const relationByEdge=new Map();
  const acceptedFiveRows=[];
  const transitions=[];
  for(const item of fixedEdges) {
    const p=item.target,q=item.source;
    assert(p.length===5&&q.length===5,"Fixed edge must have five columns");
    const edgeKey=key(p)+" -> "+key(q);
    assert(!relationByEdge.has(edgeKey),"Duplicate fixed edge");
    const relation=[];
    item.rows.forEach((row,rowIndex)=>{
      assert(same(row.source,q),"Five-row source mismatch");
      assert(row.low.length===6&&row.back.length===6,"Five-row port count");
      assert(row.carry===0||row.carry===1,"Five-row terminal carry");
      assert(row.low[0]===0&&row.back[0]===row.carry,"Five-row exterior ports");
      assert(q[0]>0&&q.every(v=>Number.isInteger(v)&&v>=0&&v<=18),"Five-row source bounds");
      assert([...row.low,...row.back].every(v=>v===0||v===1),"Five-row bit bound");
      for(let i=0;i<5;i++) {
        assert(row.low[i+1]===Math.floor((q[i]+row.low[i])/10),"Five-row low recurrence");
        assert(row.back[i]===Math.floor((q[i]+row.back[i+1])/10),"Five-row high recurrence");
        const out=row.carry===0?(q[i]+row.low[i])%10+(q[i]+row.back[i+1])%10
          :i===0?1+q[0]%10:(q[i]+row.low[i])%10+(q[i-1]+row.back[i])%10;
        assert(out===p[i],"Five-row emission");
      }
      acceptedFiveRows.push({target:p,source:q,row_index:rowIndex,...row});
      for(let x=0;x<19;x++)for(let z=0;z<2;z++) {
        if(Math.floor((x+z)/10)!==row.back[5])continue;
        const p5=(x+row.low[5])%10+(row.carry===0?(x+z)%10:(q[4]+row.back[5])%10);
        const lifted={target:[...p,p5],source:[...q,x],carry:row.carry,
          low:[...row.low,Math.floor((x+row.low[5])/10)],back:[...row.back,z],
          original_five_row:rowIndex};
        relation.push(lifted);
        transitions.push({edge:edgeKey,...lifted});
      }
    });
    assert(item.rows.length>0,"Missing original edge witnesses");
    relationByEdge.set(edgeKey,relation);
  }
  function edgeRelations(nodes) {
    return nodes.slice(0,-1).map((p,i)=>{
      const e=key(p)+" -> "+key(nodes[i+1]);
      assert(relationByEdge.has(e),"Missing fixed edge "+e);
      return relationByEdge.get(e);
    });
  }
  function compose(nodes,start) {
    let states=new Map([[start,[]]]);
    for(const rows of edgeRelations(nodes)) {
      const next=new Map();
      for(const [a,path] of states)for(const row of rows)
        if(row.target[5]===a&&!next.has(row.source[5]))next.set(row.source[5],[...path,row]);
      states=next;
    }
    return states;
  }
  const fiveCycle=selected.cycle.nodes.map(w=>typeof w==="string"?w.split(",").map(Number):w);
  assert(fiveCycle.length===22&&same(fiveCycle[0],fiveCycle[21]),"Saved21-cycle shape");
  const cycleRelations=Array.from({length:19},(_,i)=>compose(fiveCycle,i));
  const matrix=cycleRelations.map(m=>[...m.keys()].sort((a,b)=>a-b));
  function pathBetween(start,goal,positive=false) {
    const queue=[[start,[]]],seen=new Set([start]);
    while(queue.length) {
      const [v,path]=queue.shift();
      if(!positive&&v===goal)return path;
      for(const w of matrix[v]) {
        const next=[...path,[v,w]];
        if(w===goal)return next;
        if(!seen.has(w)){seen.add(w);queue.push([w,next]);}
      }
    }
    return null;
  }
  const cycleAt=Array.from({length:19},(_,i)=>pathBetween(i,i,true));
  const reachableCycle=matrix.map((_,i)=>cycleAt.map((c,j)=>c&&pathBetween(i,j)!==null?j:null).filter(x=>x!==null));
  const pathMap=new Map(selected.paths.map(p=>[p.root,p.nodes.map(w=>typeof w==="string"?w.split(",").map(Number):w)]));
  const roots=requestedRoots.map(root=>{
    const first=key(root.slice(0,5));
    assert(pathMap.has(first),"Requested root lacks saved access path");
    const nodes=pathMap.get(first),entry=compose(nodes,root[5]);
    const options=[];
    for(const [j,path]of entry)for(const c of reachableCycle[j]) {
      const tail=pathBetween(j,c);
      options.push({cycle_state:c,entry_state:j,edges:[...path,...tail.flatMap(([a,b])=>cycleRelations[a].get(b))]});
    }
    options.sort((a,b)=>a.edges.length-b.edges.length||a.cycle_state-b.cycle_state||a.entry_state-b.entry_state);
    return{root,access_options:options,entry_endpoints:[...entry.keys()].sort((a,b)=>a-b)};
  });
  const common=cycleAt.map((c,j)=>c&&roots.every(r=>r.access_options.some(o=>o.cycle_state===j))?j:null).filter(x=>x!==null);
  const preferred=common.sort((a,b)=>{
    const score=j=>cycleAt[j].length*21+roots.reduce((s,r)=>s+Math.min(...r.access_options.filter(o=>o.cycle_state===j).map(o=>o.edges.length)),0);
    return score(a)-score(b)||a-b;
  })[0];
  const chosenCycles=[];
  const chosenPaths=[];
  for(const r of roots) {
    const choice=preferred!==undefined?r.access_options.find(o=>o.cycle_state===preferred):r.access_options[0];
    if(!choice){chosenPaths.push({root:r.root,status:"NO_ACCESS_ALONG_FIXED_PATH_AND_CYCLE",entry_endpoints:r.entry_endpoints});continue;}
    const c=choice.cycle_state;
    if(!chosenCycles.some(t=>t.state===c)) {
      const boundary=cycleAt[c];
      chosenCycles.push({state:c,root:[...fiveCycle[0],c],boundary_edges:boundary,
        edges:boundary.flatMap(([a,b])=>cycleRelations[a].get(b))});
    }
    chosenPaths.push({root:r.root,status:"EXPLICIT_LOCAL_LIFT",cycle_root:[...fiveCycle[0],c],edges:choice.edges});
  }
  return {schema:"p196-r91-fixed-five-cycle-sixth-lift-v1",
    scope:"Local prefix-predecessor model only; no full-word, center, tail, or orbit realization.",
    operation:"Extend only supplied full five-row witnesses by one source coefficient and one high carry; compose only saved paths/cycle.",
    fixed_five_edges:fixedEdges.length,five_row_count:acceptedFiveRows.length,
    full_transitions:transitions,cycle_relation:matrix,positive_cycle_states:cycleAt.map((c,i)=>c?i:null).filter(x=>x!==null),
    requested_roots:requestedRoots,chosen_cycles:chosenCycles,chosen_paths:chosenPaths,
    no_new_five_predecessor_queries:true,no_six_graph_expansion:true};
}

function findObstructions(result,input){
  const key=w=>typeof w==="string"?w:w.join(",");
  const edgeRows=new Map();
  for(const t of result.full_transitions) {
    if(!edgeRows.has(t.edge))edgeRows.set(t.edge,[]);
    edgeRows.get(t.edge).push(t);
  }
  function propagate(nodes,init) {
    let states=[...init];const layers=[states];
    for(let i=0;i<nodes.length-1;i++) {
      const rows=edgeRows.get(key(nodes[i])+" -> "+key(nodes[i+1]));
      states=[...new Set(rows.filter(r=>states.includes(r.target[5])).map(r=>r.source[5]))].sort((a,b)=>a-b);
      layers.push(states);
    }
    return layers;
  }
  const all=Array.from({length:19},(_,i)=>i);
  const shortest=[];
  for(const pathName of["cycle","entry"]) {
    const nodes=input[pathName].nodes;
    for(let n=1;n<nodes.length;n++) {
      const hits=[];
      for(let start=0;start+n<nodes.length;start++) {
        const layers=propagate(nodes.slice(start,start+n+1),all);
        if(layers.at(-1).length===0)hits.push({pathName,start,length:n,nodes:nodes.slice(start,start+n+1),layers});
      }
      if(hits.length){shortest.push(...hits);break;}
    }
  }
  return{
    cycle_layers:propagate(input.cycle.nodes,all),
    entry_layers:propagate(input.entry.nodes,all),
    shortest_empty_segments:shortest,
    requested_frontiers:result.requested_roots.map(root=>({
      root,layers:propagate(root[3]===10?input.cycle.nodes:input.entry.nodes,[root[5]])
    }))
  };
}

const inputPath = process.argv[2];
const outputDirectory = process.argv[3];
if (!inputPath || !outputDirectory)
  throw new Error("Usage: node fixed_six_lift.mjs fixed_five_edges.json output-directory");
const input = JSON.parse(fs.readFileSync(inputPath, "utf8"));
const selected = {
  cycle: input.cycle,
  paths: [{root: input.cycle.nodes[0], nodes: [input.cycle.nodes[0]], edges: []}, input.entry]
};
const requested = [
  [1,7,15,10,9,8], [1,7,15,10,9,9],
  [1,7,15,11,4,5], [1,7,15,11,4,6], [1,7,15,11,4,7]
];
const result = fixedSixLift(selected, input.pair_records, requested);
const obstruction = findObstructions(result, input);
fs.mkdirSync(outputDirectory, {recursive: true});
fs.writeFileSync(path.join(outputDirectory, "six_lift_result.json"), JSON.stringify(result) + "\n");
fs.writeFileSync(path.join(outputDirectory, "obstruction_frontiers.json"), JSON.stringify(obstruction, null, 2) + "\n");
