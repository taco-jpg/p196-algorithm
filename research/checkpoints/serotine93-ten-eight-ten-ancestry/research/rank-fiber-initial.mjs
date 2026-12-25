// R93 bounded driver for two exact rank fibers.
// Original R91 four-column inverse and five-column extension below are unchanged.
// Generator:2665a588babe5cb22f6913beb91c28a6fb33c161; four codec:e35faec9; five codec:7eafeb0d.
const encodeWord=p=>p.reduce((a,x)=>19*a+x,0);
const decodeWord=n=>{const p=[0,0,0,0];for(let i=3;i>=0;i--){p[i]=n%19;n=Math.floor(n/19);}return p;};
const bits=a=>a.reduce((n,b,i)=>n+(b<<i),0);
const unpackBits=n=>[0,1,2,3,4].map(i=>(n>>i)&1);
function pack(r){const meta={...r};delete meta.graph;delete meta.queue;return{schema:"p196-r91-lossless-port-graph-v1",meta,nodes:Object.values(r.graph).map(v=>[encodeWord(v.target),v.depth,v.minimum_admissible_width,v.rows.map(x=>[encodeWord(x.source),x.carry,bits(x.low),bits(x.back)])]),queue:r.queue.map(x=>[encodeWord(x.p),x.depth])};}
function unpack(x){const graph={};for(const[id,depth,width,rr]of x.nodes){const target=decodeWord(id),rows=rr.map(([s,carry,l,b])=>({source:decodeWord(s),carry,low:unpackBits(l),back:unpackBits(b)}));const sources=Array.from(new Set(rows.map(z=>z.source.join(","))));graph[target.join(",")]={target,minimum_admissible_width:width,depth,rows,sources};}return{...x.meta,graph,queue:x.queue.map(([id,depth])=>({p:decodeWord(id),depth}))};}

function decodePacked(p) {
const word=id=>{const w=[];for(let i=0;i<5;i++){w.unshift(id%19);id=Math.floor(id/19);}return w;};
const bits=n=>Array.from({length:6},(_,i)=>(n>>i)&1);
const graph=Object.fromEntries(p.graph.map(([id,depth,width,rows])=>{
const target=word(id),rs=rows.map(([s,carry,l,b])=>({source:word(s),carry,low:bits(l),back:bits(b)}));
return[target.join(","),{target,minimum_admissible_width:width,depth,rows:rs,sources:[...new Set(rs.map(r=>r.source.join(",")))]}];}));
const {encoding,...rest}=p;
return{...rest,graph,queue:p.queue.map(([id,depth])=>({p:word(id),depth}))};
}

function predecessors(target) {
  const rows=[];
  for(const growth of [0,1]){
    const visit=(q,low,back)=>{
      const i=q.length;
      if(i===4){rows.push({source:q,carry:growth,low,back});return;}
      for(let x=i===0?1:0;x<=18;x++)for(let nextBack=0;nextBack<=1;nextBack++){
        if(Math.floor((x+nextBack)/10)!==back[i])continue;
        const nextLow=Math.floor((x+low[i])/10);
        const emitted=growth===0?(x+low[i])%10+(x+nextBack)%10:
          i===0?x%10+1:(x+low[i])%10+(q[i-1]+back[i])%10;
        if(emitted===target[i])visit(q.concat(x),low.concat(nextLow),back.concat(nextBack));
      }
    };
    visit([], [0], [growth]);
  }
  return rows;
}

function continueFive22(oldFour,firstFive,prior){
  const fourCache=Object.fromEntries(Object.entries(oldFour).map(([k,v])=>[k,v.rows]));
  let newFourQueries=0,reusedFourQueries=0,reusedFirstFiveQueries=0,newFiveQueries=0;
  const firstCache={};
  for(const r of firstFive.results)for(const x of r.rows){
    const k=x.target.join(",");
    (firstCache[k]??=[]).push({source:x.source,carry:x.growth,low:x.low,back:x.back});
  }
  function minWidth(p){
    for(let n=5;n<=10;n++){
      let ok=true;for(let i=0;i<5;i++){
        const j=n-1-i;
        if(j<5&&p[i]!==p[j])ok=false;
        if(i===j&&p[i]%2!==0)ok=false;
      }
      if(ok)return n;
    }
    throw Error("No finite admissible width");
  }
  function pred5(target){
    const key=target.join(",");
    if(firstCache[key]){reusedFirstFiveQueries++;return firstCache[key];}
    newFiveQueries++;
    const key4=target.slice(0,4).join(",");
    let rr=fourCache[key4];
    if(rr){reusedFourQueries++;}else{rr=predecessors(target.slice(0,4));fourCache[key4]=rr;newFourQueries++;}
    const rows=[];
    for(const r of rr)for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
      if(Math.floor((x+b)/10)!==r.back[4])continue;
      const emitted=r.carry===0?(x+r.low[4])%10+(x+b)%10:
        (x+r.low[4])%10+(r.source[3]+r.back[4])%10;
      if(emitted!==target[4])continue;
      rows.push({source:r.source.concat(x),carry:r.carry,low:r.low.concat(Math.floor((x+r.low[4])/10)),back:r.back.concat(b)});
    }
    return rows;
  }
  return {pred5,minWidth,firstCache,stats:()=>({newFourQueries,reusedFourQueries,reusedFirstFiveQueries,newFiveQueries}),fourCache};
}


export function analyzeRankFibers(oldFourPacked,baseFive,deltaFive,savedCycle) {
  const oldFour=unpack(oldFourPacked).graph;
  const merged=decodePacked({...baseFive,graph:baseFive.graph.concat(deltaFive.new_graph),queue:baseFive.queue.concat(deltaFive.queue_append)});
  const engine=continueFive22(oldFour,{results:[]},null);
  for(const [key,node] of Object.entries(merged.graph)) engine.firstCache[key]=node.rows;
  const cache=merged.graph, created={}, queried=[], accessedSaved=new Set(), edgesUsed=[];
  const roots=[[9,9,0,17,11],[10,8,10,8,17]];
  const limits={new_rows_total:256,new_rows_per_root:128,depth:24,visits_per_root:4096};
  const knownRoute=new Map(), dag=new Map(savedCycle.tail_dag.nodes.map(n=>[n.key,n]));
  for(const key of dag.keys()){
    const route=[key];let cur=key;
    while(dag.get(cur).next!==null){cur=dag.get(cur).next;route.push(cur);}
    knownRoute.set(key,{entry:route,cycle:savedCycle.cycle.nodes.slice(),origin:"R91_saved_21_cycle"});
  }
  function getRows(key,depth,rootStats){
    if(created[key])return created[key].rows;
    if(cache[key]){accessedSaved.add(key);return cache[key].rows;}
    if(queried.length>=limits.new_rows_total||rootStats.new_rows>=limits.new_rows_per_root)return null;
    const word=key.split(",").map(Number),rows=engine.pred5(word);
    created[key]={target:word,depth,minimum_admissible_width:engine.minWidth(word),rows,sources:[...new Set(rows.map(r=>r.source.join(",")))]};
    queried.push(key);rootStats.new_rows++;
    return rows;
  }
  function edge(p,q){
    const node=created[p]||cache[p];
    if(!node)throw Error("edge source row missing "+p);
    const r=node.rows.find(r=>r.source.join(",")===q);
    if(!r)throw Error("edge missing "+p+" -> "+q);
    return {target:p.split(",").map(Number),...r,origin:created[p]?"new_exact_row":"R91_saved_row"};
  }
  const outputs=[];
  for(const w of roots){
    const root=w.join(","), active=new Map(),closed=new Map(),blocked=new Map(),boundaries=new Map();
    const rootStats={new_rows:0,visits:0,cached_visits:0};
    function visit(key,depth,path){
      rootStats.visits++;
      if(knownRoute.has(key)){
        const known=knownRoute.get(key);
        return {status:"CYCLE",entry:path.concat(known.entry),cycle:known.cycle.slice(),origin:known.origin};
      }
      if(active.has(key)){
        const first=active.get(key);
        return {status:"CYCLE",entry:path.slice(0,first+1),cycle:path.slice(first).concat(key),origin:"new_reachable_cycle"};
      }
      if(closed.has(key))return {status:"CLOSED",rank:closed.get(key)};
      if(blocked.has(key)&&blocked.get(key)<=depth)return {status:"BOUNDARY"};
      if(depth>=limits.depth){boundaries.set(key,"depth_limit");return {status:"BOUNDARY"};}
      if(rootStats.visits>limits.visits_per_root){boundaries.set(key,"visit_limit");return {status:"BOUNDARY"};}
      const word=key.split(",").map(Number);
      if(engine.minWidth(word)===5){boundaries.set(key,"possible_width5");return {status:"BOUNDARY"};}
      const rows=getRows(key,depth,rootStats);
      if(rows===null){boundaries.set(key,"new_row_limit");return {status:"BOUNDARY"};}
      if(cache[key])rootStats.cached_visits++;
      active.set(key,path.length);
      let rank=0,complete=true;
      for(const q of [...new Set(rows.map(r=>r.source.join(",")))]){
        const result=visit(q,depth+1,path.concat(key));
        if(result.status==="CYCLE"){active.delete(key);return result;}
        if(result.status==="BOUNDARY")complete=false;
        else rank=Math.max(rank,result.rank+1);
      }
      active.delete(key);
      if(complete){closed.set(key,rank);return {status:"CLOSED",rank};}
      blocked.set(key,Math.min(depth,blocked.get(key)??Infinity));
      return {status:"BOUNDARY"};
    }
    const result=visit(root,0,[]);
    const report={root:w,...result,statistics:rootStats,boundaries:[...boundaries].map(([word,reason])=>({word:word.split(",").map(Number),reason})),closed_ranks:[...closed].map(([word,rank])=>({word:word.split(",").map(Number),rank}))};
    if(result.status==="CYCLE"){
      report.entry_edges=result.entry.slice(0,-1).map((p,i)=>edge(p,result.entry[i+1]));
      report.cycle_edges=result.cycle.slice(0,-1).map((p,i)=>edge(p,result.cycle[i+1]));
      for(let i=0;i<result.entry.length;i++)knownRoute.set(result.entry[i],{entry:result.entry.slice(i),cycle:result.cycle.slice(),origin:result.origin});
    }
    outputs.push(report);
  }
  return {schema:"r93-two-rank-fibers-bounded-existing-generator-v1",status:"COMPUTATIONAL_LOCAL_PREFIX_RELATION_ONLY",claim:8051772778,limits,roots,outputs,new_rows:Object.values(created),new_row_count:queried.length,queries_in_order:queried,new_four_rows:Object.fromEntries(Object.entries(engine.fourCache).filter(([k])=>!oldFour[k])),statistics:engine.stats(),saved_rows_accessed:[...accessedSaved],scope:"Complete existing prefixPredecessors overapproximation. No physical full-word realization, no actual196 membership, no orbit evaluation, no native Lean execution."};
}
