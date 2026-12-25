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


export function continueRankFibers(oldFourPacked,baseFive,deltaFive,savedCycle,firstPass) {
 const oldFour=unpack(oldFourPacked).graph;
 for(const [k,rows]of Object.entries(firstPass.new_four_rows))oldFour[k]={rows};
 const original=decodePacked({...baseFive,graph:baseFive.graph.concat(deltaFive.new_graph),queue:baseFive.queue.concat(deltaFive.queue_append)}).graph;
 const cache={...original,...Object.fromEntries(firstPass.new_rows.map(n=>[n.target.join(","),n]))};
 const engine=continueFive22(oldFour,{results:[]},null);
 for(const[k,n]of Object.entries(cache))engine.firstCache[k]=n.rows;
 const created={},queries=[],accessed=new Set(),closed=new Map();
 for(const o of firstPass.outputs)for(const r of o.closed_ranks){
   const k=r.word.join(",");
   if(closed.has(k)&&closed.get(k)!==r.rank)throw Error("saved closed-rank conflict "+k);
   closed.set(k,r.rank);
 }
 const initialClosed=new Set(closed.keys());
 const limits={additional_new_five_rows:4096,total_new_five_rows:5124,depth:160,visits_per_root:16384};
 const roots=[[9,9,0,17,11],[10,8,10,8,17]];
 const known=new Map(),dag=new Map(savedCycle.tail_dag.nodes.map(n=>[n.key,n]));
 for(const k of dag.keys()){
   const route=[k];let cur=k;
   while(dag.get(cur).next!==null){cur=dag.get(cur).next;route.push(cur);}
   known.set(k,{entry:route,cycle:savedCycle.cycle.nodes.slice(),origin:"R91_saved_21_cycle"});
 }
 function getRows(key,depth){
   if(created[key])return created[key].rows;
   if(cache[key]){accessed.add(key);return cache[key].rows;}
   if(queries.length>=limits.additional_new_five_rows)return null;
   const target=key.split(",").map(Number),rows=engine.pred5(target);
   created[key]={target,depth,minimum_admissible_width:engine.minWidth(target),rows,sources:[...new Set(rows.map(r=>r.source.join(",")))]};
   queries.push(key);return rows;
 }
 const bridge=["10,8,10,8,17","9,18,10,7,9","18,18,1,15,3","9,9,0,17,11"];
 const bridgeChecks=[];
 for(let i=0;i+1<bridge.length;i++){
   const rows=getRows(bridge[i],i),ok=!!rows&&rows.some(r=>r.source.join(",")===bridge[i+1]);
   bridgeChecks.push({from:bridge[i],to:bridge[i+1],ok});if(!ok)throw Error("proposed bridge missing "+bridge[i]);
 }
 const preferred={
  "10,8,10,8,17":["9,18,10,7,9"],
  "9,18,10,7,9":["18,18,1,15,3"],
  "18,18,1,15,3":["9,9,0,17,11"],
  "9,9,0,17,11":["4,9,10,8,5"],
  "4,9,10,8,5":["13,5,5,12,2","13,14,14,12,11"]
 };
 preferred["9,9,0,17,11"]=["4,9,10,8,5"];
 preferred["4,9,10,8,5"]=["13,5,5,12,2"];
 preferred["13,5,5,12,2"]=["6,12,12,5,11"];
 preferred["6,12,12,5,11"]=["15,6,15,9,1"];
 preferred["15,6,15,9,1"]=["7,13,7,4,10"];
 preferred["7,13,7,4,10"]=["16,15,1,3,7"];
 preferred["16,15,1,3,7"]=["8,7,10,11,3"];
 preferred["8,7,10,11,3"]=["4,3,15,5,1"];
 preferred["4,3,15,5,1"]=["13,9,5,0,1"];
 preferred["13,9,5,0,1"]=["6,9,12,9,10"];
 preferred["6,9,12,9,10"]=["15,12,18,0,9"];
 preferred["15,12,18,0,9"]=["7,16,8,10,4"];
 preferred["7,16,8,10,4"]=["16,18,9,0,13"];
 preferred["16,18,9,0,13"]=["8,9,4,10,6"];
 preferred["8,9,4,10,6"]=["17,1,3,16,9"];
 preferred["17,1,3,16,9"]=["8,10,11,7,9"];
 preferred["8,10,11,7,9"]=["4,5,5,13,14"];
 preferred["4,5,5,13,14"]=["2,2,12,16,6"];
 preferred["2,2,12,16,6"]=["1,1,6,8,3"];
 preferred["1,1,6,8,3"]=["10,0,6,11,10"];
 preferred["10,0,6,11,10"]=["9,10,5,6,4"];
 preferred["9,10,5,6,4"]=["18,1,4,11,2"];
 preferred["18,1,4,11,2"]=["9,0,12,5,1"];
 preferred["9,0,12,5,1"]=["4,10,5,12,10"];
 preferred["4,10,5,12,10"]=["2,5,2,16,4"];
 preferred["2,5,2,16,4"]=["1,2,11,7,12"];
 preferred["1,2,11,7,12"]=["10,1,9,17,4"];
 preferred["10,1,9,17,4"]=["9,11,7,9,14"];
 preferred["9,11,7,9,14"]=["18,2,5,4,9"];
 preferred["18,2,5,4,9"]=["9,1,2,12,4"];
 preferred["9,1,2,12,4"]=["4,10,10,15,11"];
 preferred["4,10,10,15,11"]=["2,5,5,7,15"];
 preferred["2,5,5,7,15"]=["11,3,2,5,9"];
 preferred["11,3,2,5,9"]=["5,11,10,12,9"];
 preferred["5,11,10,12,9"]=["14,6,4,8,1"];
 preferred["14,6,4,8,1"]=["7,3,2,4,0"];
 preferred["7,3,2,4,0"]=["3,11,10,11,9"];
 preferred["3,11,10,11,9"]=["12,17,2,18,0"];
 preferred["12,17,2,18,0"]=["6,8,11,8,10"];
 preferred["6,8,11,8,10"]=["15,2,18,9,0"];
 preferred["15,2,18,9,0"]=["7,11,8,9,10"];
 preferred["7,11,8,9,10"]=["16,13,4,5,5"];
 preferred["16,13,4,5,5"]=["8,6,12,2,2"];
 preferred["8,6,12,2,2"]=["4,3,6,1,1"];
 preferred["4,3,6,1,1"]=["2,1,13,0,0"];
 preferred["2,1,13,0,0"]=["1,0,16,9,9"];
 preferred["1,0,16,9,9"]=["10,9,6,3,6"];
 preferred["10,9,6,3,6"]=["5,4,13,1,3"];
 function ordered(key,rows){
   const words=[...new Set(rows.map(r=>r.source.join(",")))],p=preferred[key]||[];
   const growth=k=>Math.max(...rows.filter(r=>r.source.join(",")===k).map(r=>r.carry));
   return words.sort((a,b)=>{
     const ai=p.indexOf(a),bi=p.indexOf(b);
     if(ai>=0||bi>=0)return(ai<0?999:ai)-(bi<0?999:bi);
     if(growth(a)!==growth(b))return growth(b)-growth(a);
     const aa=a.split(",").map(Number),bb=b.split(",").map(Number);
     for(let i=0;i<5;i++)if(aa[i]!==bb[i])return aa[i]-bb[i];
     return 0;
   });
 }
 function edge(p,q){
   const node=created[p]||cache[p],r=node?.rows.find(r=>r.source.join(",")===q);
   if(!r)throw Error("missing frozen edge "+p+" -> "+q);
   return{target:p.split(",").map(Number),...r,origin:created[p]?"continuation_row":firstPass.new_rows.some(n=>n.target.join(",")===p)?"first_pass_row":"R91_saved_row"};
 }
 const outputs=[];
 for(const root of roots){
   const active=new Map(),blocked=new Map(),boundaries=new Map(),stats={visits:0,closed_reuses:0};
   function visit(key,depth,path){
     stats.visits++;
     if(known.has(key)){const k=known.get(key);return{status:"CYCLE",entry:path.concat(k.entry),cycle:k.cycle.slice(),origin:k.origin};}
     if(active.has(key)){const j=active.get(key);return{status:"CYCLE",entry:path.slice(0,j+1),cycle:path.slice(j).concat(key),origin:"new_reachable_cycle"};}
     if(closed.has(key)){stats.closed_reuses++;return{status:"CLOSED",rank:closed.get(key)};}
     if(blocked.has(key)&&blocked.get(key)<=depth)return{status:"BOUNDARY"};
     if(depth>=limits.depth){boundaries.set(key,"depth_limit");return{status:"BOUNDARY"};}
     if(stats.visits>limits.visits_per_root){boundaries.set(key,"visit_limit");return{status:"BOUNDARY"};}
     if(engine.minWidth(key.split(",").map(Number))===5){boundaries.set(key,"possible_width5");return{status:"BOUNDARY"};}
     const rows=getRows(key,depth);
     if(rows===null){boundaries.set(key,"new_row_limit");return{status:"BOUNDARY"};}
     active.set(key,path.length);
     let rank=0,complete=true;
     for(const q of ordered(key,rows)){
       const r=visit(q,depth+1,path.concat(key));
       if(r.status==="CYCLE"){active.delete(key);return r;}
       if(r.status==="BOUNDARY")complete=false;else rank=Math.max(rank,r.rank+1);
     }
     active.delete(key);
     if(complete){closed.set(key,rank);return{status:"CLOSED",rank};}
     blocked.set(key,Math.min(depth,blocked.get(key)??Infinity));return{status:"BOUNDARY"};
   }
   const r=visit(root.join(","),0,[]);
   const o={root,...r,statistics:stats,boundaries:[...boundaries].map(([k,reason])=>({word:k.split(",").map(Number),reason}))};
   if(r.status==="CYCLE"){
     o.entry_edges=r.entry.slice(0,-1).map((p,i)=>edge(p,r.entry[i+1]));
     o.cycle_edges=r.cycle.slice(0,-1).map((p,i)=>edge(p,r.cycle[i+1]));
     for(let i=0;i<r.entry.length;i++)known.set(r.entry[i],{entry:r.entry.slice(i),cycle:r.cycle.slice(),origin:r.origin});
   }
   outputs.push(o);
 }
 return{schema:"r93-two-rank-fibers-bounded-existing-generator-continuation-v1",status:"COMPUTATIONAL_LOCAL_PREFIX_RELATION_ONLY",claim:8051772778,
  prior_code_git_blob:"b4abcaa69edbb02ee864750410fee54a077fe330",prior_data_git_blob:"f19853f426705e644f6c3a6234235b9aa7d51ec8",additional_prior_ray_data_git_blob:"9f88541909c6aff4fff46dac9fb804bc0cdffca7",
  limits,roots,bridge_checks:bridgeChecks,outputs,new_rows:Object.values(created),additional_new_row_count:queries.length,total_new_row_count:firstPass.new_row_count+queries.length,
  queries_in_order:queries,new_four_rows:Object.fromEntries(Object.entries(engine.fourCache).filter(([k])=>!oldFour[k])),
  new_closed_ranks:[...closed].filter(([k])=>!initialClosed.has(k)).map(([k,rank])=>({word:k.split(",").map(Number),rank})),
  statistics:engine.stats(),saved_rows_accessed:[...accessed],scope:"Existing prefixPredecessors relation only. No physical full-word realization, actual196 membership, orbit evaluation or native Lean execution."};
}
