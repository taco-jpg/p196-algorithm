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


export function continueSingleRay(oldFourPacked,baseFive,deltaFive,priorRows,priorFour,closedRanks,acceptedRankNodes,stem){
 const oldFour=unpack(oldFourPacked).graph;
 for(const[k,rows]of Object.entries(priorFour))oldFour[k]={rows};
 const original=decodePacked({...baseFive,graph:baseFive.graph.concat(deltaFive.new_graph),queue:baseFive.queue.concat(deltaFive.queue_append)}).graph;
 const prior=Object.fromEntries(priorRows.map(n=>[n.target.join(","),n]));
 const cache={...original,...prior},engine=continueFive22(oldFour,{results:[]},null);
 for(const[k,n]of Object.entries(cache))engine.firstCache[k]=n.rows;
 const closed=new Map(closedRanks.map(x=>[x.word.join(","),x.rank]));
 const accepted=new Map(acceptedRankNodes.map(x=>[x.word.join(","),x.rank]));
 const cycleEntries=new Set(["1,7,15,10,6","1,7,15,10,7","1,7,15,10,8","1,7,15,10,9","1,7,15,11,4","1,7,15,11,5","1,7,15,11,6","1,7,15,11,7","1,7,15,11,8"]);
 const limits={new_current_row_queries:32,additional_path_edges:128};
 const path=stem.slice(),newRows=[],decisions=[],chosenEdges=[],usedCached=new Set(),newBy={};
 function numericCompare(a,b){const aa=a.split(",").map(Number),bb=b.split(",").map(Number);for(let i=0;i<5;i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return 0;}
 function fullRow(key){
  const n=newBy[key]||cache[key];
  if(n){usedCached.add(key);return n;}
  if(newRows.length>=limits.new_current_row_queries)return null;
  const target=key.split(",").map(Number),rows=engine.pred5(target);
  const made={target,rows,sources:[...new Set(rows.map(r=>r.source.join(",")))],minimum_admissible_width:engine.minWidth(target)};
  newRows.push(made);newBy[key]=made;return made;
 }
 let outcome=null;
 for(let step=0;step<=limits.additional_path_edges;step++){
  const key=path.at(-1),first=path.indexOf(key);
  if(first<path.length-1){outcome={status:"NEW_REACHABLE_CYCLE",entry:path.slice(0,first+1),cycle:path.slice(first)};break;}
  if(cycleEntries.has(key)){outcome={status:"ACCEPTED_CYCLE_ENTRY",entry:path.slice(),accepted_entry:key};break;}
  if(accepted.has(key)){outcome={status:"ACCEPTED_RANK_ROW",path:path.slice(),word:key,rank:accepted.get(key)};break;}
  if(closed.has(key)){outcome={status:"SAVED_CLOSED_ROW",path:path.slice(),word:key,partial_rank:closed.get(key)};break;}
  if(step===limits.additional_path_edges){outcome={status:"PATH_EDGE_CAP",path:path.slice(),word:key};break;}
  const n=fullRow(key);
  if(!n){outcome={status:"NEW_QUERY_CAP",path:path.slice(),word:key};break;}
  if(n.sources.length===0){outcome={status:"EMPTY_COMPLETE_ROW",path:path.slice(),word:key};break;}
  const words=n.sources.slice(),grow=k=>Math.max(...n.rows.filter(r=>r.source.join(",")===k).map(r=>r.carry));
  const repeated=words.filter(k=>path.includes(k)).sort((a,b)=>path.indexOf(a)-path.indexOf(b)||numericCompare(a,b));
  const cyc=words.filter(k=>cycleEntries.has(k)).sort(numericCompare);
  const open=words.filter(k=>!closed.has(k)&&!accepted.has(k)).sort((a,b)=>grow(b)-grow(a)||numericCompare(a,b));
  let selected,reason;
  if(repeated.length){selected=repeated[0];reason="already_on_path";}
  else if(cyc.length){selected=cyc[0];reason="accepted_cycle_entry";}
  else if(open.length){selected=open[0];reason="unclosed_growth_first_numeric_lex";}
  else{selected=words.slice().sort(numericCompare)[0];reason="all_sources_known_closed_numeric_lex";}
  const alternatives=words.map(k=>({word:k.split(",").map(Number),selected:k===selected,growths:[...new Set(n.rows.filter(r=>r.source.join(",")===k).map(r=>r.carry))],already_on_path:path.includes(k),accepted_cycle_entry:cycleEntries.has(k),accepted_rank:accepted.get(k)??null,saved_closed_rank:closed.get(k)??null}));
  const port=n.rows.find(r=>r.source.join(",")===selected);
  decisions.push({target:n.target,reason,selected:selected.split(",").map(Number),alternatives});
  chosenEdges.push({target:n.target,...port});path.push(selected);
 }
 const stemEdges=stem.slice(0,-1).map((p,i)=>{const row=cache[p],r=row?.rows.find(r=>r.source.join(",")===stem[i+1]);if(!r)throw Error("missing saved stem "+i);return{target:p.split(",").map(Number),...r};});
 return{schema:"r93-exact-single-ray-continuation-v1",status:"COMPUTATIONAL_PREFIX_RELATION_ONLY",owner:"R93",claim:8051772778,limits,stem,stem_edges:stemEdges,complete_path:path,
  additional_edges:path.length-stem.length,new_current_row_queries:newRows.length,new_rows:newRows,
  new_four_rows:Object.fromEntries(Object.entries(engine.fourCache).filter(([k])=>!oldFour[k])),
  decisions,chosen_edges:chosenEdges,used_cached_rows:[...usedCached],outcome,statistics:engine.stats(),
  no_backtracking:true,no_sibling_queries:true,
  selection_rule:"Repeated path word first, then accepted cycle entry, otherwise an unclosed source with growth1 before growth0 and numeric lexicographic order. If none is unclosed, select the numeric-first closed source and stop.",
  scope:"One existing-prefix inverse ray. No actual whole-word realization, orbit membership, native process, ref mutation or broad graph census."};
}
