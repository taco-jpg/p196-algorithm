// R93: exactly32 absent named-cycle five-prefix target rows.
// Existing19-source/two-carry helpers copied byte-for-byte from023a39f2.
// Literal prefixPredecessors recurrence below mirrors accepted c9ba7954.
// No cached five-prefix target is evaluated; no further missing target is expanded.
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



const ASSIGNED_TARGETS=[[10,3,2,7,17],[10,3,2,16,8],[10,3,2,16,17],[10,3,11,7,8],[10,3,11,7,17],[10,3,11,16,8],[10,3,11,16,17],[10,12,2,7,8],[10,12,2,7,17],[10,12,2,16,8],[10,12,2,16,17],[10,12,11,7,8],[10,12,11,7,17],[10,12,11,16,8],[10,12,11,16,17],[10,4,12,7,12],[10,4,12,16,3],[10,4,12,16,12],[10,13,3,7,3],[10,13,3,7,12],[10,13,3,16,3],[10,13,3,16,12],[10,13,12,7,3],[10,13,12,7,12],[10,13,12,16,3],[10,13,12,16,12],[5,2,6,3,11],[9,14,7,0,12],[9,14,16,0,3],[9,14,16,0,12],[9,14,16,9,12],[1,4,5,14,14]];
const wordCode0=p=>p.reduce((a,d)=>19*a+d,0);
const packBits=a=>a.reduce((v,b,i)=>v+(b<<i),0);
export function evaluateAssigned32(savedPackedRows, knownFour){
  if(savedPackedRows.length!==28325)throw Error("Expected exact saved28325 rows");
  const saved=new Map(savedPackedRows.map(r=>[r[0],r]));
  if(saved.size!==28325)throw Error("Duplicate original targets");
  for(const p of ASSIGNED_TARGETS)if(saved.has(wordCode0(p)))throw Error("Attempt to re-enumerate old target");
  const originalFourKeys=new Set(Object.keys(knownFour));
  const oldFour=Object.fromEntries(Object.entries(knownFour).map(([k,rows])=>[k,{rows}]));
  const engine=continueFive22(oldFour,{results:[]},null);
  const noMemo=new Map(),overMemo=new Map();
  function noOverflowPred(p,x,y){
    const key=p.join(",")+"|"+x+"|"+y;if(noMemo.has(key))return noMemo.get(key);
    const out=[];
    if(!p.length)out.push([]);
    else for(let a=0;a<19;a++)for(let z=0;z<2;z++)
      if(Math.floor((a+z)/10)===y&&p[0]===(a+x)%10+(a+z)%10)
        for(const s of noOverflowPred(p.slice(1),Math.floor((a+x)/10),z))out.push([a,...s]);
    noMemo.set(key,out);return out;
  }
  function overflowTailPred(p,prev,x,y){
    const key=p.join(",")+"|"+prev+"|"+x+"|"+y;if(overMemo.has(key))return overMemo.get(key);
    const out=[];
    if(!p.length){if([0,1].some(z=>Math.floor((prev+z)/10)===y))out.push([]);}
    else for(let a=0;a<19;a++)for(let z=0;z<2;z++)
      if(Math.floor((prev+z)/10)===y&&p[0]===(a+x)%10+(prev+z)%10)
        for(const s of overflowTailPred(p.slice(1),a,Math.floor((a+x)/10),z))out.push([a,...s]);
    overMemo.set(key,out);return out;
  }
  function prefixPredecessors(p){
    const no=noOverflowPred(p,0,0).filter(s=>(s[0]??0)>0),v=p[0];
    if(!(v>0&&v<=10))return no;
    const a=v<=9?v+9:9;
    return no.concat(overflowTailPred(p.slice(1),a,Math.floor(a/10),1).map(s=>[a,...s]));
  }
  const sortedKeys=rows=>[...new Set(rows.map(p=>p.join(",")))].sort();
  let portChecks=0;
  const newRows=ASSIGNED_TARGETS.map(target=>{
    const ports=engine.pred5(target),exact=prefixPredecessors(target);
    if(JSON.stringify(sortedKeys(ports.map(p=>p.source)))!==JSON.stringify(sortedKeys(exact)))
      throw Error("Literal Lean recurrence/complete-port mismatch "+target);
    const seenPorts=new Set();
    for(const r of ports){
      const k=JSON.stringify(r);if(seenPorts.has(k))throw Error("Repeated identical port");seenPorts.add(k);
      if(r.source.length!==5||r.low.length!==6||r.back.length!==6||r.source[0]<=0||
         r.low[0]!==0||r.back[0]!==r.carry||![0,1].includes(r.carry)||
         !r.source.every(v=>Number.isInteger(v)&&0<=v&&v<=18)||
         !r.low.concat(r.back).every(v=>v===0||v===1))throw Error("Port boundary");
      for(let i=0;i<5;i++){
        const a=r.source[i],b=r.back[i+1],x=r.low[i];
        if(Math.floor((a+b)/10)!==r.back[i]||Math.floor((a+x)/10)!==r.low[i+1])throw Error("Carry recurrence");
        const out=r.carry===0?(a+x)%10+(a+b)%10:i===0?1+a%10:(a+x)%10+(r.source[i-1]+r.back[i])%10;
        if(out!==target[i])throw Error("Emission recurrence");portChecks++;
      }
    }
    return {target,target_code:wordCode0(target),minimum_admissible_width:engine.minWidth(target),
      ports,exact_prefix_predecessors:exact,unique_sources:[...new Set(exact.map(p=>p.join(",")))].map(k=>k.split(",").map(Number))};
  });
  const stats=engine.stats();if(stats.newFiveQueries!==32||stats.reusedFirstFiveQueries!==0)throw Error("Five query scope");
  return {schema:"r93-exact32-cycle-exit-expansion-v1",status:"COMPUTED_LEAN_SOURCE_PENDING",
    assigned_targets:ASSIGNED_TARGETS,original_five_rows_reenumerated:0,distinct_new_five_targets:32,
    full_carry_port_evaluations:32,literal_lean_recurrence_evaluations:32,new_rows:newRows,
    internal_four_cache_misses:Object.fromEntries(Object.entries(engine.fourCache).filter(([k])=>!originalFourKeys.has(k))),
    statistics:{...stats,literal_noOverflow_memo_states:noMemo.size,literal_overflowTail_memo_states:overMemo.size,
      complete_ports:newRows.reduce((n,r)=>n+r.ports.length,0),verified_port_column_recurrences:portChecks},
    additional_five_frontiers_expanded:0,
    scope:"Complete local prefixPredecessors rows only; no full-word realization or actual196 exclusion."};
}
