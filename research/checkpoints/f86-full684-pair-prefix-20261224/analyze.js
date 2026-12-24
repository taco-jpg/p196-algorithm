"use strict";
function analyze(input) {
  if(input.period!==684 || input.cuts.join(",")!=="0,1,2" || input.phaseWords.length!==114 || input.frames.length!==76) throw Error("Frozen input mismatch");
  const N=361, period=684, transitionPeriod=228, cuts=[];
  const cell=(t,s)=>input.phaseWords[t%114][s%3];
  const word=(t,s)=>[cell(t,s),cell(t,s+1),cell(t,s+2)];
  const digits=(a,carry)=>a.map(x=>{const z=x+carry;carry=Math.floor(z/10);return z%10;});
  const prefix=(s,t,a,b,c,e)=>{
    const w=word(t,s), p=w.concat([a,b,c]), f=input.frames[t%76];
    const lo=digits(p,Math.floor(w[2]/10));
    const hi=digits(p.slice().reverse(),e).reverse();
    if(f.highLeftLength)hi.unshift((w[2]+Math.floor(w[0]/10))%10);
    const out=lo.map((v,i)=>v+hi[i]);
    const target=word(t+1,s);
    if(f.targetLeftLength)target.unshift(cell(t+1,s+2));
    return target.every((v,i)=>v===out[i])?out.slice(target.length,target.length+2):null;
  };
  let localAssignments=0, bulkControls=0;
  for(const s of input.cuts){
    const graph=[];
    for(let t=0;t<transitionPeriod;t++){
      const layer=[];
      for(let a=0;a<19;a++)for(let b=0;b<19;b++){
        const out=new Set();
        for(let c=0;c<19;c++)for(let e=0;e<2;e++){
          localAssignments++;
          const q=prefix(s,t,a,b,c,e);
          if(q && q.length===2 && q.every(x=>Number.isInteger(x)&&0<=x&&x<19))out.add(19*q[0]+q[1]);
        }
        layer.push(Array.from(out).sort((a,b)=>a-b));
      }
      const u=19*cell(t,s)+cell(t,s+1),v=19*cell(t+1,s)+cell(t+1,s+1);
      if(!layer[u].includes(v))throw Error("Original periodic bulk control failed at "+s+":"+t);
      bulkControls++;
      graph.push(layer);
    }
    const init=Array.from({length:N},(_,i)=>1n<<BigInt(i)), forward=[init];
    for(let t=0;t<period;t++){
      const next=Array(N).fill(0n);
      for(let u=0;u<N;u++)if(forward[t][u])for(const v of graph[t%transitionPeriod][u])next[v]|=forward[t][u];
      forward.push(next);
    }
    const roots=[];for(let i=0;i<N;i++)if(forward[period][i]&(1n<<BigInt(i)))roots.push(i);
    let backward=init;
    const supported=Array(period);
    for(let t=period-1;t>=0;t--){
      const previous=Array(N).fill(0n),states=[];
      for(let u=0;u<N;u++){
        for(const v of graph[t%transitionPeriod][u])previous[u]|=backward[v];
        if(forward[t][u]&previous[u])states.push(u);
      }
      supported[t]=states;backward=previous;
    }
    const nonbulkHeadRows=[];
    for(let t=0;t<period;t++)if(supported[t].some(v=>Math.floor(v/19)!==cell(t,s)))nonbulkHeadRows.push(t);
    cuts.push({cut:s,root_pairs:roots.map(v=>[Math.floor(v/19),v%19]),supported_pairs_by_actual_row:supported.map(row=>row.map(v=>[Math.floor(v/19),v%19])),nonbulk_head_rows:nonbulkHeadRows,all_actual_row_heads_forced_to_bulk:nonbulkHeadRows.length===0,adjacency_unique_edges:graph.reduce((n,g)=>n+g.reduce((m,e)=>m+e.length,0),0)});
  }
  return {schema:"p196-full684-pair-prefix-analysis-v1",status:"COMPLETED_ABSTRACT_CYCLE_SUPPORT",period,transition_table_period:transitionPeriod,independent_actual_rows:684,root_pair_filter:"all361pairs",local_assignments:localAssignments,bulk_positive_controls:bulkControls,cuts,whole_cap_query:false,finite_width_bound_assumed:false,source_width_requirement:3,Lean_compiled:false,P196_resolved:false,limits:["Only the abstract necessary prefix relation is analyzed. Supported prefixes do not construct a complete physical cap.","Actual683-to0 closure is retained; transitions share periodic data but rows are not identified modulo228.","Native computation is not a theorem certificate; formal physical bridge and kernel-checked graph certificates remain required."]};
}
return analyze(input);
