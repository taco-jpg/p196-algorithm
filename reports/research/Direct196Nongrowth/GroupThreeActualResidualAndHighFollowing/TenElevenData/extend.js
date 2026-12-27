"use strict";
function extend(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const[k,x]of Object.entries(input.sources))if(!same(pin(x.raw),x.pin))throw Error("source pin "+k);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 function actual(q,eta){
  const low=[0],back=Array(10).fill(0);back[9]=eta;
  if(q.length!==9||q.some(x=>!Number.isInteger(x)||x<0||x>18))return null;
  for(const x of q)low.push(Math.floor((x+low[low.length-1])/10));
  for(let i=8;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
  const clock=back[0],next=q.map((x,i)=>(x+low[i])%10+(clock===0?(x+back[i+1])%10:i===0?1:(q[i-1]+back[i])%10));
  if(next.some(x=>x>18))return null;
  return{row:q,low,back,clock,next};
 }
 const rows=[],examples=[],summaries=[];
 for(const exit of input.exits){
  const counts={terminal:0,clocks:0,guards6_7:0,guards0_8:0},fine=new Map(),coarse=new Map();
  for(let f8=0;f8<=18;f8++){
   let states=[{row:[18,16,13,5,17,6,9,exit,f8],trace:[]}];
   for(let stage=0;stage<9;stage++){
    const next=[];
    for(const st of states)for(let eta=0;eta<2;eta++){
     const a=actual(st.row,eta);if(a)next.push({row:a.next,trace:[...st.trace,{name:input.names[stage],...a}]});
    }
    states=next;
   }
   for(const st of states){
    counts.terminal++;const tr=st.trace;
    if(!same(tr.map(x=>x.clock),[1,1,1,0,0,0,1,0,0]))continue;
    counts.clocks++;
    const s=tr[7],t=tr[8],gs=Array.from({length:9},(_,i)=>guard(s.row[i],s.low[i]+s.back[i+1],t.low[i]+t.back[i+1]));
    if(!(gs[6]&&gs[7]))continue;
    counts.guards6_7++;
    const rec={exit,F8:f8,column7:tr.map(x=>x.row[7]),column8:tr.map(x=>x.row[8]),
     low8:tr.map(x=>x.low[8]),low9:tr.map(x=>x.low[9]),back8:tr.map(x=>x.back[8]),back9:tr.map(x=>x.back[9]),
     S7:s.row[7],S8:s.row[8],guards:gs,all_known_guards:gs.every(Boolean)};
    const coarseKey=JSON.stringify([f8,rec.column7,rec.column8,rec.back8,gs]);
    if(!coarse.has(coarseKey))coarse.set(coarseKey,rec);
    if(gs.every(Boolean)){
     counts.guards0_8++;
     const key=JSON.stringify([f8,rec.column7,rec.column8,rec.low8,rec.low9,rec.back8,rec.back9]);
     if(!fine.has(key))fine.set(key,rec);
    }
   }
  }
  const survivors=[...fine.values()],values=i=>[...new Set(survivors.map(x=>x.column8[i]))].sort((a,b)=>a-b);
  const correlations=[...new Map(survivors.map(x=>[JSON.stringify([x.F8,x.column7[6],x.S7,x.S8]),[x.F8,x.column7[6],x.S7,x.S8]])).values()].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
  summaries.push({exit,counts,unique_guards6_7:coarse.size,unique_all_known_guards:survivors.length,F8_survivors:values(0),
   S7_survivors:[...new Set(survivors.map(x=>x.S7))].sort((a,b)=>a-b),S8_survivors:[...new Set(survivors.map(x=>x.S8))].sort((a,b)=>a-b),
   correlations_F8_Q7_S7_S8:correlations});
  rows.push(...survivors);if(survivors.length)examples.push(survivors[0]);
 }
 return{schema:"p196-ten-eleven-column-eight-extension-v1",status:"DATA_ONLY_NECESSARY_PREFIX_OVERAPPROXIMATION",
 scope:input.scope,old_case_summaries:input.old_case_summaries,source_pins:Object.fromEntries(Object.entries(input.sources).map(([k,x])=>[k,x.pin])),
 summaries,all_surviving_carry_windows:rows,example_windows:examples,
 qualifications:["Only F7=10 and11 are extended by one column; the historical census/producer is not executed.",
 "Every row uses the actual column and reflected-carry recurrences, but the exposed reflected9 bits remain independent.",
 "All coefficients in the window are bounded0..18; symmetry, full-width completion, actual196 ancestry and later guards are not asserted.",
 "Survival is necessary local compatibility only and cannot establish occurrence. An empty result would require a separate ordinary Lean proof.",
 "The exact full2 F13 obstruction is separate and is not rerun."],native_stages:0};
}
