((input) => {
"use strict";
if(input.schema!==1||input.prior_triples.length!==76||input.third_prefixes.length!==5)throw Error("Exact input scope");
const div10=n=>Math.floor(n/10), mod10=n=>n%10;
function low(p){const r=[0];for(let i=0;i<p.length;i++)r.push(div10(p[i]+r[i]));return r;}
function high(p,a){const r=Array(p.length+1);r[p.length]=a;for(let i=p.length-1;i>=0;i--)r[i]=div10(p[i]+r[i+1]);return r;}
function step(p,a,g){const l=low(p),h=high(p,a);return p.map((x,i)=>mod10(x+l[i])+(g?(i===0?1:mod10(p[i-1]+h[i])):mod10(x+h[i+1])));}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), prefix=(p,s)=>s.every((x,i)=>p[i]===x);
const key=a=>a.join(","), parse=s=>s.split(",").map(Number), sorted=set=>[...set].map(parse).sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
const prior=new Set(input.prior_triples.map(key));
let regression=0;
for(const r of input.regression_examples){
 for(const part of ["incoming","future"]){
  const w=r[part].witness;
  for(let i=0;i<w.cuts.length;i++){
   const g=part==="incoming"||i===3;
   if(!eq(step(w.rows[i],w.cuts[i],g),w.rows[i+1]))throw Error("Pinned nine-column regression");
   regression++;
  }
 }
}
const incoming=new Map(),future=new Map();const incCounts={nine_prefix_assignments:0,matching_same_history_and_prior76:0,new_column_candidates:0,compatible_new_cut_assignments:0,physical_clock_failures:0};
function saveIncoming(quad,count,witness){const k=key(quad);if(!incoming.has(k))incoming.set(k,{assignments:0,witness});incoming.get(k).assignments+=count;}
for(let fam=0;fam<5;fam++)for(let x=0;x<19;x++)for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let mask=0;mask<8;mask++){
 incCounts.nine_prefix_assignments++;
 const ports=[mask&1,(mask>>1)&1,(mask>>2)&1],rows=[[...input.third_prefixes[fam],x,y,z]];
 for(let j=0;j<3;j++)rows.push(step(rows[j],ports[j],true));
 if(!input.grand_prefixes.some(p=>prefix(rows[1],p))||!prefix(rows[2],input.immediate_prefix)||!prefix(rows[3],input.current_prefix)||!prior.has(key(rows[3].slice(6,9))))continue;
 incCounts.matching_same_history_and_prior76++;
 if(ports.some((p,j)=>high(rows[j],p)[0]!==1)){incCounts.physical_clock_failures++;continue;}
 const lows=rows.slice(0,3).map(r=>low(r)[9]);
 for(let w=0;w<19;w++){
  incCounts.new_column_candidates++;
  const tail=[w],allowed=[];let count=1;
  for(let j=0;j<3;j++){
   const opts=[0,1].filter(a=>div10(tail[j]+a)===ports[j]);
   if(opts.length===0){count=0;break;}
   allowed.push(opts);count*=opts.length;
   tail.push(mod10(tail[j]+lows[j])+mod10(rows[j][8]+ports[j]));
  }
  if(count===0)continue;
  incCounts.compatible_new_cut_assignments+=count;
  const grown=rows.map((r,j)=>[...r,tail[j]]);
  const cuts=allowed.map(a=>a[0]);
  for(let j=0;j<3;j++)if(!eq(step(grown[j],cuts[j],true),grown[j+1]))throw Error("Ten-column lift mismatch");
  const quad=grown[3].slice(6,10);
  saveIncoming(quad,count,{family:fam,old_ports:ports,new_cuts:cuts,rows:grown});
 }
}
const futureCounts={assignments:0,small_terminal:0,physical_clock_and_Q_prefix:0};
for(const t of input.prior_triples)for(let u9=0;u9<19;u9++)for(let mask=0;mask<64;mask++){
 futureCounts.assignments++;
 const cuts=Array.from({length:6},(_,i)=>(mask>>i)&1),rows=[[...input.current_prefix,...t,u9]],clock=[];
 for(let i=0;i<6;i++){clock.push(high(rows[i],cuts[i])[0]);rows.push(step(rows[i],cuts[i],i===3));}
 if(!rows[6].every(x=>x<=9))continue;
 futureCounts.small_terminal++;
 if(!eq(clock,[0,0,0,1,0,0])||!prefix(rows[3],[11,2,7]))throw Error("Unexpected relaxed clock/Q prefix survivor");
 futureCounts.physical_clock_and_Q_prefix++;
 const quad=[...t,u9],k=key(quad);
 if(!future.has(k))future.set(k,{assignments:0,correlations:new Set(),full_cut_Q_rows:new Set(),witness:{cuts,rows}});
 const r=future.get(k);r.assignments++;
 r.correlations.add(key([rows[3][6],rows[3][7],rows[3][8],rows[3][9],cuts[0],cuts[1],cuts[2]]));
 r.full_cut_Q_rows.add(key([...rows[3].slice(6,10),...cuts]));
}
const ik=new Set(incoming.keys()),fk=new Set(future.keys()),joint=new Set([...ik].filter(k=>fk.has(k)));
const groups=input.prior_triples.map(t=>({triple:t,U9:sorted(joint).filter(q=>eq(q.slice(0,3),t)).map(q=>q[3])}));
const removed=input.prior_triples.filter(t=>!groups.find(r=>eq(r.triple,t)).U9.length);
const examples=sorted(joint).map(q=>{const k=key(q),f=future.get(k);return{quad:q,incoming:incoming.get(k),future:{assignments:f.assignments,correlations:sorted(f.correlations),full_cut_Q_rows:sorted(f.full_cut_Q_rows),witness:f.witness}};});
return {schema:1,status:"COMPUTATION_ONLY_SAME_HISTORY_U9_EXTENSION",coordinate:"zero-based U9",prefix:input.current_prefix,source_input:input.source,regression_nine_edges:regression,history_counts:incCounts,future_counts:futureCounts,incoming_quads:ik.size,future_quads:fk.size,joint_quads:joint.size,prior_triples:76,retained_triples:76-removed.length,removed_prior_triples:removed,groups,excluded_from_future:sorted(new Set([...fk].filter(k=>!ik.has(k)))),same_prefix_models:examples,physical_model_qualification:"Every listed joint entry joins necessary incoming and future prefixes through the SAME U6/U7/U8/U9 values. It is not a full word or actual196 orbit witness. Source76 remains source-reviewed but uncompiled in this input.",execution:{runtime:"functions.exec JavaScript only",Lean:0,checker:0,provider:0,original_artifact_acquisition:0,ref_actions:0}};
})
