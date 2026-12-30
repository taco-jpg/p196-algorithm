function coupleIncoming21ToFuture(d,current,future,leftRows,newBad){
 const expect=(x,m)=>{if(!x)throw Error(m);},key=p=>Array.isArray(p)?p.join(","):[p.V,p.K,p.x,p.y].join(","),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bad=new Set(newBad),norm=(q,c)=>{const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};};
 const inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0).carry).carry;},low=(t,q)=>norm(q,inlet(t)).carry;
 const wanted=new Map(current.incoming_surviving_parameters.map(p=>[key(p),p])),rootIndex=new Map(d.parameters.map((p,i)=>[key(p),i]));
 const stage22=d.early_stages[0],stage23=d.early_stages[1],stage24=d.early_stages[2],out22=new Map(),out23=new Map();
 stage23.edges.forEach((e,i)=>{const k=e[0]+"/"+e[1];expect(!out22.has(k),"unique22");out22.set(k,{target:e[2],edge:i});});stage24.edges.forEach((e,i)=>{const k=e[0]+"/"+e[1];expect(!out23.has(k),"unique23");out23.set(k,{target:e[2],edge:i});});
 const old23=future.baseline_pair_states.odd_levels.find(s=>s.phase===23),new23=future.filtered_pair_states.odd_levels.find(s=>s.phase===23);expect(old23&&new23,"future23");
 const modes={baseline:new Map(),initial_three:new Map(),initial_three_four:new Map(),initial_three_four_future_four:new Map()},records=[];let assignments=0,relevant=0,rawChecks=0,oldRejected=0,threeRejected=0,fourRejected=0,futureFourRejected=0;
 for(let V=0;V<19;V++)for(let a=0;a<19;a++)for(let d0=0;d0<19;d0++)for(let c21=0;c21<2;c21++){
  assignments++;const ell=Math.floor((V+1)/10),H=Math.floor((d0+c21)/10),K=Math.floor((a+H)/10),x=(a+ell)%10+(a+H)%10,y=(d0+Math.floor((a+ell)/10))%10+(d0+c21)%10,p=[V,K,x,y],k=key(p);if(!wanted.has(k))continue;relevant++;
  const Q=[9,5,13,6,8,7,9,13,12,V,a,d0],lo=norm(Q,inlet(21)),hi=norm(Q.slice().reverse(),c21).digits.reverse(),R=lo.digits.map((x,i)=>x+hi[i]),ri=rootIndex.get(k);
  expect(ri!==undefined&&same(R,stage22.states[ri])&&same(R,wanted.get(k).row),"full actual21 output");rawChecks++;
  const lr=low(22,R),witnesses=[];
  for(let c22=0;c22<2;c22++){const e22=out22.get(ri+"/"+c22);if(!e22)continue;const S=stage23.states[e22.target],ls=low(23,S);
   for(let c23=0;c23<2;c23++)for(let c24=0;c24<2;c24++){
    const bit=1<<(2*c23+c24);if(!(old23.masks[e22.target]&bit))continue;
    if(y===9&&lr!==c22&&c23===c22){oldRejected++;continue;}
    const e23=out23.get(e22.target+"/"+c23);expect(e23,"future23 edge");const T=stage24.states[e23.target],lt=low(24,T);
    const threeBad=y===9&&lo.carry!==c21&&c22===c21&&lr===c21&&c23===c21;
    const code=10*(128*lo.carry+64*c21+32*lr+16*c22+8*ls+4*c23+2*lt+c24)+(y+c22)%10,fourBad=bad.has(code),futureFourOK=!!(new23.masks[e22.target]&bit);
    const rec={c22,c23,c24,row23_index:e22.target,row24_index:e23.target,edge22:e22.edge,edge23:e23.edge,code,three_ok:!threeBad,four_ok:!fourBad,future_four_ok:futureFourOK};witnesses.push(rec);
    const witness={V,a,d:d0,c21,...rec};
    if(!modes.baseline.has(k))modes.baseline.set(k,witness);
    if(threeBad){threeRejected++;continue;}if(!modes.initial_three.has(k))modes.initial_three.set(k,witness);
    if(fourBad){fourRejected++;continue;}if(!modes.initial_three_four.has(k))modes.initial_three_four.set(k,witness);
    if(!futureFourOK){futureFourRejected++;continue;}if(!modes.initial_three_four_future_four.has(k))modes.initial_three_four_future_four.set(k,witness);
   }
  }
  records.push({V,a,d:d0,c21,K,x,y,row21:Q,row22_index:ri,low21:lo.carry,low22:lr,witnesses});
 }
 expect(assignments===13718,"complete new preimage domain");expect(same([...modes.baseline.keys()].sort(),[...wanted.keys()].sort()),"exact baseline157");
 const result={};for(const [name,map]of Object.entries(modes)){const live=[...wanted.entries()].filter(([k])=>map.has(k)).map(([,p])=>p),triples=[...new Map(live.map(p=>[[p.V,p.K,p.x].join(","),[p.V,p.K,p.x]])).values()];result[name]={roots:live.length,triples:triples.length,surviving_parameters:live,surviving_triples:triples,excluded_parameters:[...wanted.entries()].filter(([k])=>!map.has(k)).map(([,p])=>p),witnesses:[...map.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.incoming21-future-carry-coupling.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",scope:"New bounded(V,a,d,c21) phase21 preimage relation using existing exact two-column formulas; all actual phase21/22/23/24 carries kept. Earlier20-moving history is overapproximated, not rerun. Width13 for four-row interior use.",counts:{assignments,relevant_preimages:relevant,new_complete_partialRaw21_checks:rawChecks,old_rejections:oldRejected,initial_three_rejections:threeRejected,initial_four_rejections:fourRejected,future_four_rejections:futureFourRejected},modes:result,all_relevant_preimages:records,source20_domain_recomputed:false,saved_future_transition_model_calls:0,Lean_invocations:0};
}