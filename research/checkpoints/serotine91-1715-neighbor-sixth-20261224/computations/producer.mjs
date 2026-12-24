export function extendIncomingSix(fiveRowsByKey,roots) {
 const results=[];
 for(const p of roots){const rr=fiveRowsByKey[p.join(",")].rows,rows=[];
  for(const r of rr)for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
   if(Math.floor((x+b)/10)!==r.back[5])continue;
   const lowNext=Math.floor((x+r.low[5])/10);
   const z=r.carry===0?(x+r.low[5])%10+(x+b)%10:
    (x+r.low[5])%10+(r.source[4]+r.back[5])%10;
   rows.push({target:p.concat(z),source:r.source.concat(x),growth:r.carry,low:r.low.concat(lowNext),back:r.back.concat(b)});
  }
  results.push({prefix:p,input_rows:rr.length,rows,possible_sixth:[...new Set(rows.map(r=>r.target[5]))].sort((a,b)=>a-b)});
 }
 return{status:"COMPUTATIONAL_INCOMING_SIXTH_ONLY",scope:"Necessary local inverse conditions. No future-profile or full-word realization claim.",new_four_queries:0,new_five_queries:0,new_orbit_steps:0,results};
}
