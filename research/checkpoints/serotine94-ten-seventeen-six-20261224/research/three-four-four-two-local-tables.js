"use strict";
function inverseLocal(target,growth) {
  let states=[{q:[],low:0,hi:growth,hs:[growth]}];
  for(let i=0;i<target.length;i++) {
    const next=[];
    for(const s of states) for(let q=(i===0?1:0);q<=18;q++) for(let hn=0;hn<=1;hn++) {
      if(Math.floor((q+hn)/10)!==s.hi) continue;
      const emit=growth===0?(q+s.low)%10+(q+hn)%10:
        i===0?1+(q+s.low)%10:(q+s.low)%10+(s.q[i-1]+s.hi)%10;
      if(emit!==target[i]) continue;
      next.push({q:[...s.q,q],low:Math.floor((q+s.low)/10),hi:hn,hs:[...s.hs,hn]});
    }
    states=next;
  }
  return states;
}
const targets=[[3,4,4,2],[12,1,12,9],[12,10,12,9],[6,0,16],[6,5,6,4],[3,0,8],[3,2,13,1]];
const tables=targets.map(target=>({target,nongrowth:inverseLocal(target,0),growth:inverseLocal(target,1)}));
console.log(JSON.stringify(tables,null,2));
