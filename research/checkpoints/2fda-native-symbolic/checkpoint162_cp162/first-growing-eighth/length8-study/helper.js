function firstGrowingEightStudy(roots,limit) {
 if(roots.some(p=>p.length!==8))throw Error("Only new eight-column inputs allowed");
 const carry=(a,x)=>Math.floor((a+x)/10),low=(a,x)=>(a+x)%10;
 function ng(p,x,y){if(!p.length)return [[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===low(a,x)+low(a,z))for(const tail of ng(p.slice(1),carry(a,x),z))out.push([a,...tail]);return out;}
 function ot(p,prev,x,y){if(!p.length)return [0,1].some(z=>carry(prev,z)===y)?[[]]:[];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&p[0]===low(a,x)+low(prev,z))for(const tail of ot(p.slice(1),a,carry(a,x),z))out.push([a,...tail]);return out;}
 function pred(p){let out=ng(p,0,0).filter(q=>q[0]>0);if(p.length&&p[0]>0&&p[0]<=10){const a=p[0]<=9?p[0]+9:9;out.push(...ot(p.slice(1),a,carry(a,0),1).map(t=>[a,...t]));}return out;}
 const key=p=>p.join(","),queue=roots.map(p=>p.slice()),seen=new Set(queue.map(key)),rows=[];
 let consumed=0;
 while(consumed<queue.length&&rows.length<limit){
  const p=queue[consumed++];if(p.length!==8)throw Error("Width drift");
  const predecessors=pred(p),reflected=p.every((x,i)=>x===p[7-i]);
  rows.push({prefix:p,predecessors,reflected});
  for(const q of predecessors)if(!seen.has(key(q))){seen.add(key(q));queue.push(q);}
 }
 const frontier=queue.slice(consumed),map=new Map(rows.map(r=>[key(r.prefix),r])),state=new Map(),rank=new Map();
 function visit(k){
  if(!map.has(k)||map.get(k).reflected)return null;
  if(state.get(k)===1)return null;
  if(state.get(k)===2)return rank.get(k);
  state.set(k,1);let r=0,closed=true;
  for(const q of map.get(k).predecessors){const n=visit(key(q));if(n===null)closed=false;else r=Math.max(r,n+1);}
  state.set(k,2);rank.set(k,closed?r:null);return closed?r:null;
 }
 const rootRanks=roots.map(p=>({prefix:p,rank:visit(key(p))}));
 return {roots,limit,rows,frontier,rootRanks,reflection_boundaries:rows.filter(r=>r.reflected).map(r=>r.prefix),new_inverse_calls:rows.length,old_six_calls:0,old_seven_calls:0,reused_lost_rows:0,closed_computed_rows:[...rank.entries()].filter(([k,v])=>v!==null).length,definition_source:"c9ba79545ec486297946c418014190f1e6f3a1f0",status:"EXPLORATORY_NEW_EIGHT_COLUMN_DATA_NATIVE_PENDING",qualification:"Only fresh length8 predecessor inputs are computed. Reflected8 rows are open boundary cases. A finite closed rank is preparation data, not an actual196 or kernel result."};
}