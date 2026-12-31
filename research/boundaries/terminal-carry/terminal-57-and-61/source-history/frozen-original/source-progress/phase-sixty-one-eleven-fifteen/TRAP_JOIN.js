const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


// Input is DIAGNOSTIC.json from the preceding 352-cell source-only diagnostic.
// Apply existing local predicates only; never regenerate the accepted640 catalogue.
function joinAcceptedTraps(hits){return hits.map(h=>{
 const loA=norm(h.q63,low(63))[1],loB=norm(h.q64,low(64))[1],prev=(h.q64[4]+h.d)%10;
 const reasons=[];
 if(loB===0&&h.d===1&&h.e===1&&prev===0)reasons.push("MovingColumnTrap");
 if(loB===1&&h.d===0&&h.e===0&&prev===9)reasons.push("MovingColumnDualTrap");
 if(loA===0&&h.c===1&&loB===1&&h.d===1&&h.e===1&&prev===0)reasons.push("MovingColumnDeadEnds.HighDeadEnd");
 if(loA===1&&h.c===0&&loB===0&&h.d===0&&h.e===0&&prev===9)reasons.push("MovingColumnDeadEnds.LowDeadEnd");
 return {...h,loA,loB,prev,reasons};
});}
