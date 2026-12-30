const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


function port(r,v,k){
 return r===4?v===0&&k===0:
 r===6?[[2,1],[7,0],[3,0],[7,1],[3,1],[8,0],[4,0],[8,1]].some(([w,a])=>w===v&&a===k):
 r===7?[[3,0],[7,1],[3,1],[8,0]].some(([w,a])=>w===v&&a===k):
 r===8?[[9,1],[14,1],[10,0]].some(([w,a])=>w===v&&a===k):false;
}
const hits=[];
for(let x=6;x<=16;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)for(let e=0;e<2;e++){
 const q61=[7,8,11,15,x],q62=step(61,q61,a).slice(0,5),q63=step(62,q62,b).slice(0,5),q64=step(63,q63,c).slice(0,5),q65=step(64,q64,d).slice(0,4);
 if(q65[1]===13&&port(q65[2],q65[3],e))hits.push({x,a,b,c,d,e,q62,q63,q64,q65});
}
return {scope:"New original13 return61[7,8,11,15,x],x6..16;352 cells, accepted Port used as an input filter only.",cases:352,hits};
