const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const rows=[];
for(let w=0;w<=18;w++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
 const r66=step(65,[5,17,16,w],a).slice(0,4),r67=step(66,r66,b).slice(0,4),r68=step(67,r67,c).slice(0,4),r69=step(68,r68,d).slice(0,3);
 if(Math.floor((w+a)/10)===0&&Math.floor((r67[3]+c)/10)===1&&[1,3,5,7].includes(r69[2]))rows.push({w,a,b,c,d,r66,r67,r68,r69});
}
return rows;
