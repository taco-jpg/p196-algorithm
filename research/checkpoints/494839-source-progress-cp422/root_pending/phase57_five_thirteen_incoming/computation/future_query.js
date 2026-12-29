const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const hits=[];let tested=0;
for(let x=3;x<=9;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
 tested++;if(Math.floor((x+a)/10)!==0)continue;
 const q57=[8,9,5,13,x],q58=step(57,q57,a).slice(0,5),q59=step(58,q58,b).slice(0,5),q60=step(59,q59,c).slice(0,5),q61=step(60,q60,d).slice(0,4);
 if(!(q61[2]===11&&[10,11,14,15].includes(q61[3])||q61[2]===12&&[10,11,14,16].includes(q61[3])))continue;
 const h57=Math.floor((x+a)/10),h58=Math.floor((q58[4]+b)/10),h59=Math.floor((q59[4]+c)/10),h60=Math.floor((q60[4]+d)/10);
 const traps=[];
 if(norm(q58,low(58))[1]===1&&b===0&&c===0&&(q58[4]+b)%10===9)traps.push("dual58");
 if(norm(q60,low(60))[1]===1&&d===0)traps.push("possible_dual60");
 hits.push({x,a,b,c,d,q58,q59,q60,q61,h57,h58,h59,h60,traps});
}
return {tested,hits};