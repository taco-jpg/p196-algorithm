const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const q54s=[[5,1,6],[5,10,6],[5,1,15]],hits=[];let tested=0;
for(let j=0;j<3;j++)for(let x=0;x<19;x++)for(let p=0;p<19;p++)for(let y=0;y<19;y++)for(let a=0;a<2;a++){
 tested++;const q54=[...q54s[j],x,p,y],q55=step(54,q54,a).slice(0,6);
 if(q55[3]!==14||q55[4]!==11)continue;
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let e=0;e<2;e++){
 if(Math.floor((q55[5]+b)/10)!==0)continue;
 const q56=step(55,q55,b).slice(0,6),q57=step(56,q56,c).slice(0,5);
 if(q57[3]!==13||q57[4]<3||q57[4]>9||Math.floor((q57[4]+e)/10)!==0)continue;
 const low6=norm(q54,low(54))[1],highdigit=(y+a)%10;
 if(low6===1&&a===0&&b===0&&highdigit===9)continue;
 hits.push({j,x,p,y,a,b,c,e,q55,q56,q57,low6,highdigit});
 }
}
return{tested,hits};