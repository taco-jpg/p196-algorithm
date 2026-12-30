const fs=require('fs'),path=require('path');
const root=__dirname,guard=path.join(root,'S9_EQUAL_FORWARD65_ENTERED.json'),output=path.join(root,'S9_EQUAL_FORWARD65_RESULT.json');
if(fs.existsSync(guard)||fs.existsSync(output))throw Error('Calculation already entered.');
fs.writeFileSync(guard,JSON.stringify({status:'ENTERED',branches:12,inputs:1536})+'\n');
const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const out=[];for(const x of q){out.push((x+c)%10);c=Math.floor((x+c)/10);}return [out,c];}
function leftLow(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm([...r,...r],0)[1])[1];}
function leftHigh(t,j){const r=leftRows[t%8],v=[...r].reverse();return norm(r.slice(j%20).reverse(),norm([...v,...v],0)[1])[1];}
function leftHighDigit(t,j){return(leftRows[t%8][j%20]+leftHigh(t,j+1))%10;}
function step(t,q,c){const k=Math.floor((t+3)/4),lo=norm(q,leftLow(t,k))[0],hi=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>lo[i]+(t%2?hi[i]:(i?hi[i-1]:leftHighDigit(t,k+19)))).slice(t%4===0?1:0);}

function high(q,c,n){return norm(q.slice(n).reverse(),c)[1];}
function selection(z,w,a,c,d,r){
 const el=(((w===10&&a===0)||(w===14&&a===1))&&c===1&&r===4)||(((w===10&&a===1)||(w===15&&a===0))&&c===1&&r===6)||(((w===11&&a===0)||(w===15&&a===1))&&((c===0&&r===7)||(c===1&&r===8)))||(((w===11&&a===1)||(w===16&&a===0))&&c===0&&r===9);
 const tl=(((w===0&&a===1)||(w===5&&a===0))&&c===0&&r===9)||(((w===1&&a===1)||(w===6&&a===0))&&c===1&&r===14)||(((w===2&&a===0)||(w===6&&a===1))&&c===0&&d===0&&r===14);
 const th=(((w===10&&a===0)||(w===14&&a===1))&&r===11+c)||(((w===11&&a===0)||(w===15&&a===1))&&c===1&&r===16)||(((w===11&&a===1)||(w===16&&a===0))&&c===0&&r===16+d);
 return z===11?el:z===12&&(tl||th);
}
const branches=[[3,3,0],[3,5,0],[7,2,0],[7,3,0],[7,4,0],[7,5,0],[3,10,1],[3,11,1],[3,12,1],[7,14,1],[7,16,1],[7,18,1]];
const observations=[];let evaluated=0;
for(const [v,u,beta]of branches){let retained=[];
 const x=u%10+v+Math.floor((u+beta)/10),k=(9+Math.floor(u/10))%10+(u+beta)%10,seed=[8,9,5,10+v,x,k,9];
 for(let mask=0;mask<128;mask++){
  evaluated++;const cs=[beta,...Array.from({length:7},(_,i)=>(mask>>i)&1)],rows=[seed];
  for(let t=57;t<65;t++)rows.push(step(t,rows.at(-1),cs[t-57]));
  if(rows.some(q=>q.some(x=>x>18)))continue;
  const q61=rows[4],q63=rows[6],q64=rows[7],q65=rows[8],z=q61[2],w=q61[3],a=high(q61,cs[4],4),c=high(q63,cs[6],4),d=high(q64,cs[7],4),r=q65[2];
  if(high(q61,cs[4],3)!==1)continue;
  if(!((z===11&&q65[1]===13)||(z===12&&q65[1]===17)))continue;
  if(!selection(z,w,a,c,d,r)||(z===11&&r===9))continue;
  retained.push({mask,cs,rows,selection:[z,w,a,c,d,r]});
 }
 observations.push({v,u,beta,seed,retained_count:retained.length,retained});
}
const result={status:'COMPUTATIONAL_ONLY',evaluated,observations,premises:'New SAME57 seven-column equal-S9-inlet corner continued through65 with seven distinct actual suffix bits; all coefficient bounds; accepted61highcut3/SourceEntry/Selection and eleven-not-nine. Necessary condition only.'};
fs.writeFileSync(output,JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({evaluated,summary:observations.map(({v,u,beta,seed,retained_count})=>({v,u,beta,seed,retained_count}))}));
