function norm(q,c){const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};}
function low(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm(r.concat(r),0).carry).carry;}
function high(t,j){const r=leftRows[t%8],z=r.slice().reverse();return norm(r.slice(j%20).reverse(),norm(z.concat(z),0).carry).carry;}
function highDigit(t,j){return(leftRows[t%8][j%20]+high(t,j+1))%10;}
function partial(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,low(t,cut)).digits,hr=norm(q.slice().reverse(),c);
if(hr.carry!==high(t,cut))return null;
const hi=hr.digits.reverse(),raw=lo.map((v,i)=>v+(t%2===1?hi[i]:i===0?highDigit(t,cut+19):hi[i-1]));
if(t%4===0){if(raw[0]!==leftRows[(t+1)%8][cut%20])return null;return raw.slice(1);}return raw;}
function carry(q,c,i){return norm(q.slice(i).reverse(),c).carry;}
function trap(t,q,c,next,d){if(t%4!==2)return null;for(let i=1;i<=Math.min(q.length,next.length);i++){
 const l=norm(q.slice(0,i),low(t,Math.floor((t+3)/4))).carry,h=carry(q,c,i),hn=carry(next,d,i),p=(q[i-1]+h)%10;
 if(l===0&&h===1&&hn===1&&p===0)return i;
}return null;}

const profiles={
5:[[7,10,8,5],[15,0,17,11],[10,6,8,10],[1,13,17,1],[5,12,9],[11,5,0],[1,7,5],[3,14,10],[8,6],[17,12],[8,11],[17,2],[10]],
6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],
7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};



function step(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,low(t,cut)).digits,hi=norm(q.slice().reverse(),c).digits.reverse();const raw=lo.map((v,i)=>v+(t%2===1?hi[i]:i===0?highDigit(t,cut+19):hi[i-1]));return t%4===0?raw.slice(1):raw;}
const prefix=profiles[7],seams=new Map();let inputs=0,accepted=0;
for(let y=0;y<19;y++)for(let bits=0;bits<256;bits++){
 inputs++;let q=[7,10,8,7,2,y],ok=true;const cuts=[],rows=[q];
 for(let t=5;t<13;t++){const c=(bits>>(t-5))&1;cuts.push(c);q=step(t,q,c);rows.push(q);const exp=prefix[t+1-5];if(!exp.every((v,i)=>q[i]===v)){ok=false;break;}}
 if(ok){accepted++;const key=JSON.stringify(q);if(!seams.has(key))seams.set(key,{q,count:0,witness:{y,cuts,rows}});seams.get(key).count++;}
}
return {schema:"P196_THIRD8_SEVEN_FIFTH2_SEAM_DIAGNOSTIC_V1",status:"COMPUTATIONAL_ONLY",inputs,accepted,seams:[...seams.values()]};