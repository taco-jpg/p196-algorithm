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


const results=[];
for(const w of [6,7]){
 let states=Array.from({length:19},(_,y)=>({y,q:[7,10,8,w,4,y],cuts:[],rows:[[7,10,8,w,4,y]],count:1}));
 const levels=[];
 for(let t=5;t<17;t++){
  const next=new Map();
  for(const s of states)for(const c of [0,1]){
    const q=partial(t,s.q,c);if(q===null)continue;
    const expected=profiles[w][t+1-5];if(!expected.every((v,i)=>q[i]===v))continue;
    const key=JSON.stringify([s.y,q]),n={y:s.y,q,cuts:[...s.cuts,c],rows:[...s.rows,q],count:s.count};
    if(next.has(key))next.get(key).count+=s.count;else next.set(key,n);
  }
  states=[...next.values()];levels.push({phase:t+1,states:states.length,histories:states.reduce((n,s)=>n+s.count,0)});
  if(!states.length)break;
 }
 results.push({w,levels,remaining:states});
}
return{schema:"P196_THIRD8_FIFTH4_NO_TRAP_TEST_V1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN_PROOF",results};
