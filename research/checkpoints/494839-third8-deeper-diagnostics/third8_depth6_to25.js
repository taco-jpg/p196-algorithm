const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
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

const depth=6,last=25;
function headDomain(t){const m=t%80;if(m===25)return[6,8];if(m===26)return[12,17];if(m===27)return[9,14];if(m===45)return[4,9];return[leftRows[t%8][Math.floor((t+3)/4)%20]];}
function key(s){return JSON.stringify([s.w,s.x,s.y,s.q,s.prev,s.prevCut]);}
let states=new Map();
for(const w of [6,7])for(let x=0;x<=18;x++)for(let y=0;y<=18;y++){
 const s={w,x,y,q:[7,10,8,w,x,y],prev:null,prevCut:null,count:1,cuts:[],rows:[[7,10,8,w,x,y]]};states.set(key(s),s);
}
const levels=[];
for(let t=5;t<last;t++){
 const next=new Map(),rejected={prefix:0,profile:0,head:0,pair17:0,trap:0};let represented=0;
 for(const s of states.values())for(const c of [0,1]){
   if(s.prev&&trap(t-1,s.prev,s.prevCut,s.q,c)!==null){rejected.trap+=s.count;continue;}
   const q=partial(t,s.q,c);if(q===null){rejected.prefix+=s.count;continue;}
   if(!headDomain(t+1).includes(q[0])){rejected.head+=s.count;continue;}
   const expected=profiles[s.w][t+1-5];
   if(expected&&!expected.every((v,i)=>q[i]===v)){rejected.profile+=s.count;continue;}
   if((t+1===17&&![0,2,5,7].includes(q[1])) || (t+1>=21&&t+1<=24&&q[1]!==({21:5,22:11,23:11,24:3}[t+1]))){rejected.pair17+=s.count;continue;}
   const n={w:s.w,x:s.x,y:s.y,q,prev:s.q,prevCut:c,count:s.count,cuts:[...s.cuts,c],rows:[...s.rows,q]},k=key(n);
   if(next.has(k))next.get(k).count+=s.count;else next.set(k,n);represented+=s.count;
 }
 levels.push({phase:t+1,distinct_states:next.size,represented_histories:represented,rejected,initial_pairs:[...new Set([...next.values()].map(s=>JSON.stringify([s.w,s.x])))].map(JSON.parse)});
 states=next;if(!states.size)break;
}
const final=[...states.values()];
return {schema:"P196_THIRD8_DEPTH6_COMPUTATIONAL_EXPLORATION_V1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN_PROOF",depth,initial_states:722,last,levels,final_states:final.length,represented_histories:final.reduce((a,s)=>a+s.count,0),initial_values:[6,7].map(w=>({w,fifth:[...new Set(final.filter(s=>s.w===w).map(s=>s.x))],sixth:[...new Set(final.filter(s=>s.w===w).map(s=>s.y))]})),endpoint_rows:[...new Set(final.map(s=>JSON.stringify(s.q)))].map(JSON.parse),witnesses:final};
