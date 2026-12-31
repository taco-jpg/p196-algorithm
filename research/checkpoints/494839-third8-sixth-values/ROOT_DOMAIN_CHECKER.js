function sixthDomain(leftRows){
function norm(q,c){const ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return{ds,c};}
const C={};for(let t=5;t<=21;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rv=r.slice().reverse();const hi=j=>norm(r.slice(j%20).reverse(),norm(rv.concat(rv),0).c).c;C[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).c).c,border:(r[(cut+19)%20]+hi(cut+20))%10};}
function step(t,q,c){const l=norm(q,C[t].lo).ds,h=norm(q.slice().reverse(),c).ds.reverse();const out=l.map((v,i)=>v+(t%2?h[i]:i?h[i-1]:C[t].border));return t%4===0?out.slice(1):out;}
const P={6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[10]]};
P[7]=[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]];
const rigid={18:[1],19:[6],20:[12],21:[9,5]};
const all=[];for(const [w,x]of [[6,1],[6,6],[7,1],[7,5]]){let states=new Map();for(let y=0;y<19;y++){const q=[7,10,8,w,x,y];states.set(y+":"+q.join(","),{y,q,initial:q,rows:[q],cuts:[]});}const levels=[];
for(let t=5;t<21;t++){const next=new Map();let inputs=0,passing=0;for(const s of states.values())for(const c of[0,1]){inputs++;const q=step(t,s.q,c),phase=t+1,ex=P[w][phase-5]||rigid[phase];if(!ex.every((v,i)=>q[i]===v))continue;
if((phase===11&&q[3]>7)||(phase===19&&!(q[1]===7&&[9,14].includes(q[2])))||(phase===20&&!(q[1]===15&&q[2]===9)))continue;
passing++;const k=s.y+":"+q.join(",");if(!next.has(k))next.set(k,{y:s.y,q,initial:s.initial,rows:[...s.rows,q],cuts:[...s.cuts,c]});}
states=next;levels.push({phase:t+1,inputs,passing,states:states.size,sixth_values:[...new Set([...states.values()].map(s=>s.y))].sort((a,b)=>a-b)});}
all.push({pair:[w,x],levels,sixth_values:[...new Set([...states.values()].map(s=>s.y))].sort((a,b)=>a-b),witnesses:[...states.values()]});}
return{schema:"P196_THIRD8_FOUR_PAIRS_SIXTH_DOMAIN_DIAGNOSTIC_V1",status:"COMPUTATIONAL_ONLY",qualification:"Independent boundary bits, unconditional steps, retained phase5..21 prefixes, accepted phase11 fourth bound and phase19/20 triples. Exact actual attachment and Lean verification pending.",branches:all};
}
