// Exact executable audit; run with Node.js.
console.log(JSON.stringify((function audit(){
const rev=s=>[...s].reverse().join('');
const pad=(x,m)=>String(x).padStart(m,'0');
function seed(q,d,s){return q.map(x=>Math.min(x,9)).join('')+String(d).repeat(s)+q.slice().reverse().map(x=>Math.max(x-9,0)).join('')}
function step(w){return String(BigInt(w)+BigInt(rev(w)))}
function folded(w){return Array.from({length:Math.floor(w.length/2)},(_,i)=>Number(w[i])+Number(w[w.length-1-i]))}
function map(q,d,s){
 const m=q.length,p=10n**BigInt(m), A=BigInt(q.map(x=>Math.min(x,9)).join('')),C=BigInt(q.slice().reverse().map(x=>Math.max(x-9,0)).join(''));
 const S=C+BigInt(rev(pad(A,m))),a=Number(S/p),T=S%p,c=Math.floor(d/5),e=2*d-9*c,H=A+BigInt(rev(pad(C,m)))+BigInt(c),g=Number(H>=p),z=e+a-c;
 let X=String(H),Y=pad(T,m),loss=0;
 if(g){Y=String(z)+Y;loss=1}
 else if(a!==c){X+=String(e);Y=String(z)+Y;loss=2}
 const k=s-loss;
 if(k<1||X.length!==Y.length)throw Error('domain');
 const w=X+String(e).repeat(k)+Y;
 let Q=X.split('').map((x,i)=>Number(x)+Number(Y[Y.length-1-i])),j=0;
 while(Q.length && Q[Q.length-1]===2*e){Q.pop();j++}
 return {q:Q,d:e,s:k+2*j,w,safe:X!==rev(Y),g,a,c,delta:2*j-loss};
}
const assert=(b,msg)=>{if(!b)throw Error(msg)};
let master=0,mergers=0,term=0;
function check(q,d,s){
 const w=seed(q,d,s),v=step(w),b=map(q,d,s);
 assert(v===b.w,'literal mismatch');assert(v.length===w.length+b.g,'width');
 assert(b.safe===(v!==rev(v)),'pal');
 const f=folded(v);assert(JSON.stringify(f)===JSON.stringify([...b.q,...Array(Math.floor(b.s/2)).fill(2*b.d)]),'folded');
 assert(v.length%2===b.s%2 && (!(v.length%2)||Number(v[Math.floor(v.length/2)])===b.d),'center');
 return b;
}
for(let d=1;d<=8;d++)for(let x=1;x<=18;x++)for(let y=-1;y<=18;y++){
 const q=y<0?[x]:[x,y];if(q[q.length-1]===2*d)continue;
 for(const s of [3,4,11,12]){check(q,d,s);master++}
}
for(let d=1;d<=8;d++)for(let u=10;u<=18;u++)for(let r=1;r<=20;r++)for(let s=3;s<=10;s++){
 const c=Math.floor(d/5),e=2*d-9*c,q=[u,...Array(r).fill(2*d),e+(c?0:9)],w=seed(q,d,s),b=check(q,d,s);
 const expected=u===e+9?[e]:[u-9,u+e-9];
 assert(w!==rev(w)&&b.safe&&b.g===1,'merge safety/growth');
 assert(JSON.stringify(b.q)===JSON.stringify(expected)&&b.s===s+2*r+(u===e+9?3:1),'merge equation');mergers++;
}
const trajectories=[];
for(let e=1;e<=8;e++){
 let q=[e],d=e,s=12,rows=[],delta=0,stopped=false;
 for(let t=1;t<=4;t++){
  const b=check(q,d,s);
  rows.push({q,d,next:b.q,next_d:b.d,delta:b.delta,safe:b.safe});
  delta+=b.delta;q=b.q;d=b.d;s=b.s;
  if(!b.safe){stopped=true;term++;break}
 }
 assert(stopped===(e!==8),'termination');
 trajectories.push({e,rows,delta,stopped});
}
return {master,mergers,term,trajectories};
})(),null,2));
