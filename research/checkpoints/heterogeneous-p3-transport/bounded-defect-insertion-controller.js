// Bounded moving-guard insertion controller on a concrete near-anti p3 seed.
// No horizon/width sweep: one deterministic physical trajectory, R=3, guard bound8.
// Positive recurrence would require exact insertion loop through every clock.
const assert=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rev=x=>BigInt([...String(x)].reverse().join(''));
function literal(q,c){let a=q.map(v=>Math.min(9,v)),b=q.map((v,i)=>v-a[i]);return BigInt(a.join('')+(c===null?'':String(c/2))+b.reverse().join(''))}
function fold(n){let a=[...String(n)].map(Number),m=a.length>>1;return {q:a.slice(0,m).map((v,i)=>v+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
function step(q,c){
 let m=q.length,l=[0],h=Array(m+1);for(let i=0;i<m;i++)l.push(+(q[i]+l[i]>=10));h[m]=c===null?l[m]:+(c+l[m]>=10);for(let i=m-1;i>=0;i--)h[i]=+(q[i]+h[i+1]>=10);
 let a=q.map((x,i)=>(x+l[i])%10),b=q.map((x,i)=>(x+h[i+1])%10),g=h[0],center=c===null?null:(c+l[m])%10,y=a.map((v,i)=>v+(g?(i===0?1:b[i-1]):b[i]));
 if(g&&c!==null){y.push(center+b[m-1]);center=null}else if(g)center=b[m-1];
 return {q:y,c:center===null?null:2*center,g,l,h,a,b};
}
function ring(q,g){let n=q.length,l=Array(n),h=Array(n),j=q.findIndex(x=>x!==9);assert(j>=0,'strict anchor');let v=+(q[j]>=10);for(let k=1;k<=n;k++){let i=(j+k)%n;l[i]=v;v=+(q[i]+v>=10)}v=+(q[j]>=10);for(let k=0;k<n;k++){let i=(j-1-k+n)%n;h[(i+1)%n]=v;v=+(q[i]+v>=10);h[i]=v}let a=q.map((x,i)=>(x+l[i])%10),b=q.map((x,i)=>(x+h[(i+1)%n])%10);return a.map((x,i)=>x+b[g?(i+n-1)%n:i])}
function insertedTile(U,i,o){
 let len=U.length,l=[o.l[i]],h=Array(len+1);for(let k=0;k<len;k++)l.push(+(U[k]+l[k]>=10));h[len]=o.h[i];for(let k=len-1;k>=0;k--)h[k]=+(U[k]+h[k+1]>=10);
 if(l[len]!==o.l[i]||h[0]!==o.h[i])return null;
 let a=U.map((x,k)=>(x+l[k])%10),b=U.map((x,k)=>(x+h[k+1])%10);
 if(o.g&&b[len-1]!==o.b[i-1])return null;
 return a.map((x,k)=>x+(o.g?(k===0?o.b[i-1]:b[k-1]):b[k]));
}
function tryRecurrence(old,now,R){
 if(old.c!==now.c||!eq(old.phase,now.phase)||!eq(old.q.slice(old.a),now.q.slice(now.a))||now.a<=old.a)return null;
 let k=now.a-old.a;
 for(let i=1;i<=old.a;i++){
  let U=now.q.slice(i,i+k);
  if(!eq(old.q.slice(0,i).concat(U,old.q.slice(i)),now.q))continue;
  let W=U,ok=true;for(let t=old.t;t<now.t;t++){W=insertedTile(W,i,R[t].o);if(W===null){ok=false;break}}
  if(ok&&eq(W,U))return {start:old.t,end:now.t,cut:i,U,clock:R.slice(old.t,now.t).map(s=>s.o.g).join('')};
 }
 return null;
}
const radius=3,maxGuard=8,r=8;
let q=[1,6,12,...Array.from({length:r},()=>[9,12,6]).flat(),9,5,12],c=null,a=1,phase=[9,12,6],N=literal(q,c),R=[],status=null,trace=[];
for(let t=0;t<=100;t++){
 let f=fold(N);assert(eq(f,{q,c}),'actual numeric row');
 let m=q.length,core=m-a,def=q.slice(a).map((v,i)=>[i,v+q[m-1-i]-18]).filter(x=>x[1]!==0),interior=q.slice(a+radius,m-radius).every((v,i)=>v===phase[(a+radius+i)%3]);
 trace.push({t,a,c,phase,def:def.map(([i,v])=>[Math.min(i,core-1-i),v]),head:q.slice(0,Math.min(a+radius,12)),tail:q.slice(-radius),safe:N!==rev(N)});
 if(N===rev(N)){status={kind:'pal',t};break}
 if(a>maxGuard){status={kind:'guard bound',t,a};break}
 if(def.some(([i,v])=>Math.min(i,core-1-i)>=radius)){status={kind:'defect leaves fixed strip',t,a,interior,def};break}
 let x={t,q:q.slice(),c,a,phase:phase.slice(),o:step(q,c)};
 for(let old of R){let hit=tryRecurrence(old,x,R);if(hit){status={kind:'exact insertion recurrence',...hit,seed:String(N)};break}}
 if(status)break;
 R.push(x);
 let o=x.o,NN=N+rev(N);assert(eq(fold(NN),{q:o.q,c:o.c}),'exact true carry image');
 if(o.g&&c===null)a++;phase=ring(phase,o.g);q=o.q;c=o.c;N=NN;
}
assert(status!==null,'clock cap unknown');
console.log(JSON.stringify({radius,maxGuard,status,trace}));
