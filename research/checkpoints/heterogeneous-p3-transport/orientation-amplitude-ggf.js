// Exact whole-row oriented p3 tape -> heterogeneous charged amplitude walls by GGF.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ins=(q,i,z)=>q.slice(0,i).concat(z,q.slice(i));
const rev=x=>BigInt([...String(x)].reverse().join(''));
const rep=(x,k)=>Array.from({length:k},()=>x).flat();
function source(u,v,w){return {q:[9,...rep([14,4,9],u),14,16,9,...rep([2,16,9],v-1),2,4,9,...rep([14,4,9],w-1)],c:18}}
function literal(q,c){let a=q.map(v=>Math.min(9,v)),b=q.map((v,i)=>v-a[i]);return BigInt(a.join('')+(c===null?'':String(c/2))+b.reverse().join(''))}
function fold(n){let a=[...String(n)].map(Number),m=a.length>>1;return {q:a.slice(0,m).map((v,i)=>v+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
function step(q,c){
 let m=q.length,l=[0],h=Array(m+1);for(let i=0;i<m;i++)l.push(+(q[i]+l[i]>=10));h[m]=c===null?l[m]:+(c+l[m]>=10);
 for(let i=m-1;i>=0;i--)h[i]=+(q[i]+h[i+1]>=10);
 let a=q.map((x,i)=>(x+l[i])%10),b=q.map((x,i)=>(x+h[i+1])%10),g=h[0],center=c===null?null:(c+l[m])%10,y=a.map((v,i)=>v+(g?(i===0?1:b[i-1]):b[i]));
 if(g&&c!==null){y.push(center+b[m-1]);center=null}else if(g)center=b[m-1];
 return {q:y,c:center===null?null:2*center,g,l,h,a,b};
}
function trace(u,v,w){
 let x=source(u,v,w),N=literal(x.q,x.c),R=[];
 for(let t=0;t<3;t++){assert(eq(x,fold(N))&&N!==rev(N),'true source safe');let out=step(x.q,x.c),NN=N+rev(N);
 assert(eq({q:out.q,c:out.c},fold(NN))&&N!==rev(N),'physical exact next');R.push({...x,out,n:String(N)});
 x={q:out.q,c:out.c};N=NN}
 R.push({...x,n:String(N)});assert(N!==rev(N),'safe end');
 assert(eq(R.map(r=>r.c),[18,null,16,14])&&R.slice(0,3).map(r=>r.out.g).join('')==='110','true clock and center');
 let y=[2,11,8,10,...rep([9,8,10],u-2),9,8,9,18,14,18,18,5,12,...rep([9,6,12],v-3),9,6,13,0,0,4,0,9,10,...rep([9,8,10],w-2),7];
 assert(eq(x.q,y)&&x.c===14,'exact whole endpoint');
 return R;
}
let base=trace(4,4,4),alternates=[trace(5,4,4),trace(4,5,4),trace(4,4,5)],cuts=[4,19,31],receipt=[];
for(let t=0;t<3;t++){
 let r=base[t],s=r.out,rr=[];
 for(let k=0;k<3;k++){
  let i=cuts[k],A=alternates[k],tile=r.q.slice(i,i+3);
  assert(eq(ins(r.q,i,tile),A[t].q)&&r.c===A[t].c,'independent source insertion');
  assert(s.l[i]===s.l[i+3]&&s.h[i]===s.h[i+3]&&(!s.g||s.b[i-1]===s.b[i+2]),'exact full cut loop');
  assert(eq(ins(base[t+1].q,i,base[t+1].q.slice(i,i+3)),A[t+1].q)&&base[t+1].c===A[t+1].c,'same-cut image insertion');
  rr.push({cut:i,tile,port:[s.l[i],s.h[i],s.g?s.b[i-1]:null]})
 }
 receipt.push(rr);
}
assert(base.every(r=>r.q.slice(0,4).some(x=>x%2===1)),'all odd raw witnesses before first cut');
console.log(JSON.stringify({cuts,receipt,calendar:'110',centers:[18,null,16,14],scope:'u,v,w>=4, exact all-parameter finite macro, no recurrence',base:base.map(({q,c})=>({q,c}))}));

// One focused reciprocal body-pair graph, then single shortest whole candidate.
function ring(q,g){let n=q.length,l=Array(n),h=Array(n),j=q.findIndex(x=>x!==9);assert(j>=0,'strict anchor');let v=+(q[j]>=10);
 for(let k=1;k<=n;k++){let i=(j+k)%n;l[i]=v;v=+(q[i]+v>=10)}
 v=+(q[j]>=10);for(let k=0;k<n;k++){let i=(j-1-k+n)%n;h[(i+1)%n]=v;v=+(q[i]+v>=10);h[i]=v}
 let a=q.map((x,i)=>(x+l[i])%10),b=q.map((x,i)=>(x+h[(i+1)%n])%10);return a.map((x,i)=>x+b[g?(i+n-1)%n:i])
}
let start=[[9,8,10],[9,6,12]],target=[[14,4,9],[2,16,9]],state=start;
for(let g of [0,0,1])state=state.map(x=>ring(x,g));
assert(eq(state,[[12,6,9],[0,18,9]]),'actual forced FFG pair');
let key=x=>JSON.stringify(x),S=new Map([[key(state),{x:state,w:''}]]),Q=[state],edges=0;
for(let i=0;i<Q.length;i++){let x=Q[i],w=S.get(key(x)).w;for(let g of [0,1]){let y=x.map(z=>ring(z,g)),k=key(y);edges++;if(!S.has(k)){S.set(k,{x:y,w:w+g});Q.push(y)}}}
let shortest=S.get(key(target)).w;assert(Q.length===240&&edges===480&&shortest==='00001011','complete exact shortest pair graph');
let cal='110001'+shortest,X=source(12,12,12),N=literal(X.q,X.c),sc=[];
for(let t=0;t<cal.length;t++){
 let NN=N+rev(N),g=String(NN).length-String(N).length;
 assert(N!==rev(N),'literal safety');
 sc.push({t,g,expected:Number(cal[t]),head:fold(N).q.slice(0,5),c:fold(N).c});
 if(g!==Number(cal[t])){assert(t===9&&g===1&&cal[t]==='0'&&eq(fold(N).q.slice(0,5),[10,13,2,2,2]),'specified mismatch');break;}
 N=NN;
}
assert(sc.length===10,'no extended candidate');
console.log(JSON.stringify({pairStates:Q.length,edges,shortest,cal,sc,scope:'only shortest exact body-phase clock fails actual head; other calendars not tested'}));
