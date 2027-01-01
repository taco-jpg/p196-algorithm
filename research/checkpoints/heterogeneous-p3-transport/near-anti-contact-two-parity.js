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

// Exact aligned v2 contact and two true parity macros, all u>=12,w=u+1.
function antiTrace(u,w){
 let x=source(u,2,w),R=[],N=literal(x.q,x.c),a=1,cal='11000100010001';
 for(let t=0;t<=14;t++){let o=step(x.q,x.c);
  assert(eq(x,fold(N))&&N!==rev(N),'true safe row');
  let def=t>=6?x.q.slice(a).map((v,i)=>[i,v+x.q[x.q.length-1-i]-18]).filter(([i,d])=>d!==0):[];
  R.push({...x,out:o,n:String(N),a,def});
  if(t===14)break;
  assert(o.g===Number(cal[t]),'actual calendar');
  if(t>=6&&o.g&&x.c===null)a++;
  let NN=N+rev(N);assert(eq(fold(NN),{q:o.q,c:o.c}),'true carry image');
  N=NN;x={q:o.q,c:o.c};
 }
 return R;
}
let B=antiTrace(12,13),L=antiTrace(13,13),R=antiTrace(12,14),D=antiTrace(13,14),cuts=[19,65],receipts=[];
for(let t=0;t<14;t++){
 let r=B[t],o=r.out,rr=[];
 for(let k=0;k<2;k++){
  let A=k===0?L:R,i=cuts[k],tile=r.q.slice(i,i+3);
  assert(eq(ins(r.q,i,tile),A[t].q)&&r.c===A[t].c,'source independent pump');
  assert(o.l[i]===o.l[i+3]&&o.h[i]===o.h[i+3]&&(!o.g||o.b[i-1]===o.b[i+2]),'full port loop');
  assert(eq(ins(B[t+1].q,i,B[t+1].q.slice(i,i+3)),A[t+1].q)&&B[t+1].c===A[t+1].c,'same-cut image pump');
  rr.push({tile,port:[o.l[i],o.h[i],o.g?o.b[i-1]:null]})
 }
 receipts.push(rr)
}
let defects=[];
for(let t=0;t<=14;t++){
 let r=B[t],m=r.q.length,i=cuts[0],j=cuts[1],U=r.q.slice(i,i+3),V=r.q.slice(j,j+3);
 assert(eq(ins(ins(r.q,j,V),i,U),D[t].q)&&r.c===D[t].c,'simultaneous independent pumps');
 assert(r.q.slice(0,i).some(x=>x%2===1),'fixed actual safety witness');
 if(t>=6){
  let js=r.a+m-i,Vs=r.q.slice(js,js+3);
  assert(eq(ins(r.q,j,V),ins(r.q,js,Vs)),'insertion can slide to symmetric cut');
  assert(eq(Vs,[...U].reverse().map(x=>18-x)),'complement reflected inserted pairs');
  assert(r.def.every(([k,d])=>Math.min(k,m-r.a-1-k)<3),'bounded strip along chosen macro');
  assert(D[t].def.every(([k,d])=>Math.min(k,D[t].q.length-D[t].a-1-k)<3),'paired pump retains strip');
  defects.push({t,a:r.a,c:r.c,len:m,def:r.def.map(([k,d])=>[Math.min(k,m-r.a-1-k),d])})
 }
}
assert(B[6].a===1&&B[14].a===2&&B[6].q.length-B[6].a===B[14].q.length-B[14].a,'nondepleting core for two parities');
console.log(JSON.stringify({cuts,receipts,defects,calendar:'11000100010001',scope:'all u>=12,w=u+1; exact finite contact and moving guard, no recurrence'}));
