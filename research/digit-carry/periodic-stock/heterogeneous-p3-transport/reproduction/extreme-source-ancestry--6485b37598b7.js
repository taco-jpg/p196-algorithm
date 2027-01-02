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

function ext(k,l){return {q:[18,...rep([1,7,2,8,0,9],k),1,7,2,8,9,9,10,7,2,...rep([8,0,9,1,7,2],l),8,0,9],c:null}}
function et(k,l){
 let x=ext(k,l),N=literal(x.q,x.c),R=[];
 for(let t=0;t<4;t++){let o=step(x.q,x.c),NN=N+rev(N);assert(eq(x,fold(N))&&eq({q:o.q,c:o.c},fold(NN))&&N!==rev(N),'true source/carry/safety');R.push({...x,out:o,n:String(N)});x={q:o.q,c:o.c};N=NN}
 R.push({...x,n:String(N)});assert(N!==rev(N),'true endpoint safe');
 let target=[9,...rep([10,8,9],2*k+1),10,18,9,0,8,9,...rep([10,8,9],2*l+1)];
 assert(eq(R[1].q,target)&&R[1].c===18,'true extreme G ancestor');
 assert(eq(R.map(x=>x.c),[null,18,null,16,14])&&R.slice(0,4).map(x=>x.out.g).join('')==='1110','true calendar/centers');
 return R
}
let b=et(2,2),L=et(3,2),R=et(2,3),cuts=[5,27],receipt=[];
for(let t=0;t<4;t++){let row=b[t],o=row.out,rr=[];
 for(let [k,A] of [L,R].entries()){let i=cuts[k],tile=row.q.slice(i,i+6);assert(eq(ins(row.q,i,tile),A[t].q)&&row.c===A[t].c&&o.l[i]===o.l[i+6]&&o.h[i]===o.h[i+6]&&(!o.g||o.b[i-1]===o.b[i+5]),'physical source loop');
 assert(eq(ins(b[t+1].q,i,b[t+1].q.slice(i,i+6)),A[t+1].q)&&b[t+1].c===A[t+1].c,'image loop');rr.push({tile,port:[o.l[i],o.h[i],o.g?o.b[i-1]:null]})}
 receipt.push(rr)
}
assert(b.every(r=>r.q.slice(0,5).some(x=>x%2===1)),'fixed raw mismatch witness');
console.log(JSON.stringify({cuts,receipt,calendar:'1110',centers:[null,18,null,16,14],scope:'all k,l>=2, true one-G ancestry and GGF finite transport',end:b[4].q}));
