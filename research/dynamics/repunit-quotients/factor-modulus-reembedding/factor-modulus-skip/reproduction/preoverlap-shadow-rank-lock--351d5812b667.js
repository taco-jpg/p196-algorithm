// Exact folded G-shadow rank-lock diagnostics, no trajectory beyond selected event.
const assert=(x,m)=>{if(!x)throw Error(m)};
const rev=x=>BigInt([...String(x)].reverse().join(''));
const digits=x=>[...String(x)].map(Number);
const folded=x=>{let a=digits(x),m=Math.floor(a.length/2);return {q:a.slice(0,m).map((v,i)=>v+a[a.length-1-i]),c:a.length%2?2*a[m]:null}};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pow=(p)=>10n**BigInt(p);
const parse=(s,Q)=>[...s].reduce((a,b)=>a*Q+BigInt(b),0n);
function shadow(x){
  let a=digits(x),f=folded(x),q=f.q,m=q.length,C=[0];
  for(let i=0;i<a.length;i++)C.push(Math.floor((a[i]+a[a.length-1-i]+C[i])/10));
  assert(C[a.length]===1,'true G');
  let z=q.map((v,i)=>v-10*C[a.length-i]+C[i+1]);
  assert(z.every(v=>v>=-1&&v<=10),'z range');
  return z;
}
function check(A,p,r){
  assert(A.startsWith('10') && [...A].reverse().map(x=>x==='1'?'0':'1').join('')===A,'anti A');
  let Q=pow(p),L=A.length,W=A+'1'.repeat(r),V=W+[...W].reverse().join(''),m=(L+2*r)*p,d=(L+1)*p,P=pow(m);
  let Delta=BigInt('2'+'4'.repeat(p/2-1)+'5'.repeat(p/2-1)+'8');
  let delta=String(Delta-1n),alpha=[...delta].reverse().join('');
  let runs=W.match(/1+|0+/g);
  let K='';
  for(let i=0;i<runs.length;i+=2){
    K+=delta;
    if(i+1<runs.length)K+='9'.repeat(p*(runs[i].length-1))+alpha+'0'.repeat(p*(runs[i+1].length-1));
  }
  assert(K.length===d && [...K].reverse().map(x=>9-Number(x)).join('')===K,'anti cap');
  let N0=(Q-1n)*(Delta*parse(W,Q)*Q**BigInt(W.length)+1n);
  assert(String(N0).length===m+d && N0!==rev(N0),'true singleton width');
  assert(eq(shadow(N0),[...K,...'9'.repeat((m-d)/2)].map(Number)),'singleton shadow');
  let q=Array(d);
  for(let i=0;i<d/2;i++){
    let z=Number(K[i]);
    q[i]=z===0?0:z===9?18:z+9;
    q[d-1-i]=18-q[i];
  }
  let dd=Array(d).fill(0);
  for(let i=0;i<d/2;i++){
    let a=q[i]-9;dd[i]=Math.max(a,0);dd[d-1-i]=Math.max(-a,0);
  }
  let D=BigInt(dd.join(''));
  // D residue is not needed for common future. Choose equal-pair shifts to attain residue1 when possible.
  let shift=Number(5n*((1n-D%9n+9n)%9n)%9n);
  for(let i=0;i<d/2&&shift!==0;i++){
    let a=Math.min(shift,9-Math.max(dd[i],dd[d-1-i]));
    dd[i]+=a;dd[d-1-i]+=a;shift-=a;
  }
  D=BigInt(dd.join(''));assert(shift===0&&D%9n===1n,'residue gate');
  let N=(P-1n)*(D+1n),g=N+rev(N),g0=N0+rev(N0);
  assert(String(N).length===m+d && N!==rev(N) && g!==rev(g) && g0!==rev(g0),'true disjoint safe');
  assert(eq(shadow(N),shadow(N0)) && eq(folded(g),folded(g0)) && g+rev(g)===g0+rev(g0),'true T2 coalescence');
  let E=[...A].reduce((v,ch,i)=>{let single=(i===0||A[i-1]!==ch)&&(i===L-1||A[i+1]!==ch);return Q*v+(single?(ch==='1'?1n:-1n):0n)},0n);
  let mask=[...V].reduce((v,ch,i)=>{let single=(i===0||V[i-1]!==ch)&&(i===V.length-1||V[i+1]!==ch);return Q*v+(single?(ch==='1'?1n:-1n):0n)},0n);
  assert(mask===(P-1n)*E,'mask factor');
  assert((Q-1n)*parse(V,Q)===(P-1n)*((Q-1n)*parse(A,Q)+1n),'V factor');
  let K3=11n*Delta;
  for(let i=0;i<3;i++)K3=11n*Q+K3-rev(K3);
  let C=K3*((Q-1n)*parse(A,Q)+1n)+99n*Q/10n*E;
  let X=N0,Y=N;
  for(let i=0;i<5;i++){assert(X!==rev(X)&&Y!==rev(Y),'safe prefix');X+=rev(X);Y+=rev(Y)}
  assert(X===Y && X===(P-1n)*C && X!==rev(X),'true rank lock');
  assert(String(C-1n).length===d+2 && d+2<m,'true cap growth');
  return {A,p,r,m,d,D:String(D),Dmod9:String(D%9n),N0:String(N0),N:String(N),g:folded(g),X:String(X)};
}
for(let [A,p,r] of [['10',4,2],['1010',4,1],['100110',4,2],['100110',6,1]])console.log(JSON.stringify(check(A,p,r)));
let P=pow(24),D=19394250574951n,N=(P-1n)*(D+1n),t=0,G=0;
while(String(D).length<20){
 let NN=N+rev(N),DN=pow(String(D).length)+D-rev(D);
 assert(N!==rev(N)&&NN===(P-1n)*(DN+1n),'true preoverlap');
 G+=String(NN).length-String(N).length;D=DN;N=NN;t++;
}
assert(t===15&&G===6&&String(D).length===20&&String(N).length===44&&N!==rev(N)&&folded(N).q[0]===7&&String(N+rev(N)).length===44,'selected event');
console.log(JSON.stringify({event:'sixth G',t,G,D:String(D),N:String(N),q0:folded(N).q[0],next:'F'}));
