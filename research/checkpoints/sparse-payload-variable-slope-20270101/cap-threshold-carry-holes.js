// Node >= 18, exact BigInt regression; not Lean kernel verification.
const assert = (b) => { if (!b) throw Error("assertion failed"); };
const rev = n => BigInt(String(n).split("").reverse().join(""));
const ds = n => [...String(n)].reduce((s,x)=>s+Number(x),0);
const mod = (x,m) => (x%m+m)%m;
function scan(q){let c=0; return q.map(x=>c=Number(x+c>=10));}
function verify(a,b,r,s){
  const Q=10n**BigInt(r)-1n,p=r+s;
  const n=a*10n**BigInt(p)+b;
  assert(n%Q===0n && String(n).length===2*r+s);
  assert(rev(n)%Q===0n);
  const A=[...String(a).padStart(r,"0")].reverse().map(Number);
  const B=[...String(b).padStart(r,"0")].reverse().map(Number);
  if(A.every(x=>x===9)&&B.every(x=>x===9))return null;
  const q=B.map((x,i)=>x+A[r-1-i]);
  const J=j=>mod(r-1+p-j,r);
  assert(q.every((x,j)=>x+q[J(j)]===18));
  const c=scan(q),d=scan([...q].reverse());
  const u=c.map((x,j)=>x+d[mod(j-p,r)]);
  assert(u.every(x=>x===0||x===1));
  const y=n+rev(n);
  assert(y%Q===0n);
  const holes=u.filter(x=>x===0).length;
  assert(ds(y)===9*(r+holes));
  const starts=u.filter((x,j)=>x===0&&u[mod(j-1,r)]===1).length;
  assert(starts<=2);
  const ret=u.every((x,j)=>x===u[(j+2)%r]);
  assert(ret===(rev(y)%Q===0n));
  if(y!==rev(y)&&ret&&r>=5)assert(holes===0);
  return {r,s,n:String(n),y:String(y),q,u,holes,ret,safe:y!==rev(y)};
}
let seed=134159;
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
let count=0,loss=0,safeRet=0,example=null;
for(let r=2;r<=60;r++){
 const Q=10n**BigInt(r)-1n;
 for(let k=0;k<300;k++){
  let a=BigInt(String(1+rand()%9)+Array.from({length:r-1},()=>rand()%10).join(""));
  let s=1+rand()%(4*r),p=r+s;
  let b=mod(-a*10n**BigInt(p%r),Q);
  const v=verify(a,b,r,s);
  if(!v)continue;
  count++;
  if(!v.ret){loss++;if(!example&&r>=5&&v.safe)example=v;}
  if(v.ret&&v.safe)safeRet++;
 }
}
const result={count,loss,safeRet,example};
console.log(JSON.stringify(result,null,2));
