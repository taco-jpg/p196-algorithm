const assert=(b,msg)=>{if(!b)throw Error(msg)};
const rev=n=>BigInt([...String(n)].reverse().join(""));
const pal=n=>String(n)===[...String(n)].reverse().join("");
const f=n=>n+rev(n);
const P10=p=>10n**BigInt(p);
let overlap=0,disjoint=0,oracle=0;
for(const c of [2n,3n,4n,11n,22n,33n,44n,101n,121n,404n,1111n,1441n,4224n,40004n,1000001n,4333334n]){
 const a=String(c).length,T=P10(a-1),A=11n*T;
 for(const p of [...new Set([Math.max(2,a),Math.max(2,a+1),a+4,2*a+8])]){
  const P=P10(p),n=c*(P*P-1n)*(P-1n)**2n,target=A*(P-1n)*(P**3n+1n);
  assert(f(n)===target,"overlap equality "+[c,p]);
  assert(String(n).length===4*p+a&&String(target).length===4*p+a+1,"width "+[c,p]);
  assert(!pal(n)&&!pal(target),"safe overlap "+[c,p]);
  assert(f(target)===11n*(T+9n)*(P-1n)*(P**3n+1n)&&!pal(f(target)),"second safe "+[c,p]);
  overlap++;
  for(const r of [2*p+a,2*p+a+4,4*p]){
   const R=P10(r),m=c*(R-1n)*(P-1n)**2n,y=A*(R-1n)*(P*P-P+1n);
   assert(f(m)===y&&!pal(m)&&!pal(y),"disjoint "+[c,p,r]);
   disjoint++;
  }
 }
}
function evalPoly(a,P){let r=0n;for(let i=a.length-1;i>=0;i--)r=r*P+BigInt(a[i]);return r;}
let seed=731;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
for(const c of [2n,11n,121n,1111n]){
 const a=String(c).length,T=P10(a-1),max=Math.floor(9/Math.max(...[...String(c)].map(Number)));
 for(let t=0;t<100;t++){
  const d=2+rand()%12,p=Math.max(2,a)+rand()%3,P=P10(p),q=Array(d+1).fill(0);
  q[d]=1+rand()%max;q[0]=-q[d];
  for(let i=1;i<d-i;i++){q[i]=((rand()%(2*max+1))-max);q[d-i]=-q[i];}
  let b=0,bor=[];for(let i=0;i<d;i++){if(q[i]!==0)b=+(q[i]<0);bor.push(b);}
  const n=c*evalPoly(q,P),B=evalPoly(bor.slice().reverse(),P),y=11n*T*(P-1n)*B;
  assert(n>0n&&f(n)===y,"oracle "+[c,p,q]);
  oracle++;
 }
}
console.log(JSON.stringify({overlap,disjoint,oracle,failures:0}));