const assert=require("node:assert/strict");
const p=n=>10n**BigInt(n),mod=(x,m)=>((x%m)+m)%m,rev=x=>BigInt([...String(x)].reverse().join(''));
function eg(a,b){if(b===0n)return[a,1n,0n];let[g,x,y]=eg(b,a%b);return[g,y,x-a/b*y]}
const gcd=(a,b)=>eg(a,b)[0];
function gadgets(r,parity,rhoSelector){
 const start=2,count=110,stock=1000*r,h=start+stock+1,L=2*h+parity,M=p(r)-1n;
 const q=Array(h).fill(9),gq=Array(h-1+parity).fill(9);q[0]=2;q[1]=1;q[h-1]=16;gq[0]=11;gq[1]=9;if(parity)gq[h-1]=6;
 const starts=Array.from({length:r},()=>[]);let at=start;
 for(let batch=0;batch<count;batch++){
  let g=r%5===0?5:1;
  for(let j=0;j<g;j++){
   for(let k=0;k<r/g;k++){starts[at%r].push(at);q.splice(at,5,14,14,9,4,4);gq.splice(at,5,4,9,9,14,9);at+=5}
   if(j+1<g)at++;
  }
 }
 assert.ok(at<=start+stock);assert.ok(starts.every(a=>a.length===count));
 function realize(q,c){
  let w=2*q.length+(c===null?0:1),d=Array(w).fill(0);
  for(let i=0;i<q.length;i++){let a=Math.min(9,q[i]),b=q[i]-a;d[i]=a;d[w-1-i]=b}
  if(c!==null)d[q.length]=c/2;return BigInt(d.join(''));
 }
 function folded(n){let s=String(n),m=Math.floor(s.length/2);return {q:Array.from({length:m},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[m]:null}}
 function exactGF(){
  let ancestor=realize(gq,parity?null:6),source=ancestor+rev(ancestor),alias=source+rev(source);
  assert.equal(String(ancestor).length,L-1);assert.equal(String(source).length,L);assert.equal(String(alias).length,L);
  assert.deepEqual(folded(source),{q,c:parity?12:null});
  assert.deepEqual(folded(alias),{q:[4,3,...Array(stock).fill(9),13],c:parity?6:null});
  for(let n of [ancestor,source,alias])assert.notEqual(n,rev(n));
  return {ancestor,source,alias};
 }
 let baseGF=exactGF(),base=baseGF.alias;
 let g_v=L%2===1&&r%2===0?99n:9n,H=gcd(M,495n*g_v),G=gcd(M,49005n);
 let rho=rhoSelector(base,H,M),diff=mod(rho-base,M),fix=0n;
 assert.equal(diff%H,0n);
 let v_i=i=>mod(p(i%r)-p(((L-3-i)%r+r)%r),M);
 if(diff%G!==0n){
  for(let j=1n;j<=10n;j++)if((diff-495n*j*v_i(start))%G===0n){fix=j;break}
  assert.notEqual(fix,0n);
 }
 diff=mod(diff-495n*fix*v_i(start),M);assert.equal(diff%G,0n);
 let t=0n,reduced=M/G;if(reduced>1n){let [g,u]=eg(49005n/G,reduced);assert.equal(g,1n);t=mod(u*(diff/G),reduced)}
 let coeff=Array(r).fill(90);
 for(let j=0;j<r;j++){let d=Number(t/p(j)%10n),i=((L-4-j)%r+r)%r;coeff[i]-=10*d;coeff[(i+1)%r]+=d}
 coeff[start%r]+=Number(fix);assert.ok(coeff.every(x=>0<=x&&x<=109));
 for(let j=0;j<r;j++)for(let x of starts[j].slice(0,coeff[j])){q.splice(x,5,9,14,14,4,4);gq.splice(x,5,9,4,9,14,9)}
 let {ancestor,source,alias}=exactGF();
 assert.equal(String(alias).length,L);assert.equal(alias%M,mod(rho,M));
 assert.notEqual(source,rev(source));assert.notEqual(alias,rev(alias));assert.equal(alias+rev(alias),base+rev(base));
 let A=String(base),B=String(alias);for(let i=0;i<h;i++)assert.equal(+A[i]+ +A[L-1-i],+B[i]+ +B[L-1-i]);
 if(parity)assert.equal(A[h],B[h]);
 return {r,L,fix:Number(fix),H:String(H),residue:String(rho%M)};
}
let cases=0,fixCases=0,rows=[];
for(let r of [1,2,3,4,5,6,8,9,10,11,22])for(let parity of [0,1]){
 for(let j=0;j<3;j++){let z=gadgets(r,parity,(base,H,M)=>mod(base+H*(p(r+1)+BigInt(37*j+19)),M));rows.push(z);cases++;if(z.fix)fixCases++}
}
console.log(JSON.stringify({cases,fixCases,maxStock:22000,allActualGF:true,allSameNext:true}));
