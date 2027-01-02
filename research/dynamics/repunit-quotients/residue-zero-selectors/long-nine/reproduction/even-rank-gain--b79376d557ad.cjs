const assert=require("node:assert/strict");
const p=n=>10n**BigInt(n),mod=(x,m)=>((x%m)+m)%m,rev=x=>BigInt([...String(x)].reverse().join(''));
function eg(a,b){if(b===0n)return[a,1n,0n];let[g,x,y]=eg(b,a%b);return[g,y,x-a/b*y]}
const gcd=(a,b)=>eg(a,b)[0];
function gadgets(r,parity,rhoSelector,j,x){
 const reserve0=2,reserve1=2+r,start=reserve1+5,count=110,baseStock=1000*r+start-2,pad=(r-3-(baseStock%r)+r)%r,stock=baseStock+pad,h=stock+4,L=2*h,M=p(r)-1n;assert.equal(parity,0);assert.equal((h-1)%r,0);
 const q=Array(h).fill(9),gq=Array(h-1).fill(9);q[0]=j+1;q[1]=j;q[h-2]=18-j;q[h-1]=17-j;gq[0]=10+j;gq[1]=9;gq[h-2]=8-j;
 function setGadget(i,sw){q.splice(i,5,...(sw?[9,14,14,4,4]:[14,14,9,4,4]));gq.splice(i,5,...(sw?[9,4,9,14,9]:[4,9,9,14,9]));}
 setGadget(reserve0,true);setGadget(reserve1,false);
 const starts=Array.from({length:r},()=>[]);let at=start;
 for(let batch=0;batch<count;batch++){
  let g=r%5===0?5:1;
  for(let j=0;j<g;j++){
   for(let k=0;k<r/g;k++){starts[at%r].push(at);q.splice(at,5,14,14,9,4,4);gq.splice(at,5,4,9,9,14,9);at+=5}
   if(j+1<g)at++;
  }
 }
 assert.ok(at<=h-2);assert.ok(starts.every(a=>a.length===count));
 function realize(q,c){
  let w=2*q.length+(c===null?0:1),d=Array(w).fill(0);
  for(let i=0;i<q.length;i++){let a=Math.min(9,q[i]),b=q[i]-a;d[i]=a;d[w-1-i]=b}
  if(c!==null)d[q.length]=c/2;return BigInt(d.join(''));
 }
 function folded(n){let s=String(n),m=Math.floor(s.length/2);return {q:Array.from({length:m},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[m]:null}}
 function exactGF(){
  let ancestor=realize(gq,18),source=ancestor+rev(ancestor),alias=source+rev(source);
  assert.equal(String(ancestor).length,L-1);assert.equal(String(source).length,L);assert.equal(String(alias).length,L);
  assert.deepEqual(folded(source),{q,c:null});
  assert.deepEqual(folded(alias),{q:[2*j+2,2*j+1,...Array(stock).fill(9),17-2*j,16-2*j],c:null});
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
 assert.equal(String(alias).length,L);assert.equal(alias%M,mod(rho,M));assert.equal(alias%99n,0n);assert.equal(alias%99999n,0n);assert.equal(alias%9999n,0n);
 assert.notEqual(source,rev(source));assert.notEqual(alias,rev(alias));assert.equal(alias+rev(alias),base+rev(base));
 let A=String(base),B=String(alias);for(let i=0;i<h;i++)assert.equal(+A[i]+ +A[L-1-i],+B[i]+ +B[L-1-i]);
 if(parity)assert.equal(A[h],B[h]);
 let v=alias+rev(alias),Q=p(h-1),P=p(h-2),R=p(h),rank=R-1n;assert.equal(String(v).length,L+1);assert.equal(v,22n*rank*(BigInt(j+1)*P+BigInt(4-j)));assert.notEqual(v,rev(v));for(let old of [4,5,20]){let mm=p(old)-1n;assert.equal(mod(10n*v,mm),mod(198n*BigInt(41-9*j),mm));assert.notEqual(v%mm,0n)};
 if(j===4){assert.deepEqual(folded(v),{q:[1,0,...Array(stock+1).fill(9),18],c:16});let v1=v+rev(v);assert.equal(String(v1).length,L+1);assert.deepEqual(folded(v1),{q:[2,1,...Array(stock+1).fill(9),17],c:14});assert.notEqual(v1,rev(v1));assert.equal(v1+rev(v1),22n*rank*(Q+4n));}
 setGadget(reserve0,false);setGadget(reserve1,true);let other=exactGF().alias;assert.equal(other%M,0n);assert.equal(other+rev(other),v);assert.notEqual(other%rank,alias%rank);
 let chosen=alias%rank===0n?other:alias;assert.notEqual(chosen%rank,0n);assert.equal(chosen%M,0n);assert.notEqual(chosen,rev(chosen));
 return {r,L,h,k:stock,j,x,fix:Number(fix),H:String(H),allOldFactorsReleased:true,naturalRankNew:true,all4RowsNonpal:true,otherNeeded:chosen===other};
}
let rows=[gadgets(20,0,()=>0n,4,0),gadgets(20,0,()=>0n,7,0)];
console.log(JSON.stringify({rows,allTrueGFG:true,allNaturalRankGains:true,allOldReleases:true,j4ExactCrossParityLink:true}));
