const assert=require('node:assert/strict');
const rev=s=>[...s].reverse().join(''),f=n=>n+BigInt(rev(String(n))),pal=n=>String(n)===rev(String(n)),p10=k=>10n**BigInt(k);
function fold(n){let a=[...String(n)].map(Number),m=Math.floor(a.length/2);return {q:a.slice(0,m).map((x,i)=>x+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
function literal(q,c){let hi=q.map(x=>Math.min(x,9)),lo=q.map((x,i)=>x-hi[i]);return BigInt(hi.join('')+(c===null?'':String(c/2))+lo.reverse().join(''))}
let checked=0,rankSwaps=0;
for(let s=5;s<=32;s++){
 const r=2*s,g=s-4,A=r-2,a=A-1,R=p10(r),X=p10(A),C=11n*(p10(s)-1n),P5=5n*C,N=55n*p10(a)*(R-1n);
 const X5=p10(s)*BigInt(String(P5)+'0'.repeat(g-1)+String(P5)),X1=p10(s)*BigInt(String(C)+'0'.repeat(g)+rev(String(C)));
 assert.equal(f(X5),f(N));const M=f(f(N));assert.equal(M,2n*N);assert.equal(f(X1),f(M));assert(pal(BigInt(String(X5).slice(0,-s)))&&pal(BigInt(String(X1).slice(0,-s))));
 assert.equal(String(X5).length,2*r-1);assert.equal(String(X1).length,2*r);
 const rows=[X1,f(X1)],coeff=[[11,99],[22,88],[44,66],[88,22],[176,-66]];
 for(let i=0;i<coeff.length;i++){let [h,l]=coeff[i],n=(BigInt(h)*X+BigInt(l))*(R-1n);assert.equal(rows[i+1],n);if(i+1<coeff.length)rows.push(f(n));}
 assert.deepEqual(rows.slice(1).map((v,i)=>String(v).length-String(rows[i]).length),[0,0,0,0,1]);assert(rows.every(x=>!pal(x)));assert(!pal(N)&&!pal(f(N))&&!pal(M)&&!pal(X5));
 const end=rows.at(-1),q7=[7,13,5,...Array(r-5).fill(9),13,5];assert.equal(String(end),'175'+'9'.repeat(r-4)+'32'+'24'+'0'.repeat(r-4)+'66');assert.deepEqual(fold(end),{q:q7,c:4});
 const q87=[8,7,...Array(r-4).fill(9),11,10],n87=literal(q87,null),n87f=f(n87),n87g=f(n87f);
 assert.deepEqual(fold(n87f),{q:[16,15,...Array(r-4).fill(9),3,2],c:null});assert.deepEqual(fold(n87g),{q:q7,c:4});assert(n87g!==0n&&!pal(n87)&&!pal(n87f)&&!pal(n87g));assert.equal(f(end),f(n87g));
 if(s%4===0){
  let j=(r-4)/4,t=(j-1)/2,P=BigInt('8712'.repeat(j)+'873378'+'2178'.repeat(j)),Q=BigInt('87120000'.repeat(t)+'8712002178'+'00002178'.repeat(t)),rank2=100n*P,rank4=10000n*101n*Q;
  assert.equal(P,10001n*Q);assert(pal(P)&&pal(Q)&&pal(101n*Q));assert.deepEqual(fold(rank2),fold(n87));assert.deepEqual(fold(rank4),fold(n87));assert.equal(f(rank2),f(rank4));rankSwaps++;
 }
 checked++;
}
console.log(JSON.stringify({checked,rankSwaps,calendarX1:'00001',calendarX5:'0100001',calendarA87:'01',scope:'cross-type safe component edges, no parameter cycle'}));
