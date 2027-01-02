const assert=require('node:assert/strict');
const rev=s=>[...s].reverse().join(''),f=n=>n+BigInt(rev(String(n))),raw=n=>{let a=[...String(n)].reverse().map(Number);return a.map((v,i)=>v+a[a.length-1-i])};
const pal=n=>String(n)===rev(String(n));
function carry(s){let c=0;return s.map(x=>(c=+(x+c>=10)))}
let count=0,clocks=0;
for(let k=3;k<=10;k++)for(let w=0;w<=9;w++){
 let m=k+3+w,a=k-1,b=m-k-1,Q0=BigInt('4'.repeat(m)),Pk=(10n**BigInt(k)+1n)*Q0,P1=11n*Q0;
 let nA=10n*Pk,nB=10n**BigInt(k)*P1;
 assert(pal(Pk)&&pal(P1));assert(!pal(nA)&&!pal(nB));assert.equal(String(nA).length,m+k+1);assert.equal(String(nB).length,m+k+1);
 assert.equal(f(nA),f(nB));
 let n=[nA];for(let t=0;t<3;t++){n.push(f(n[t]));clocks++}
 assert(n.every(x=>!pal(x)));assert.deepEqual(n.slice(1).map((x,i)=>String(x).length-String(n[i]).length),[0,0,1]);
 const S=[4,...Array(a).fill(8),12,...Array(b).fill(16),12,...Array(a).fill(8),4];
 const U=[8,...Array(a-1).fill(16),17,5,...Array(b).fill(14),5,17,...Array(a-1).fill(16),8];
 const W=[17,13,...Array(a-2).fill(14),15,12,9,...Array(b-2).fill(10),9,12,15,...Array(a-2).fill(14),13,17];
 for(let t=0;t<3;t++){let q=[S,U,W][t];assert.deepEqual(raw(n[t]),q);let C=carry(q);assert.deepEqual(C,C.slice().reverse());assert.equal(C.at(-1),[0,0,1][t]);}
 let q='84'+'5'.repeat(k-3)+'630'+'1'.repeat(w)+'036'+'5'.repeat(k-3)+'48',alias=10n*BigInt(q);
 assert(pal(BigInt(q)));assert(!pal(alias));assert.deepEqual(raw(alias),raw(n[3]));assert.equal(f(alias),f(n[3]));count++;
}
// Alternative rank swap for existing Pal5 relay, odd u only.
let oddSwaps=0;
for(let u=5;u<=25;u+=2){
 let P=BigInt('5'.repeat(u)+'6'.repeat(2*u-2)+'5'.repeat(u)),Q=P/11n,A=(10n**BigInt(u)+1n)*Q;
 assert.equal(11n*Q,P);assert(pal(Q)&&pal(A));assert.equal(String(A).length,5*u-3);
 let n=10n**BigInt(u)*P,m=10n*A;assert(!pal(n)&&!pal(m));assert.equal(f(n),f(m));oddSwaps++;
}
console.log(JSON.stringify({count,clocks,oddSwaps,calendar:'001',widthGain:1,rankSwap:'1,k',scope:'finite safe component edges only'}));
