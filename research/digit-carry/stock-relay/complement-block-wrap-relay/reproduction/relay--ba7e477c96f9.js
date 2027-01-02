// Exact GFFFG relay for arbitrary complement-reflected base100 block tape.
// a_i bit low-to-high, even k, a_0=0, a_(k-1-i)=1-a_i, at least one falling.
// Literal source block 89 for0 and10 for1. Let j be initial zero-run length.
// G carry c_i=a_(i-1) at base100 cuts, output top1.
// F1 even raw sums 9+7(a_i-a_prev), odd raw9, outer1; carries=a_i.
// F2 even raw sums 9+3(a_i-a_prev), odd raw9, outer3; carries=a_i.
// F3 even raw sums 9-5(a_i-a_prev), odd raw9, outer7. Let u_i=[i<j].
// Carry after block i = 1-a_i-u_i. Unit7 and top7.
// At an internal zero after the first rise, odd digit is0 while its mirror is9,
// so this row is nonpal (the monotone tape is excluded exactly here).
// Final G even/odd raw sums at outer zero/one runs are18; central odd raw9,
// central even 9+(a_i-a_prev), except first and last rising index q=9.
// Carry after each central block =a_i; outer carry1. True even width grows+2.
// Formal arithmetic expressions below have all these exact carries; finite literal
// replay is diagnostic, not an all-time recurrence.
'use strict';
const assert=require('node:assert/strict');
function rev(n){return BigInt([...String(n)].reverse().join(""))}
function N(a){return BigInt([...a].reverse().map(x=>x?"10":"89").join(""))}
function fromDigits(d){return BigInt(d.slice().reverse().join(""))}
function fromBlocks(b){return BigInt(b.slice().reverse().map(x=>String(x).padStart(2,"0")).join(""))}
function expected(a){let k=a.length,j=a.indexOf(1),out=[],y1=[],y2=[],y3=[],y4=[];for(let i=0;i<k;i++){let x=a[i],p=a[i-1]||0,u=+(i<j),v=+(i-1<j);y1.push(8*x+p,9*(1-x));y2.push(i?9-3*x-6*p:1,9*(1-x));y3.push(i?9-7*x-2*p:3,9*(1-x));y4.push(i?5*x+4*p+10*u-v:7,9*(x+u));}y1.push(1);y2.push(2);y3.push(4);y4.push(7);let Z=[fromDigits(y1),fromDigits(y2),fromDigits(y3),fromDigits(y4)];let blocks=[94,...Array(j-1).fill(99),...a.slice(j,k-j).map(x=>99*(1-x)),89,...Array(j-1).fill(99),15];Z.push(fromBlocks(blocks));return {Z,j,blocks}}
let tested=0;
for(let h=2;h<=7;h++)for(let m=0;m<(1<<(h-1));m++){
 let a=[0,...Array.from({length:h-1},(_,i)=>(m>>i)&1)];
 a.push(...a.slice().reverse().map(x=>1-x));
 if(!a.some((x,i)=>i&&a[i-1]===1&&x===0))continue;
 let {Z}=expected(a),n=N(a),g=[];
 for(let t=0;t<5;t++){
  assert.notEqual(n,rev(n));
  let x=n+rev(n);g.push(+(String(x).length>String(n).length));
  assert.equal(x,Z[t]);n=x;
 }
 assert.notEqual(n,rev(n));assert.equal(g.join(''),'10001');tested++;
}
assert.equal(tested,120);
console.log({tested,originalTransitions:5*tested,safeRows:6*tested,calendar:'GFFFG'});
