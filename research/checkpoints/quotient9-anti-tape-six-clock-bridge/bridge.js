const assert=require('node:assert/strict');
const rev=n=>BigInt([...n.toString()].reverse().join(''));
function check(runs){let rs=[...runs,...runs.slice().reverse()];let bits=rs.map((k,i)=>String(i%2===0?1:0).repeat(k)).join(''); // LSD first
if(rs.length%2!==0)throw Error('even');let M=bits.length,Q=10n**BigInt(M),R=(Q-1n)/9n,C=BigInt([...bits].reverse().join(''));
const padded=BigInt([...C.toString().padStart(M,'0')].reverse().join(''));assert.equal(C+padded,R);
}
function replay(runs){let rs=[...runs,...runs.slice().reverse()],bits=rs.map((k,i)=>String(i%2===0?1:0).repeat(k)).join(''),M=bits.length,Q=10n**BigInt(M),R=(Q-1n)/9n,C=BigInt([...bits].reverse().join(''));assert.equal(C+BigInt([...C.toString().padStart(M,'0')].reverse().join('')),R);
const m=8n*R-5n*C+3n-3n*(Q/10n),n0=9n*m;
let n=n0,cal='',rows=[n],w=[];
for(let t=0;t<6;t++){assert(n!==rev(n));let L=n.toString().length;n+=rev(n);rows.push(n);cal+=String(n.toString().length-L)}
assert(n!==rev(n));assert.equal(cal,'010111');
const W3=Q+C,W4=2n*Q-8n*C,W5=12n*Q-10n*R+12n*C-1n,W6=22n*Q+790n*R-778n*C+88n;
for(let [i,W]of [W3,W4,W5,W6].entries())assert.equal(rows[i+3],99n*W);
let Dp=0n,Dm=0n;for(let i=1;i<M;i++)if(bits[i]!==bits[i-1]){if(bits[i]==='1')Dp+=10n**BigInt(i);else Dm+=10n**BigInt(i)}assert.equal(Dm-Dp,9n*C+1n);
assert.equal(rev(W4),Q+10n*R+80n*C+1n);assert.equal(rev(W5),200n*R+780n*C-10n*Q+21n-99n*Dm);
function lagBorrow(W,L){let a=Array.from(W.toString()).reverse().map(Number),b=0,B=0n;for(let i=0;i<L-1;i++){b=Number((a[i]||0)+b>(a[i-2]||0));B=10n*B+BigInt(b)}return B}
assert.equal(lagBorrow(W3,M+3),100n*(R-C)+11n);assert.equal(lagBorrow(W4,M+3),100n*C+11n*Q);assert.equal(lagBorrow(W5,M+4),1000n*(R-C)+11n*Dm-110n*Dp);
}
let checked=0;function rec(a,k){if(!k){replay(a);checked++;return}for(let x of [4,6,8,12])rec([...a,x],k-1)}for(let k=1;k<=4;k++)rec([],k);console.log(JSON.stringify({checked,clocks:6*checked,safe:7*checked}));