const assert=require('node:assert/strict');
// e=s-2 >=0, exact four actual clocks; last growth remains carry-skewed.
const R=[
 ['86232767285','2',2,'582767232680'],
 ['948560440137','4',1,'841043955948'],
 ['1798119780285','8',0,'9572088021797'],
 ['9769328583045','7',0,'5392967140768'],
 ['18439746275981','5',0,'0796825380447'],
];
const rev=s=>[...s].reverse().join(''), p10=k=>10n**BigInt(k);
const row=(r,e)=>r[0]+r[1].repeat(r[2]+e)+r[3], reverseRow=r=>[rev(r[3]),r[1],r[2],rev(r[0])];
function coeff(r){let [a,d,k,b]=r,v=BigInt(d);return [(9n*BigInt(a)+v)*p10(k+b.length),9n*BigInt(b)-v*p10(b.length)]}
function add(a,b){return a.map((x,i)=>x+b[i])}
function step(n){return n+BigInt(rev(String(n)))}
function raw(s){let x=[...s].map(Number);return x.map((v,i)=>v+x[x.length-1-i])}
function skew(U){let c=0,D=U.map(x=>(c=+(x+c>=10)));return D.map((v,i)=>v!==D[D.length-1-i]?i:-1).filter(i=>i>=0)}
const A=[17,8,17,10,11,9,7,8,0,2,7,15],B=[17,13,13,9,7,3,15,11,17,5,9,7,10];
for(let t=0;t<4;t++){
 assert.deepEqual(add(coeff(R[t]),coeff(reverseRow(R[t]))),coeff(R[t+1]));
 assert.equal(row(R[t+1],0).length-row(R[t],0).length,[0,1,0,1][t]);
}
let literal=0;
for(let e=0;e<=12;e++){
 let a=R.map(r=>row(r,e));
 for(let t=0;t<5;t++){assert.notEqual(a[t],rev(a[t]));if(t<4){assert.equal(step(BigInt(a[t])),BigInt(a[t+1]));literal++}}
 let U1=raw(a[1]),U3=raw(a[3]);
 assert.deepEqual(U1,A.concat(Array(e+1).fill(8),A.slice().reverse()));
 assert.deepEqual(U3,B.concat(Array(e).fill(14),B.slice().reverse()));
 assert.deepEqual(skew(U1),[5,U1.length-6]);
 assert.deepEqual(skew(U3),[3,U3.length-4]);
}
console.log(JSON.stringify({affine:4,literal,sourceSkewIndex:5,targetSkewIndex:3,calendar:'0101',palAlias:false}));
