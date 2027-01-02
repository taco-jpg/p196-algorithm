const assert=require('node:assert/strict');
// Row [prefix, stock digit, additional stock exponent, suffix]. e=s-2 >=0.
const R=[
 ['845544519','8',2,'9154455480'],
 ['9300989718','7',1,'8069901028'],
 ['17502089327','5',1,'6249791067'],
 ['93521883593','1',0,'28647811638'],
 ['177133758275','2',0,'68186624177'],
];
const Q=['86232767285','2',0,'58276723268'];
const rev=s=>[...s].reverse().join('');
const p10=k=>10n**BigInt(k);
const row=(r,e)=>r[0]+r[1].repeat(r[2]+e)+r[3];
const reverseRow=r=>[rev(r[3]),r[1],r[2],rev(r[0])];
// 9*integer=A X+B, X=10^e; exact for all e>=0, even if reversed prefix starts 0.
function coeff(r){let [a,d,k,b]=r, v=BigInt(d);return [(9n*BigInt(a)+v)*p10(k+b.length),9n*BigInt(b)-v*p10(b.length)]}
function add(a,b){return a.map((x,i)=>x+b[i])}
function step(n){return n+BigInt(rev(String(n)))}
function raw(s){let x=[...s].map(Number);return x.map((v,i)=>v+x[x.length-1-i])}
function carries(U){let c=0;return U.map(x=>(c=+(x+c>=10)))}
const A=[17,5,0,1,9,17,18,13,1,16],B=[17,6,11,3,2,16,15,7,11,17,5];
const C=[8,14,8,5,5,9,13,13,9,10,13];
let identities=0, literal=0;
for(let t=0;t<4;t++){
 assert.deepEqual(add(coeff(R[t]),coeff(reverseRow(R[t]))),coeff(R[t+1]));
 identities++;
 assert.equal(row(R[t+1],0).length-row(R[t],0).length,[0,1,0,1][t]);
}
for(let e=0;e<=12;e++){
 const rows=R.map(r=>row(r,e)), alias=row(Q,e)+'0';
 for(let t=0;t<5;t++){
   assert.notEqual(rows[t],rev(rows[t]));
   if(t<4){assert.equal(step(BigInt(rows[t])),BigInt(rows[t+1]));literal++}
 }
 assert.equal(row(Q,e),rev(row(Q,e)));
 const U1=raw(rows[1]),U3=raw(rows[3]);
 assert.deepEqual(U1,A.concat(Array(e+1).fill(14),A.slice().reverse()));
 assert.deepEqual(U3,B.concat(Array(e).fill(2),B.slice().reverse()));
 const D1=carries(U1),D3=carries(U3);
 assert.deepEqual(D1.map((v,i)=>v-D1[D1.length-1-i]).map((v,i)=>v?i:-1).filter(i=>i>=0),[4,D1.length-5]);
 assert(D3.every((v,i)=>v===D3[D3.length-1-i]));
 assert.equal(U3.map((v,i)=>v-9*D3[i]).join(''),row(Q,e));
 const middle=e===0?[10]:[7,...Array(e-1).fill(4),7], want=C.concat(middle,C.slice().reverse());
 assert.deepEqual(raw(rows[4]),want); assert.deepEqual(raw(alias),want);
 assert.equal(step(BigInt(rows[4])),step(BigInt(alias)));
}
// Same future identity is affine for all widths as well.
const T=[Q[0],Q[1],Q[2],Q[3]+'0'];
assert.deepEqual(add(coeff(R[4]),coeff(reverseRow(R[4]))),add(coeff(T),coeff(reverseRow(T))));
console.log(JSON.stringify({identities:identities+1,literal,checkedE:13,calendar:'0101',sourceSkewIndex:4,stockLoss:2,alias:true}));
