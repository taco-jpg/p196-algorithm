// All-parameter coefficient identities and independent literal decimal diagnostics.
const assert=require('node:assert/strict');
const T=[["3","000008","000006007000619941","991675","9916739"],["123","762075","762051569166206425","916767","916742"],["371","381843","381576171828171576","184338","184063"],["731","863676","863251343656343251","367686","367236"],["1364","627363","626403687312686403","736362","735373"]];
const R=s=>[...s].reverse().join('');
const v=s=>BigInt(s||'0'), B=s=>10n**BigInt(s.length), W=999999n;
function poly([p,x,c,y,s]){
  return [B(c)*B(s)*(W*v(p)+v(x)),
    -B(c)*B(s)*v(x)+B(s)*(W*v(c)+v(y)),
    W*v(s)-B(s)*v(y)];
}
for(let i=0;i<4;i++){
  let a=poly(T[i]),b=poly([...T[i]].reverse().map(R)),c=poly(T[i+1]);
  assert.deepEqual(c,a.map((x,j)=>x+b[j]));
}
function word(t,k){return t[0]+t[1].repeat(k)+t[2]+t[3].repeat(k)+t[4]}
function fold(s){let q=[];for(let i=0;i<(s.length>>1);i++)q.push(+s[i]+ +s[s.length-1-i]);return [q,s.length%2?2*+s[s.length>>1]:null]}
function F(n){return n+v(R(String(n)))}
const run=(x,k)=>Array(k).fill(x), pair=(x)=>[x,x];
let count=0;
for(let k=0;k<=50;k++){
 let m=12*k+26,P=10n**BigInt(m),Q=10n*P,n=(Q+1n)*v(word(T[0],k)),base=n;
 for(let j=0;j<5;j++){
   assert.notEqual(String(n),R(String(n)));
   assert.equal(n,(Q+1n)*v(word(T[j],k)));
   if(j===4){
    const want=[4,10,...run(9,5+6*k),4,4,9,14,14,9,4,4,9,14,14,9,4,4,...run(9,5+6*k),10];
    assert.deepEqual(fold(String(n)),[want,8]);
   }
   let next=F(n); assert.equal(+(String(next).length>String(n).length),[1,0,0,1,0][j]); n=next;count++;
 }
 const rep=(101n*P+192n)*(P-1n),q=[9,0,...run(9,m-2),0];
 assert.deepEqual(fold(String(n)),[q,18]);
 assert.deepEqual(fold(String(rep)),[q,18]);
 assert.equal(F(rep),F(n));
 assert.notEqual(String(n),R(String(n)));
 assert.notEqual(String(rep),R(String(rep)));
 assert.equal(base%11n,0n);
}
console.log('PASS: four exact coefficient identities; '+count+' true transitions; 51 safe terminal aliases');
