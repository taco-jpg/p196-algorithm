'use strict';const assert=require('node:assert/strict'),R=x=>BigInt([...x.toString()].reverse().join('')),F=x=>x+R(x),P=n=>10n**BigInt(n);
let cases=0,safeFour=0,clocks=0;
function check(rs){assert(rs.length%2===0&&rs.every(r=>r>=2)&&rs.join()===rs.slice().reverse().join());let Xs=rs.map((r,i)=>(i%2?'0':'1').repeat(r)).join(''),X=BigInt(Xs),m=Xs.length,A0=9n*X,n=11n*A0;
assert.equal(X+R(X,m),(P(m)-1n)/9n);
function row(h,one,zero,tail){return BigInt(h+rs.map((r,i)=>i%2?'9'.repeat(r-1)+(i===rs.length-1?tail:zero):'0'.repeat(r-1)+one).join(''))}
let A1=row('1','7','2','1'),A2=row('2','5','4','2'),A3=row('4','1','8','4'),A4=BigInt('7'+rs.map((r,i)=>i%2?(i===rs.length-1?'9'.repeat(r-1)+'8':'0'.repeat(r-1)+'5'):'9'.repeat(r-1)+(i===rs.length-2?'3':'4')).join(''));
assert.equal(A1,9n*(X+9n*R(X,m)));let as=[A0,A1,A2,A3,A4],width=n.toString().length;for(let j=0;j<5;j++){assert.equal(n,11n*as[j]);assert.equal(n.toString().length,width);assert.equal(n!==R(n),j<4||rs.length>=4);if(j<4){n=F(n);clocks++}}
let n5=F(n);assert.equal(n5.toString().length,width+1);assert.notEqual(n5,R(n5));if(rs.length>=4)safeFour++;cases++}
for(let k=1;k<=4;k++){function rec(a){if(a.length===k){check(a.concat(a.slice().reverse()));return}for(let r=2;r<=7;r++)rec([...a,r])}rec([])}
console.log(JSON.stringify({palRunPayloads:cases,allFiveSourceRowsSafe:safeFour,singlePairPalindromes:cases-safeFour,actualProtectedOrShownClocks:clocks}));
