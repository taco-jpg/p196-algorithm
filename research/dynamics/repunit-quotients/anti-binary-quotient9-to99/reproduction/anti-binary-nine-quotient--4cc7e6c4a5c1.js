'use strict';
// Literal integer diagnostic. The proof covers all d and all bit tapes.
const assert=require('node:assert/strict'),rev=n=>BigInt([...String(n)].reverse().join('')),p=i=>10n**BigInt(i),U=i=>(p(i)-1n)/9n;
let checked=0,steps=0,doomed=0;
function run(low){
 const h=low.length,d=2*h,high=[...low].reverse().map(x=>x==="0"?"1":"0").join(""),ls=low+high;
 const X=BigInt([...ls].reverse().join("")),H=U(d)-X;
 let a=0;while(ls[a]==="0")a++;
 let B0=6n*H+5n*X,P=H+10n*X;
 const n0=9n*B0,n1=9n*P;
 assert.equal(n0+rev(n0),n1);
 if(a===h){assert.equal(n1,rev(n1));doomed++;return;}
 const B2=2n*H+9n*X+11n*p(d-a)*U(a),C=2n*H-X-U(a)+11n*p(d-a)*U(a);
 const ns=[n0,n1,9n*B2,99n*C];
 for(let t=0;t<4;t++){assert.notEqual(ns[t],rev(ns[t]));assert.equal(String(ns[t]).length,d+1+Math.max(0,t-1));if(t)assert.equal(ns[t-1]+rev(ns[t-1]),ns[t]);}
 checked++;steps+=3;
}
for(let h=2;h<=10;h++)for(let j=0;j<2**(h-1);j++)run("0"+j.toString(2).padStart(h-1,"0"));
assert.deepEqual([checked,steps,doomed],[1013,3039,9]);
console.log("PASS",checked,"safe families",steps,"literal steps",doomed,"monotone palate hits");