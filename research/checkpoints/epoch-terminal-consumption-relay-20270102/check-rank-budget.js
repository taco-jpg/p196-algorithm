'use strict';
const assert=require('node:assert/strict');
const P=q=>q<2?0:q<4?1:q<8?2:q<16?3:4;
let flat=0,grow=0,inner=0,cooldown=0;
for(let q=1;q<=18;q++)for(let h=0;h<=1;h++)
 if(2*q+h<=18){assert(P(2*q+h)>=P(q)+1);flat++}
for(let q=9;q<=18;q++){assert(P(q)<=3+P(1+q%10));grow++}
for(let q=10;q<=17;q++){
 assert.equal(9+(q+1)%10,q);
 for(let a=0;a<=1;a++){assert.equal((q+a-10)+(q+1-10),2*q+a-19);inner++}
}
for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
 const p=2*17+a-19,q=2*p+b-19;
 assert(15<=p&&p<=16&&11<=q&&q<=14);cooldown++;
}
console.log(JSON.stringify({result:'PASS',flat,grow,inner,cooldown}));
