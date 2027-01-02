'use strict';
const assert=require('node:assert/strict');
const bits=[0,1];
let flat=0,ties=0,selectors=0,unequal=0;
for(let q=0;q<=18;q++)for(const L of bits)for(const H of bits){
 const a=q-10*L,b=q+H;
 if(a<0||a>9||b<0||b>9)continue;
 ++flat;assert(a<=b);
 if(a===b){++ties;assert.equal(L,0);assert.equal(H,0)}
}
for(let q=9;q<=17;q++){
 const a=Math.max(2,q-9),b=q-a;
 assert(2<=a&&a<b&&b<=9);selectors++;
 let c=0;for(let u=0;u<=9;u++)for(let v=1;v<=9;v++)
 if(u+v===q)c++;
 assert(c<=10);
}
for(let a=0;a<=9;a++)for(let b=0;b<=9;b++){
 if(a+b===18)assert(a===9&&b===9);
 if(a===b)continue;
 const l=Math.max(a,b),r=Math.min(a,b);
 assert(r<l&&l+r===a+b);
 unequal++;
}
console.log(JSON.stringify({result:'PASS',flat,ties,selectors,unequal}));
