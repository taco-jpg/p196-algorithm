'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const step=n=>n+rev(n);
const dig=n=>[...String(n)].reverse().map(Number);
const val=a=>BigInt([...a].reverse().join(''));
const pal=n=>n===rev(n);
let growth=0,sector=0,columns=0,hits=0,gg=0,maxwidth=0,comp=0;
function verify(n){
 const a=dig(n),m=a.length,Y=step(n);
 if(String(Y).length!==m+1)return;
 growth++;maxwidth=Math.max(maxwidth,m);
 const q=a.map((x,i)=>x+a[m-1-i]),e=[0];
 for(let i=0;i<m;i++)e.push(Math.floor((q[i]+e[i])/10));
 assert.equal(e[m],1);
 const d=q.map((x,i)=>x-9*e[m-i]);
 assert.ok(d.every(x=>0<=x&&x<=9));
 const Z=step(Y),D=val(d);
 assert.equal(Z,11n*D);
 const noCarry=d.every((x,i)=>i===0||x+d[i-1]<=9);
 assert.equal(pal(Z),noCarry);
 if(pal(Z))hits++;
 if(String(Z).length>m+1){gg++;assert.ok(!pal(Z));}
 if(Y%11n!==0n)return;
 sector++;
 const k=dig(Y/11n);while(k.length<m)k.push(0);
 const c=[0],b=[0];
 for(let i=0;i<m;i++)c.push(Math.floor((k[i]+(k[i-1]??0)+c[i])/10));
 assert.equal(k[m-1]+c[m],1);
 for(let i=0;i<m;i++){
  const v=k[i]+k[m-1-i]-9*c[m-i]+b[i];
  b.push(Math.floor(v/10));assert.equal(v-10*b[i+1],d[i]);
 }
 for(let i=0;i<=m;i++){
  const R=(k[i-1]??0)-(k[m-1-i]??0)+c[i]-c[m-i]-e[i]+e[m-i];
  assert.equal(11*b[i],R);assert.equal(b[i]+b[m-i],0);columns++;
  if(b[i]!==0)comp++;
 }
 assert.equal(b[m],0);
}
for(let n=1n;n<=250000n;n++)verify(n);
let s=123456789;
function rand(){s=(Math.imul(1664525,s)+1013904223)>>>0;return s;}
for(let j=0;j<3000;j++){
 const m=2+rand()%1000;
 let w=String(1+rand()%9);
 for(let i=1;i<m;i++)w+=String((rand()>>>8)%10);
 verify(BigInt(w));
}
// Explicit symmetric raw 9 runs with differing directional carry, arbitrary center and parity.
for(let r=1;r<=250;r++){
 verify(BigInt('8'+'0'.repeat(r)+'9'.repeat(r)+'3'));
 verify(BigInt('6'+'4'.repeat(r)+'5'.repeat(r)+'6'));
}
console.log(JSON.stringify({growth,sector,columns,hits,gg,maxwidth,comp}));

// Executed equivalent V8 audit: {"growth":83264,"sector":36318,"columns":438526,"hits":30656,"gg":12312,"maxwidth":999,"comp":24058}
